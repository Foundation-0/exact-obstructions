"""Plant one mistake at a time and confirm that it is rejected.

    python3 -I -B oracles/faults.py python
    python3 -I -B oracles/faults.py lean

Each entry replaces one piece of text, which must occur exactly once. The changed copy lives in a
temporary folder. A Python fault counts as caught only if the replay ends with FAIL on the named check.
A Lean fault counts as caught only if the build or the axiom audit reports an error in the named file.
The unchanged copy is run first and must pass.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import queue
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
WORKERS = 4

# (name, oracle file, text, replacement, check that must fail)
PYTHON = [
    ('sign summand omitted', 'verify_chirality.py', '0, 0, 0, parity(g)', '0, 0, 0, 1', 'characteristic five'),
    ('wrong quotient relation', 'verify_chirality.py', 'a[i][j] - a[3][j]', 'a[i][j] + a[3][j]', 'characteristic five'),
    ('wrong determinant modulo three', 'verify_chirality.py', 'det(standard(f)) % 3 == 2', 'det(standard(f)) % 3 == 1', 'characteristic three'),
    ('cycle vector too long', 'verify_sos_2sat_bridge.py', 'F(36, 65)', 'F(37, 65)', 'rank three cycle'),
    ('unsigned cycle shift', 'verify_sos_2sat_bridge.py', '(-1 if (i == 0)', '(1 if (i == 0)', 'cycle averaging'),
    ('missing orientation factor', 'verify_sos_2sat_bridge.py', 'd/(2*sum(weights))', 'd/sum(weights)', 'cycle averaging'),
    ('plus sign in the covariance update', 'verify_schur_eig.py', 'v[i] * v[j] / g for j', '-v[i] * v[j] / g for j', 'separate updates equal'),
    ('noise left out of the gain', 'verify_schur_eig.py', 'prod *= (quad(p, a) + s)', 'prod *= (quad(p, a) + 0)', 'product of 1 + S'),
    ('wrong cumulative gain', 'verify_schur_eig.py', 'Q(2648306, 8281)', 'Q(2648305, 8281)', 'product of 1 + S'),
    ('probe without whitening', 'verify_schur_eig.py', 'return [h + m * m, -rho * m * m]', 'return [h + m * m, rho * m * m]', 'whitened probe, closed form'),
    ('wrong gain over the loading direction', 'verify_schur_eig.py', 'Q(2002), Q(400050001', 'Q(2001), Q(400050001', 'exact gains'),
    ('target covariance not transformed', 'verify_schur_eig.py', 'mul(mul(t, yy), tr(t))', 'mul(mul(t, yy), t)', 'invertible change of target'),
    ('matrix that is not orthogonal', 'verify_schur_eig.py', '[Q(2, 3), Q(-2, 3), Q(1, 3)]]', '[Q(2, 3), Q(-2, 3), Q(2, 3)]]', 'orthogonal change of the sensors'),
    ('loss linear in the error', 'verify_schur_eig.py', 'm**4 * (h - s) ** 2 /', 'm**4 * (h - s) /', 'loss from a wrong noise level'),
    ('limit without the factor two', 'verify_schur_eig.py', '< Q(1, 2)', '< Q(1, 4)', 'less than half is lost'),
    ('interval end too large', 'verify_schur_eig.py', '== (Q(0), Q(24, 25))', '== (Q(0), Q(1))', 'first interval'),
    ('wrong value with the anchor', 'verify_schur_eig.py', '== Q(482, 145)', '== Q(483, 145)', 'second setting'),
    ('five times instead of six', 'verify_schur_eig.py', 'vals[1] == 6 * vals[0]', 'vals[1] == 5 * vals[0]', 'third setting'),
    ('wrong anchor correlation', 'verify_schur_eig.py', 'z1, z2 = Q(3, 5), Q(-3, 5)', 'z1, z2 = Q(3, 5), Q(3, 5)', 'second interval'),
    ('composition in the wrong order', 'verify_chirality.py', 'tuple(g[x] for x in h)', 'tuple(h[x] for x in g)', 'four dimensional action, all products'),
    ('wrong Gram matrix', 'verify_chirality.py', 'tuple(2 if i == j else 1', 'tuple(1 if i == j else 0', 'it preserves I + J'),
    ('sign left out', 'verify_chirality.py', 'tuple(parity(g) * int(g[j] == i)', 'tuple(int(g[j] == i)', 'is by rotations'),
    ('basis vectors not orthonormal', 'verify_chirality.py', '- Q(1, 4), Q(-1, 20)', '- Q(1, 5), Q(-1, 20)', 'over Q(sqrt 5)'),
    ('wrong exterior square', 'verify_chirality.py', '(c * c - chi[k]) // 2 for', '(c * c + chi[k]) // 2 for', 'character table'),
    ('determinant condition dropped', 'verify_chirality.py', 'ok and (kills or d == -1)', 'ok and kills', 'representations of dimension 4'),
    ('negative pivot accepted', 'verify_sos_2sat_bridge.py', '        if m[k][k] < 0:', '        if m[k][k] < -100:', 'control: an indefinite Z is rejected'),
    ('satisfiable cycle called unsatisfiable', 'verify_sos_2sat_bridge.py', 'c4 = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, -1)]', 'c4 = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1)]', 'C4: <Z, I + H> < 0'),
    ('wrong ratio on the books', 'verify_sos_2sat_bridge.py', 'and st["ratio"] == F(8 * t, t + 8) and', 'and st["ratio"] == F(8 * t, t + 9) and', 'B1: closed forms'),
    ('pages weighted -1 instead of -2', 'verify_sos_2sat_bridge.py', '[F(-2) if v == w else F(0)', '[F(-1) if v == w else F(0)', 'B1: closed forms'),
    ('book too small to refute the constant', 'verify_sos_2sat_bridge.py', '    return max(y.numerator // y.denominator + 1, 0) + 2', '    return 2', 'every tested constant below 8 fails'),
    ('wrong sign in a clause', 'verify_sos_2sat_bridge.py', '((i, 1, j, -s), (i, -1, j, s))', '((i, 1, j, s), (i, -1, j, s))', 'C4: identity, strict bound and clause count'),
    ('wrong weight in the six vertex certificate', 'verify_sos_2sat_bridge.py', '(1 / (6 * t), u1)', '(1 / (5 * t), u1)', 't = 3/5: Linf bound is exact'),
    ('entries off the edges accepted', 'verify_sos_2sat_bridge.py', 'if i != j and h[i][j] == 0)', 'if i != j and h[i][j] == 5)', 'control: a Z on the non-edges is rejected'),
]

# (name, Lean file, text, replacement)
LEAN = [
    ('wrong discriminant', 'ExactObstructions/Chirality/Boundary.lean', 'det (form K) = 5 :=', 'det (form K) = 4 :='),
    ('trivial line instead of sign', 'ExactObstructions/Chirality/Boundary.lean', 'border (sgn (Fin 5) g)', 'border 1'),
    ('wrong quotient vector', 'ExactObstructions/Chirality/Boundary.lean', 'if j = 3 then -1', 'if j = 3 then 1'),
    ('incorrect bound on repairs', 'ExactObstructions/Sos2Sat/HolderGap.lean', 'dot A D ≤ b * l1 D :=', 'dot A D ≤ b * l1 D / 2 :='),
    ('wrong Gram minor', 'ExactObstructions/Sos2Sat/HolderGap.lean', '81/4225', '80/4225'),
    ('wrong cycle cost', 'ExactObstructions/Sos2Sat/HolderGap.lean', 'cycleCost gram5 = 1/2', 'cycleCost gram5 = 1/3'),
    ('overstated gap', 'ExactObstructions/Sos2Sat/HolderGap.lean', 'blockPSD X → L ≤ cost X) → (m : Rat)/2', 'blockPSD X → L ≤ cost X) → (m : Rat)'),

    ('covariance update with a plus sign', 'ExactObstructions/SchurEig/ChainRule.lean', '  S - scale (quad S a + s)⁻¹ (outer (S.app a) (S.app a))', '  S + scale (quad S a + s)⁻¹ (outer (S.app a) (S.app a))'),
    ('permanent instead of determinant', 'ExactObstructions/ExactMatrix/Det.lean', 'if j % 2 = 0 then 1 else -1', 'if j % 2 = 0 then 1 else 1'),
    ('wrong cumulative gain', 'ExactObstructions/SchurEig/Witness.lean', 'theorem gains_value : gains model.XX (model.cond inverse) probes noise = 2648306 / 8281', 'theorem gains_value : gains model.XX (model.cond inverse) probes noise = 2648305 / 8281'),
    ('best score without the disturbance', 'ExactObstructions/SchurEig/Nuisance.lean', '      (s + M * M) / (s * (s + M * M * (1 + ρ * ρ))) := by\n  have h1', '      (s + M * M) / (s * (s + M * M * (1 + ρ))) := by\n  have h1'),
    ('wrong exact gain', 'ExactObstructions/SchurEig/Nuisance.lean', '(loading 1) = 2002', '(loading 1) = 2001'),
    ('wrong score after reversal', 'ExactObstructions/SchurEig/Nuisance.lean', 'condU (1/10) (vec2 0 1) = 1000', 'condU (1/10) (vec2 0 1) = 0'),
    ('stretching called harmless', 'ExactObstructions/SchurEig/Invariance.lean', '(Nuisance.best 1 10 (1/10))) ≠', '(Nuisance.best 1 10 (1/10))) ='),
    ('loss linear in the error', 'ExactObstructions/SchurEig/NoiseMismatch.lean', '((h - s) * (h - s)) / ((s + M * M) * lossDen ρ M s h) := by', '(h - s) / ((s + M * M) * lossDen ρ M s h) := by'),
    ('wrong exact loss', 'ExactObstructions/SchurEig/NoiseMismatch.lean', '27000000 / 55152069427', '27000001 / 55152069427'),
    ('interval up to one', 'ExactObstructions/SchurEig/Minimax.lean', 'PSD (model (4/5) (3/5) c).full ↔ 0 ≤ c ∧ c ≤ 24/25', 'PSD (model (4/5) (3/5) c).full ↔ 0 ≤ c ∧ c ≤ 1'),
    ('value with the anchor too small', 'ExactObstructions/SchurEig/Minimax.lean', '(vec2 83 50) (482/145) := by', '(vec2 83 50) (481/145) := by'),
    ('five times instead of six', 'ExactObstructions/SchurEig/Minimax.lean', 'w = 6 * v', 'w = 5 * v'),
    ('opposite orientation in the key lemma', 'ExactObstructions/Chirality/Frobenius.lean', '(hne : C ≠ 1) : det F = -1', '(hne : C ≠ 1) : det F = 1'),
    ('dihedral relation in the key lemma', 'ExactObstructions/Chirality/Frobenius.lean', '(hFC : F * C = C * (C * F))', '(hFC : F * C = C * (C * (C * (C * F))))'),
    ('obstruction claimed for odd permutations', 'ExactObstructions/Chirality/Obstruction.lean', '(hdet : ∀ g, det (φ g) = 1) :\n    ∀ g, Even g → φ g = 1 := by', '(hdet : ∀ g, det (φ g) = 1) :\n    ∀ g, ¬ Even g → φ g = 1 := by'),
    ('orientation of the five dimensional action', 'ExactObstructions/Chirality/Embeddings.lean', 'signedRep K g = 1 ∧ det (signedRep K g) = 1', 'signedRep K g = 1 ∧ det (signedRep K g) = -1'),
    ('wrong Gram matrix', 'ExactObstructions/Chirality/Embeddings.lean', 'intB K = fun i j => if i = j then 2 else 1', 'intB K = fun i j => if i = j then 1 else 0'),
    ('square root of six', 'ExactObstructions/Chirality/Embeddings.lean', 'theorem orthoFrame {s : K} (hs : s * s = 5)', 'theorem orthoFrame {s : K} (hs : s * s = 6)'),
    ('planted sorry', 'ExactObstructions/Chirality/GoldenField.lean', 'theorem root5_sq : root5 * root5 = 5 := by apply ext <;> decide +kernel', 'theorem root5_sq : root5 * root5 = 5 := by sorry'),
    ('planted axiom', 'ExactObstructions/Chirality/GoldenField.lean', 'theorem root5_sq : root5 * root5 = 5 := by apply ext <;> decide +kernel', 'axiom planted : root5 * root5 = 5\ntheorem root5_sq : root5 * root5 = 5 := planted'),
    ('compiled evaluation', 'ExactObstructions/SchurEig/Witness.lean', 'noise = 2648306 / 8281 := by\n  decide +kernel', 'noise = 2648306 / 8281 := by\n  native_decide'),
    ('certificate that is not positive semidefinite', 'ExactObstructions/Sos2Sat/Instances.lean', 'def c4Z : Mat Rat 4 4 := wgram (fun _ : Fin 2 => 1)', 'def c4Z : Mat Rat 4 4 := wgram (fun k : Fin 2 => if k.val = 0 then 1 else -1)'),
    ('satisfiable cycle', 'ExactObstructions/Sos2Sat/Instances.lean', 'def c4H : Mat Rat 4 4 := ofEdges 4 [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, -1)]', 'def c4H : Mat Rat 4 4 := ofEdges 4 [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1)]'),
    ('ratio below 7 claimed', 'ExactObstructions/Sos2Sat/Bounds.lean', '(k * offNormSq Z) < 8 := by', '(k * offNormSq Z) < 7 := by'),
    ('wrong ratio on the books', 'ExactObstructions/Sos2Sat/Book.lean', '(1 * offNormSq (bookZ T)) = 8 * T / (T + 8) := by', '(1 * offNormSq (bookZ T)) = 8 * T / (T + 7) := by'),
    ('sharpness claimed for the constant 8', 'ExactObstructions/Sos2Sat/Book.lean', '(C : Rat) (hC : C < 8) :', '(C : Rat) (hC : C ≤ 8) :'),
    ('wrong pairing on the books', 'ExactObstructions/Sos2Sat/Book.lean', 'pairing (bookZ T) (bookH T) = -4 * T := by', 'pairing (bookZ T) (bookH T) = -3 * T := by'),
    ('bound with the largest entry halved', 'ExactObstructions/Sos2Sat/Bounds.lean', '-pairing Z H ≤ 4 * frust H x * M := by\n  have h1', '-pairing Z H ≤ 2 * frust H x * M := by\n  have h1'),
    ('wrong least count on K8', 'ExactObstructions/Sos2Sat/Instances.lean', 'IsMinFrust (completeNeg 8) 12 ∧', 'IsMinFrust (completeNeg 8) 11 ∧'),
    ('planted sorry', 'ExactObstructions/Sos2Sat/Basic.lean', "    (subst h h' h''; decide +kernel)", '    sorry'),
    ('compiled evaluation', 'ExactObstructions/Sos2Sat/Instances.lean', 'have hp : pairing c4Z c4H = -7/4 := by decide +kernel', 'have hp : pairing c4Z c4H = -7/4 := by native_decide'),
]


def replace(path, old, new):
    text = path.read_text(encoding="utf-8")
    if text.count(old) != 1:
        raise SystemExit(f"text to replace occurs {text.count(old)} times in {path.name}: {old!r}")
    path.write_text(text.replace(old, new), encoding="utf-8")


def run(command, folder):
    done = subprocess.run(command, cwd=folder, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf-8", check=False)
    return done.returncode, done.stdout


def python_faults(box):
    for file in sorted({entry[1] for entry in PYTHON}):
        shutil.copy(ROOT / "oracles" / file, box / file)
        if run([sys.executable, "-I", "-B", str(box / file)], box)[0] != 0:
            raise SystemExit(f"the unchanged replay {file} fails")
    caught = 0
    for name, file, old, new, expected in PYTHON:
        source = ROOT / "oracles" / file
        script = box / file
        command = [sys.executable, "-I", "-B", str(script)]
        shutil.copy(source, script)
        replace(script, old, new)
        code, out = run(command, box)
        hit = [line for line in out.splitlines() if line.startswith("FAIL") and expected in line]
        ok = code == 1 and bool(hit) and "Traceback" not in out
        caught += ok
        print(f"{'caught' if ok else 'MISSED'}: {name}")
    return caught, len(PYTHON)


def lean_verdict(copy):
    code, out = run(["lake", "build", "--wfail"], copy)
    if code == 0:
        code, out = run(["lake", "env", "lean", "Audit.lean"], copy)
    return code, out


def lean_faults(box):
    first = box / "copy0"
    shutil.copytree(ROOT, first, ignore=shutil.ignore_patterns(".git"))
    code, out = lean_verdict(first)
    if code != 0:
        raise SystemExit("the unchanged package fails\n" + out)
    free = queue.Queue()
    free.put(first)
    for i in range(1, WORKERS):
        free.put(Path(shutil.copytree(first, box / f"copy{i}")))

    def plant(entry):
        _, file, old, new = entry
        copy = free.get()
        try:
            path = copy / file
            original = path.read_text(encoding="utf-8")
            replace(path, old, new)
            code, out = lean_verdict(copy)
            path.write_text(original, encoding="utf-8")
        finally:
            free.put(copy)
        return code != 0 and (f"error: {file}:" in out or "Audit.lean" in out), out

    caught = 0
    with ThreadPoolExecutor(WORKERS) as pool:
        for entry, (ok, out) in zip(LEAN, pool.map(plant, LEAN)):
            caught += ok
            print(f"{'caught' if ok else 'MISSED'}: {entry[0]}", flush=True)
            if not ok:
                print(out)
    return caught, len(LEAN)


def main():
    modes = {"python": python_faults, "lean": lean_faults}
    if len(sys.argv) != 2 or sys.argv[1] not in modes:
        raise SystemExit("usage: faults.py python|lean")
    with tempfile.TemporaryDirectory() as folder:
        caught, planted = modes[sys.argv[1]](Path(folder))
    print(f"{caught} of {planted} planted mistakes caught")
    return 0 if caught == planted else 1


if __name__ == "__main__":
    sys.exit(main())

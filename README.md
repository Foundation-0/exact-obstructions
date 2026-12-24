# exact-obstructions

Exact proofs that certain things cannot happen, checked by Lean 4 with no outside library. Every number is a rational number and every proof is checked by the Lean kernel. Small Python programs recompute the same facts by a different route.

The library has four parts:

| Library | What it proves |
|---|---|
| `ExactObstructions.ExactMatrix` | Sums, matrices and determinants of any size, shared by the other three |
| `ExactObstructions.SchurEig` | How to choose a measurement when only part of the unknown matters, and how the scores of a sequence of measurements multiply |
| `ExactObstructions.Chirality` | The 120 reorderings of five objects cannot act by four by four matrices of determinant one without the 60 even ones acting trivially |
| `ExactObstructions.Sos2Sat` | A sum of squares certificate that a signed 2-SAT instance cannot be satisfied, two bounds on how many constraints must fail, and the exact best constant `8` |

## Signed 2-SAT certificates (`Sos2Sat/`)

**The problem.** A *signed graph* has vertices and edges, and each edge carries a sign `+1` or `-1`. We give each vertex a value `x_i = 1` or `x_i = -1`. The edge `ij` with sign `s` asks for `x_i x_j = s`. An edge whose request fails is *frustrated*. Each request is two clauses of 2-SAT, `(x_i or -s x_j)` and `(-x_i or s x_j)`, so this is 2-SAT where clauses come in pairs (`edge_clauses`).

Write `k*` for the least number of frustrated edges over all `2^n` choices.

**The certificate.** Put the signs into a symmetric matrix `H` (zero off the edges) and take a matrix `Z` that is a sum of squares, `Z = Σ_k w_k b_k b_kᵀ` with `w_k ≥ 0`, and is zero off the diagonal and the edges. For every choice `x`,

```
0 ≤ xᵀ Z x = ⟨Z, I + H⟩ + 2 Σ_{edges ij} Z_ij (x_i x_j - s_ij)
```

(`quad_eq_pairing_add`). Only frustrated edges contribute to the sum. So a negative number `⟨Z, I + H⟩` proves that some edge is always frustrated, and its size bounds how many.

| Lean theorem | Statement, for any number of vertices |
|---|---|
| `unsat` | If `⟨Z, I + H⟩ < 0`, no choice satisfies every edge, and every choice frustrates at least one |
| `linf_bound` | `-⟨Z, I + H⟩ ≤ 4 k M` for every choice with `k` frustrated edges, if every entry of `Z` off the diagonal lies in `[-M, M]` |
| `frobenius_bound` | `(-⟨Z, I + H⟩)² ≤ 8 k ‖Z_off‖²` if `⟨Z, I + H⟩ ≤ 0`, where `‖Z_off‖²` is the sum of the squares of the entries off the diagonal |
| `frobenius_strict`, `ratio_lt_eight` | If `⟨Z, I + H⟩ < 0`, the last bound is strict. The ratio `(-⟨Z, I + H⟩)² / (k* ‖Z_off‖²)` is below `8` on every finite graph |
| `least_of_linf_eq` | If the bound with `M` is an equality for some choice, that choice is optimal: the certificate alone proves the value of `k*` |
| `unsat_least`, `linf_bound_least`, `frobenius_bound_least`, `frobenius_strict_least` | The same statements for `k*` |

**Why the ratio stays below 8.** Equality would need equality in the Cauchy-Schwarz inequality and `xᵀ Z x = 0`. The first makes `Z` a positive multiple of the frustration pattern off the diagonal. The second puts `x` in the kernel of `Z`. Row `i` of `Z x`, at a frustrated edge `ij`, is then a sum of terms that are all at least zero and one of them is positive, which is impossible.

**The constant 8 is the best possible.** The *book of `T` triangles* `B_T` has a spine edge `01` with sign `-1` and `T` pages `w`, each joined to `0` and `1` by edges with sign `+1`. Its certificate is one square per page, `(e₀ + e₁ - 2 e_w)(e₀ + e₁ - 2 e_w)ᵀ`.

| Lean theorem | Statement |
|---|---|
| `book_pairing`, `book_offNormSq` | `⟨Z_T, I + H⟩ = -4T` and `‖Z_off‖² = 2T(T + 8)` for every `T` |
| `book_least` | `k*(B_T) = 1` for every `T ≥ 1`. The lower bound comes from the certificate |
| `book_ratio` | The ratio is exactly `8T / (T + 8)` for every `T ≥ 1` |
| `book_linf_exact` | For every `T ≥ 2` the largest entry off the diagonal is `T` and `4 · 1 · T = -⟨Z_T, I + H⟩` |
| `eight_is_sharp` | For every rational `C < 8` there is `T ≥ 2` with `(-⟨Z_T, I + H⟩)² > C k*(B_T) ‖Z_off‖²`. So no constant below `8` works |

**Small graphs.** Each value is evaluated by the kernel.

| Lean theorem | Graph | `⟨Z, I + H⟩` | `k*` | Bound with `M` |
|---|---|---|---|---|
| `k6_exact` | `K₆`, all edges negative, `Z = J` | `-24` | `6` | equality |
| `k8_exact` | `K₈`, all edges negative, `Z = J` | `-48` | `12` | equality |
| `k33m_exact`, `k33m_unsat` | `K₃,₃` minus a perfect matching, plus two positive triangles, `t = 3/5` | `-12` | `3` | equality |
| `c4_unsat` | 4-cycle with one negative edge, `q = 3/4` | `-7/4` | `1` | `7/12` |
| `c5_unsat` | 5-cycle with one negative edge, `r = 5/6` | `-445/81` | `1` | `89/192` |
| `small_ratios` | the five graphs above | | | ratios `16/5`, `24/7`, `4050/1351`, `49/72`, `7921/21924` |

The certificates for the two cycles and the six vertex graph come from partial correlation matrices that cannot be completed, proved in [Foundation-0/quotient-lp-bounds#29](https://github.com/Foundation-0/quotient-lp-bounds/pull/29). They carry over to signed 2-SAT without change.

## Measurements (`SchurEig/`) and five objects (`Chirality/`)

These two parts were first proved in [Foundation-0/math0#323](https://github.com/Foundation-0/math0/pull/323). They are copied here with new module names and unchanged proofs.

**Measuring for a purpose.** Several sensors give noisy readings, and only a target `Y` matters. A *probe* is a weighted sum of the sensors, and its *score* is the strength of `Y` in the reading divided by the strength of everything else.

`chain_rule` and `gains_eq_det_ratio` show that the two covariance matrices (for unknown and for known `Y`) can be updated separately after each reading, and that the product of `1 + score` over the readings equals a ratio of determinants.

`Nuisance.lean` solves a two sensor model with a strong shared disturbance in closed form (`best_score`, `best_is_max`) and shows that the loudest reading or the most correlated sensor can be worse by a factor of `1002001/2001`. `NoiseMismatch.lean` gives the exact loss when the noise level is guessed wrong, and `Minimax.lean` gives the best guaranteed score when one correlation was never measured.

**Five objects in four dimensions.** `s5_hom_sl4_kills_a5`: let `K` be any field of characteristic zero. If `φ` maps the permutations of five letters to invertible four by four matrices over `K`, respects products, and every image has determinant one, then every even permutation maps to the identity.

No invariant form and no list of representations is assumed. The key step `frobenius_det` shows that four by four matrices with `C⁵ = I`, `F⁴ = I`, `F C = C² F` and `C ≠ I` have `det F = -1`. `stdRep_facts` gives an explicit faithful action over the rationals that preserves the form `I + J` (`J` is all ones), and `four_versus_five` puts it next to the rotations in five dimensions.

## Check it yourself

Lean 4.37.1 is selected by `lean-toolchain`. The Python files use only the standard library.

```bash
sha256sum -c SHA256SUMS
lake build --wfail
lake env lean Audit.lean
for m in ExactObstructions.ExactMatrix ExactObstructions.SchurEig ExactObstructions.Chirality ExactObstructions.Sos2Sat; do
  lake env leanchecker --fresh "$m" < /dev/null
done
for f in oracles/verify_*.py; do python3 -I -B "$f"; done
python3 -I -B oracles/faults.py python
python3 -I -B oracles/faults.py lean
```

`Audit.lean` reads every declaration from the compiled files and fails if one uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. It counts 397 theorems: 101 in `ExactMatrix`, 124 in `SchurEig`, 82 in `Chirality` and 90 in `Sos2Sat` (proof fields and instances included). There is no `sorry` and no `native_decide`.

The three oracles run 30, 9 and 81 exact checks and print the same output under `python3 -I -B`, `-I -O -B` and `-I -B -W error`. `oracles/faults.py` plants 58 mistakes one at a time (27 in the Python files, 31 in the Lean files, 18 of them in the 2-SAT part) and confirms that each one is rejected.

## Scope and earlier work

The certificate is weak duality for the semidefinite relaxation of the frustration index, the same relaxation that Goemans and Williamson (1995) used for maximum cut and MAX-2SAT. Balance and frustration in signed graphs go back to Harary (1953).

The two bounds, the strict inequality and the book family are elementary consequences worked out here with exact constants. No literature search was made for them, and no priority is claimed.

For the measurement results, choosing measurements by such scores goes back to Lindley (1956), Kiefer (1959) and Elfving (1952), surveyed by Chaloner and Verdinelli (1995). The update formulas are due to Sherman, Morrison and Woodbury (1950).

The obstruction for five objects also follows from the character theory of Frobenius and Schur: the four dimensional irreducible representations of `S₅` have determinant `-1` on a transposition.

Not covered: real numbers, logarithms and probability are not formalized; the obstruction is not proved in positive characteristic; the bounds are stated for one certificate at a time, not for the best certificate.

## License

Apache-2.0, see `LICENSE`.

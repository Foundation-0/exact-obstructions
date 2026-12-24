import ExactObstructions.ExactMatrix.Matrix

/-!
The determinant for every finite size, defined by expansion along the first row, and the facts used
later: it is linear in each row, vanishes when two rows agree, is multiplicative, and changes by the
factor `1 + vᵀ W u` when `u vᵀ` is added to a matrix with inverse `W`.
-/

namespace ExactObstructions.ExactMatrix

open Lean.Grind Mat

variable {K : Type} [CommRing K] {m n : Nat}

/-- The increasing list `0, 1, ...` with `j` left out. -/
def skip (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) := if k.val < j.val then k.castSucc else k.succ

theorem skip_val (j : Fin (n + 1)) (k : Fin n) :
    (skip j k).val = if k.val < j.val then k.val else k.val + 1 := by
  unfold skip; split <;> rfl

theorem skip_ne (j : Fin (n + 1)) (k : Fin n) : skip j k ≠ j := by
  intro h; have := congrArg Fin.val h; rw [skip_val] at this; split at this <;> omega

theorem skip_zero (k : Fin n) : skip 0 k = k.succ := by
  apply Fin.ext; rw [skip_val]; simp

theorem skip_succ_zero (j : Fin (n + 1)) : skip j.succ 0 = 0 := by
  apply Fin.ext; rw [skip_val]; simp

theorem skip_succ_succ (j : Fin (n + 1)) (k : Fin n) : skip j.succ k.succ = (skip j k).succ := by
  apply Fin.ext; rw [skip_val, Fin.val_succ, Fin.val_succ, Fin.val_succ, skip_val]
  split <;> split <;> omega

theorem sum_skip : ∀ {n : Nat} (j : Fin (n + 1)) (H : Fin (n + 1) → K),
    sum (fun k => H (skip j k)) = sum H - H j
  | 0, j, H => by
      have : j = 0 := by omega
      subst this; simp only [sum]; grind
  | n + 1, j, H => by
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [sum_congr fun k => congrArg H (skip_zero k)]
        conv => rhs; unfold sum
        grind
      · have ih := sum_skip j fun i => H i.succ
        have e : sum (fun k => H (skip j.succ k)) = H 0 + sum fun k => H (skip j k).succ := by
          conv => lhs; unfold sum
          simp only [skip_succ_zero]
          rw [sum_congr fun k => congrArg H (skip_succ_succ j k)]
        rw [e, ih]
        conv => rhs; unfold sum
        grind

/-- `1` for even positions and `-1` for odd ones. -/
def alternate (K : Type) [CommRing K] (j : Nat) : K := if j % 2 = 0 then 1 else -1

theorem alternate_succ (j : Nat) : alternate K (j + 1) = -alternate K j := by
  unfold alternate; split <;> split <;> first | omega | grind

/-- Remove the first row and column `j`. -/
def minor (A : Mat K (n + 1) (n + 1)) (j : Fin (n + 1)) : Mat K n n := fun r c => A r.succ (skip j c)

/-- The determinant, by expansion along the first row. -/
def det : {n : Nat} → Mat K n n → K
  | 0, _ => 1
  | _ + 1, A => sum fun j => alternate K j.val * (A 0 j * det (minor A j))

/-- Replace row `i` by `v`. -/
def setRow (A : Mat K m n) (i : Fin m) (v : Vec K n) : Mat K m n := fun r => if r = i then v else A r

omit [CommRing K] in
theorem setRow_same (A : Mat K m n) (i) (v : Vec K n) : setRow A i v i = v := by simp [setRow]
omit [CommRing K] in
theorem setRow_ne (A : Mat K m n) {i r} (v : Vec K n) (h : r ≠ i) : setRow A i v r = A r := by
  simp [setRow, h]
omit [CommRing K] in
theorem setRow_self (A : Mat K m n) (i) : setRow A i (A i) = A := by
  funext r; unfold setRow; split <;> simp_all
omit [CommRing K] in
theorem setRow_setRow (A : Mat K m n) (i) (u v : Vec K n) : setRow (setRow A i u) i v = setRow A i v := by
  funext r; unfold setRow; split <;> simp_all
omit [CommRing K] in
theorem setRow_comm (A : Mat K m n) {i j} (h : i ≠ j) (u v : Vec K n) :
    setRow (setRow A i u) j v = setRow (setRow A j v) i u := by
  funext r; unfold setRow; split <;> split <;> simp_all

/-- Linear in each row, and zero when two rows agree. -/
structure Alternating (D : Mat K m n → K) : Prop where
  add : ∀ A i u v, D (setRow A i fun j => u j + v j) = D (setRow A i u) + D (setRow A i v)
  smul : ∀ A i c v, D (setRow A i fun j => c * v j) = c * D (setRow A i v)
  alt : ∀ A i j, i ≠ j → A i = A j → D A = 0

namespace Alternating

variable {D : Mat K m n → K}

theorem zeroRow (h : Alternating D) (A i) : D (setRow A i fun _ => 0) = 0 := by
  have := h.smul A i 0 fun _ => 0
  rw [show (fun j : Fin n => (0 : K) * (fun _ => 0) j) = fun _ => 0 by funext j; grind] at this
  grind

/-- Adding a multiple of another row changes nothing. -/
theorem rowOp (h : Alternating D) (A) {i j} (hij : i ≠ j) (c : K) :
    D (setRow A i fun k => A i k + c * A j k) = D A := by
  have h1 : D (setRow A i (A j)) = 0 :=
    h.alt _ i j hij (by rw [setRow_same, setRow_ne _ _ hij.symm])
  have h2 := h.add A i (A i) fun k => c * A j k
  rw [h.smul A i c (A j), h1, setRow_self] at h2
  rw [h2]; grind

/-- Exchanging two rows changes the sign. -/
theorem swap (h : Alternating D) (A) {i j} (hij : i ≠ j) (u v : Vec K n) :
    D (setRow (setRow A i u) j v) = -D (setRow (setRow A i v) j u) := by
  have z (w : Vec K n) : D (setRow (setRow A i w) j w) = 0 :=
    h.alt _ i j hij (by rw [setRow_ne _ _ hij, setRow_same, setRow_same])
  have e := z fun k => u k + v k
  rw [h.add, setRow_comm _ hij, h.add, setRow_comm _ hij, h.add, setRow_comm _ hij.symm,
    setRow_comm _ hij.symm, setRow_comm _ hij.symm, setRow_comm _ hij.symm, z, z] at e
  grind

theorem sumRow (h : Alternating D) (A i) : ∀ {p : Nat} (c : Fin p → K) (w : Fin p → Vec K n),
    D (setRow A i fun j => sum fun q => c q * w q j) = sum fun q => c q * D (setRow A i (w q))
  | 0, _, _ => h.zeroRow A i
  | p + 1, c, w => by
      simp only [sum]
      rw [h.add A i (fun j => c 0 * w 0 j) fun j => sum fun q : Fin p => c q.succ * w q.succ j,
        h.smul, sumRow h A i (fun q => c q.succ) fun q => w q.succ]

end Alternating

omit [CommRing K] in
theorem minor_setRow_zero (A : Mat K (n + 1) (n + 1)) (v j) : minor (setRow A 0 v) j = minor A j := by
  funext r; funext c
  exact congrFun (setRow_ne A v (Fin.succ_ne_zero r)) _

omit [CommRing K] in
theorem minor_setRow_succ (A : Mat K (n + 1) (n + 1)) (i v j) :
    minor (setRow A i.succ v) j = setRow (minor A j) i fun c => v (skip j c) := by
  funext r; funext c
  simp only [minor, setRow, Fin.succ_inj]; split <;> rfl

theorem det_setRow_zero (A : Mat K (n + 1) (n + 1)) (v) :
    det (setRow A 0 v) = sum fun j => alternate K j.val * (v j * det (minor A j)) :=
  sum_congr fun j => by rw [setRow_same, minor_setRow_zero]

/-- Column index `c` after two columns `j ≠ l` are left out. It is symmetric in `j` and `l`. -/
def skipTwo (j l : Fin (n + 2)) (c : Fin n) : Fin (n + 2) :=
  ⟨if c.val < min j.val l.val then c.val else if c.val + 1 < max j.val l.val then c.val + 1
    else c.val + 2, by split <;> (try split) <;> omega⟩

theorem skipTwo_comm (j l : Fin (n + 2)) (c : Fin n) : skipTwo j l c = skipTwo l j c := by
  apply Fin.ext; simp only [skipTwo, Nat.min_comm j.val, Nat.max_comm j.val]

theorem skip_skip (j : Fin (n + 2)) (k : Fin (n + 1)) (c : Fin n) :
    skip j (skip k c) = skipTwo j (skip j k) c := by
  apply Fin.ext
  simp only [skipTwo, skip_val]
  repeat' split
  all_goals omega

/-- The first two rows agree. -/
theorem det_first_two (A : Mat K (n + 2) (n + 2)) (h : A 0 = A 1) : det A = 0 := by
  let N : Fin (n + 2) → Fin (n + 2) → K := fun j l => det fun r c => A r.succ.succ (skipTwo j l c)
  have N_comm (j l) : N j l = N l j := congrArg det (by
    funext r; funext c; rw [skipTwo_comm])
  let G : Fin (n + 2) → Fin (n + 2) → K := fun j l =>
    if l = j then 0 else
      (if l.val < j.val then 1 else -1) * (alternate K j.val * alternate K l.val) *
        (A 0 j * A 0 l) * N j l
  have e : det A = sum fun j => sum fun l => G j l := by
    refine sum_congr fun j => ?_
    have hj : G j j = 0 := by simp [G]
    have := sum_skip j fun l => G j l
    simp only [hj] at this
    rw [show sum (G j) = sum fun k => G j (skip j k) by rw [this]; grind]
    simp only [det]
    rw [← sum_mul_left, ← sum_mul_left]
    refine sum_congr fun k => ?_
    have hm : det (minor (minor A j) k) = N j (skip j k) := congrArg det (by
      funext r; funext c; exact congrArg (A r.succ.succ) (skip_skip j k c))
    have h1 : minor A j 0 k = A 0 (skip j k) := by rw [h]; rfl
    rw [hm, h1]
    simp only [G, skip_ne, ite_false, skip_val]
    by_cases hk : k.val < j.val
    · simp only [hk, ite_true]; grind
    · simp only [hk, ite_false, alternate_succ, show ¬ k.val + 1 < j.val by omega]; grind
  rw [e]
  refine sum_antisymm G (fun i => by simp [G]) fun i j => ?_
  by_cases hij : i = j
  · subst hij; simp [G]; grind
  · have h1 : j ≠ i := fun h => hij h.symm
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [G, hij, h1, ite_false, N_comm j i]
    by_cases hlt : i.val < j.val
    · simp only [hlt, show ¬ j.val < i.val by omega, ite_true, ite_false]; grind
    · simp only [hlt, show j.val < i.val by omega, ite_true, ite_false]; grind

theorem det_alternating : ∀ {n : Nat}, Alternating (det : Mat K n n → K)
  | 0 => ⟨fun _ i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0⟩
  | n + 1 => by
    have ih := det_alternating (n := n)
    have hsucc : ∀ (A : Mat K (n + 1) (n + 1)) (i j : Fin n), i ≠ j → A i.succ = A j.succ → det A = 0 := by
      intro A i j hij h
      refine sum_eq_zero fun c => ?_
      rw [ih.alt (minor A c) i j hij (by funext x; simp only [minor]; rw [h])]; grind
    refine ⟨fun A i => ?_, fun A i => ?_, ?_⟩
    · refine Fin.cases (fun u v => ?_) (fun i u v => ?_) i
      · simp only [det_setRow_zero]; rw [← sum_add]; exact sum_congr fun _ => by grind
      · simp only [det, minor_setRow_succ]
        rw [← sum_add]
        refine sum_congr fun c => ?_
        rw [ih.add (minor A c) i (fun x => u (skip c x)) fun x => v (skip c x)]
        simp only [setRow_ne _ _ (Fin.succ_ne_zero i).symm]; grind
    · refine Fin.cases (fun c v => ?_) (fun i c v => ?_) i
      · simp only [det_setRow_zero]; rw [← sum_mul_left]; exact sum_congr fun _ => by grind
      · simp only [det, minor_setRow_succ]
        rw [← sum_mul_left]
        refine sum_congr fun q => ?_
        rw [ih.smul (minor A q) i c fun x => v (skip q x)]
        simp only [setRow_ne _ _ (Fin.succ_ne_zero i).symm]; grind
    · -- two equal rows, one of which may be the first
      have hzero : ∀ (A : Mat K (n + 1) (n + 1)) (j : Fin n), A 0 = A j.succ → det A = 0 := by
        match n, ih, hsucc with
        | 0, _, _ => exact fun _ j => j.elim0
        | n + 1, ih, hsucc =>
          intro A j h
          by_cases hj : j = 0
          · subst hj; exact det_first_two A h
          · -- exchange rows `1` and `j + 1` inside every minor
            let B := setRow (setRow A 1 (A j.succ)) j.succ (A 1)
            have hj1 : j.succ ≠ 1 := fun e => hj (Fin.succ_inj.mp e)
            have hB : det B = 0 := det_first_two B (by
              simp only [B]
              rw [setRow_ne _ _ (Fin.succ_ne_zero j).symm, setRow_ne _ _ (by simp),
                setRow_ne _ _ hj1.symm, setRow_same, h])
            have hAB : det B = -det A := by
              have h0 : B 0 = A 0 := by
                simp only [B]
                rw [setRow_ne _ _ (Fin.succ_ne_zero j).symm, setRow_ne _ _ (by simp)]
              simp only [det]
              rw [show ∀ x : K, -x = (-1) * x from fun x => by grind, ← sum_mul_left]
              refine sum_congr fun c => ?_
              have hm : det (minor B c) = -det (minor A c) := by
                have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
                simp only [B, h1, minor_setRow_succ]
                have := ih.swap (minor A c) (i := 0) (j := j) (Ne.symm hj)
                  (minor A c j) (minor A c 0)
                rw [setRow_self, setRow_self] at this
                exact this
              have := hm
              simp only [det] at this
              rw [h0, this]; grind
            rw [hB] at hAB; grind
      intro A i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _ h; exact hzero A j h
      · intro _ h; exact hzero A i h.symm
      · intro hij h; exact hsucc A i j (fun e => hij (by rw [e])) h

theorem det_one : ∀ {n : Nat}, det (1 : Mat K n n) = 1
  | 0 => rfl
  | n + 1 => by
      have e : minor (1 : Mat K (n + 1) (n + 1)) 0 = 1 := by
        funext r; funext c
        simp only [minor, skip_zero, one_apply, Fin.succ_inj]
      have := sum_pick (0 : Fin (n + 1)) fun j =>
        alternate K j.val * det (minor (1 : Mat K (n + 1) (n + 1)) j)
      rw [e, det_one] at this
      simp only [det]
      rw [sum_congr (g := fun j => if j = 0 then
        alternate K j.val * det (minor (1 : Mat K (n + 1) (n + 1)) j) else 0) fun j => ?_, this]
      · simp [alternate]; grind
      · rw [one_apply]
        by_cases h : j = 0
        · simp only [h, ite_true]; grind
        · simp only [h, Ne.symm h, ite_false]; grind

namespace Alternating

variable {D : Mat K m n → K}

/-- Adding multiples of one row to all the others changes nothing. -/
theorem rowOps (h : Alternating D) (A : Mat K m n) (i₀ : Fin m) (c : Fin m → K) (hc : c i₀ = 0) :
    D (fun r k => A r k + c r * A i₀ k) = D A := by
  have step : ∀ t, t ≤ m → D (fun r k => A r k + (if r.val < t then c r else 0) * A i₀ k) = D A := by
    intro t
    induction t with
    | zero => intro _; congr 1; funext r; funext k; simp; grind
    | succ t ih =>
      intro ht
      rw [← ih (by omega)]
      by_cases hi : t = i₀.val
      · congr 1; funext r; funext k
        by_cases hr : r = i₀
        · subst hr; rw [hc]; simp
        · have : r.val ≠ i₀.val := fun e => hr (Fin.ext e)
          rw [show (if r.val < t + 1 then c r else 0) = if r.val < t then c r else 0 by
            split <;> split <;> first | rfl | omega]
      · rw [← h.rowOp (fun r k => A r k + (if r.val < t then c r else 0) * A i₀ k)
          (i := ⟨t, ht⟩) (j := i₀) (fun e => hi (congrArg Fin.val e)) (c ⟨t, ht⟩)]
        congr 1; funext r; funext k
        simp only [setRow, hc]
        by_cases hr : r = ⟨t, ht⟩
        · subst hr; simp only [ite_true, Nat.lt_irrefl, ite_false, Nat.lt_succ_self]
          split <;> grind
        · have : r.val ≠ t := fun e => hr (Fin.ext e)
          rw [show (if r.val < t + 1 then c r else 0) = if r.val < t then c r else 0 by
            split <;> split <;> first | rfl | omega]
          simp only [hr, ite_false]
  rw [← step m (Nat.le_refl m)]
  congr 1; funext r; funext k; simp

end Alternating

/-- First row `e_j`, then the rows of `M` with a zero inserted in column `j`. -/
def insertUnit (j : Fin (n + 1)) (M : Mat K n n) : Mat K (n + 1) (n + 1) := fun r =>
  Fin.cases ((1 : Mat K (n + 1) (n + 1)) j)
    (fun r c => sum fun q => M r q * (1 : Mat K (n + 1) (n + 1)) (skip j q) c) r

theorem insertUnit_setRow (j : Fin (n + 1)) (M : Mat K n n) (i v) :
    insertUnit j (setRow M i v) = setRow (insertUnit j M) i.succ
      fun c => sum fun q => v q * (1 : Mat K (n + 1) (n + 1)) (skip j q) c := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · rw [setRow_ne _ _ (Fin.succ_ne_zero i).symm]; rfl
  · by_cases h : r = i
    · subst h; rw [setRow_same]; funext c; simp only [insertUnit, Fin.cases_succ, setRow_same]
    · rw [setRow_ne _ _ fun e => h (Fin.succ_inj.mp e)]; funext c
      simp only [insertUnit, Fin.cases_succ, setRow_ne _ _ h]

theorem insertUnit_alternating {D : Mat K (n + 1) (n + 1) → K} (h : Alternating D) (j) :
    Alternating fun M => D (insertUnit j M) := by
  refine ⟨fun M i u v => ?_, fun M i c v => ?_, fun M i i' hi e => ?_⟩
  · simp only [insertUnit_setRow]
    rw [← h.add]; congr 2; funext c; rw [← sum_add]; exact sum_congr fun _ => by grind
  · simp only [insertUnit_setRow]
    rw [← h.smul]; congr 2; funext c; rw [← sum_mul_left]; exact sum_congr fun _ => by grind
  · refine h.alt _ i.succ i'.succ (fun h => hi (Fin.succ_inj.mp h)) ?_
    funext c; simp only [insertUnit, Fin.cases_succ, e]

theorem insertUnit_one_succ (j : Fin (n + 1)) (r : Fin n) :
    insertUnit j (1 : Mat K n n) r.succ = (1 : Mat K (n + 1) (n + 1)) (skip j r) := by
  funext c
  simp only [insertUnit, Fin.cases_succ]
  rw [← sum_pick r fun q => (1 : Mat K (n + 1) (n + 1)) (skip j q) c]
  refine sum_congr fun q => ?_
  rw [one_apply r q]
  by_cases h : q = r
  · simp only [h, ite_true]; grind
  · simp only [h, Ne.symm h, ite_false]; grind

theorem insertUnit_one {D : Mat K (n + 1) (n + 1) → K} (h : Alternating D) :
    ∀ (t : Nat) (ht : t < n + 1), D (insertUnit ⟨t, ht⟩ 1) = alternate K t * D 1
  | 0, _ => by
      have : insertUnit (⟨0, by omega⟩ : Fin (n + 1)) (1 : Mat K n n) = 1 := by
        funext r
        refine Fin.cases rfl (fun r => ?_) r
        rw [insertUnit_one_succ]; exact congrArg _ (skip_zero r)
      rw [this]; simp [alternate]; grind
  | t + 1, ht => by
      have ih := insertUnit_one h t (by omega)
      have hs := h.swap (insertUnit ⟨t, by omega⟩ (1 : Mat K n n)) (i := 0)
        (j := ⟨t + 1, ht⟩) (fun e => by have := congrArg Fin.val e; simp at this)
        ((1 : Mat K (n + 1) (n + 1)) ⟨t, by omega⟩) ((1 : Mat K (n + 1) (n + 1)) ⟨t + 1, ht⟩)
      have hrow : (⟨t + 1, ht⟩ : Fin (n + 1)) = (⟨t, by omega⟩ : Fin n).succ := rfl
      have e1 : setRow (setRow (insertUnit ⟨t, by omega⟩ (1 : Mat K n n)) 0
          ((1 : Mat K (n + 1) (n + 1)) ⟨t, by omega⟩)) ⟨t + 1, ht⟩
          ((1 : Mat K (n + 1) (n + 1)) ⟨t + 1, ht⟩) = insertUnit ⟨t, by omega⟩ 1 := by
        funext r
        refine Fin.cases ?_ (fun r => ?_) r
        · rw [hrow, setRow_ne _ _ (Fin.succ_ne_zero _).symm, setRow_same]; rfl
        · by_cases hr : r = ⟨t, by omega⟩
          · subst hr; rw [hrow, setRow_same, insertUnit_one_succ]
            refine congrArg _ (Fin.ext ?_); rw [skip_val]; simp
          · rw [hrow, setRow_ne _ _ fun e => hr (Fin.succ_inj.mp e), setRow_ne _ _ (Fin.succ_ne_zero _)]
      have e2 : setRow (setRow (insertUnit ⟨t, by omega⟩ (1 : Mat K n n)) 0
          ((1 : Mat K (n + 1) (n + 1)) ⟨t + 1, ht⟩)) ⟨t + 1, ht⟩
          ((1 : Mat K (n + 1) (n + 1)) ⟨t, by omega⟩) = insertUnit ⟨t + 1, ht⟩ 1 := by
        funext r
        refine Fin.cases ?_ (fun r => ?_) r
        · rw [hrow, setRow_ne _ _ (Fin.succ_ne_zero _).symm, setRow_same]; rfl
        · by_cases hr : r = ⟨t, by omega⟩
          · subst hr; rw [hrow, setRow_same, insertUnit_one_succ]
            refine congrArg _ (Fin.ext ?_); rw [skip_val]; simp
          · rw [hrow, setRow_ne _ _ fun e => hr (Fin.succ_inj.mp e), setRow_ne _ _ (Fin.succ_ne_zero _),
              insertUnit_one_succ, insertUnit_one_succ]
            have : r.val ≠ t := fun e => hr (Fin.ext e)
            refine congrArg _ (Fin.ext ?_); rw [skip_val, skip_val]; simp only [Fin.val_succ]
            split <;> split <;> omega
      rw [e1, e2, ih] at hs
      rw [alternate_succ]; grind

/-- Every alternating function of the rows is the determinant times its value at the identity. -/
theorem Alternating.eq_det : ∀ {n : Nat} {D : Mat K n n → K}, Alternating D → ∀ A, D A = det A * D 1
  | 0, D, _, A => by
      have : A = 1 := funext fun i => i.elim0
      rw [this, det_one]; grind
  | n + 1, D, h, A => by
      have e0 : D A = sum fun j => A 0 j * D (setRow A 0 ((1 : Mat K (n + 1) (n + 1)) j)) := by
        rw [← h.sumRow A 0 (A 0) (1 : Mat K (n + 1) (n + 1))]
        have : (fun c => sum fun q => A 0 q * (1 : Mat K (n + 1) (n + 1)) q c) = A 0 :=
          congrFun (Mat.mul_one A) 0
        rw [this, setRow_self]
      rw [e0]; simp only [det]; rw [← sum_mul_right]
      refine sum_congr fun j => ?_
      have clear : D (setRow A 0 ((1 : Mat K (n + 1) (n + 1)) j)) = D (insertUnit j (minor A j)) := by
        rw [← h.rowOps (setRow A 0 ((1 : Mat K (n + 1) (n + 1)) j)) 0
          (fun r => Fin.cases 0 (fun r => -A r.succ j) r) rfl]
        congr 1; funext r; funext c
        refine Fin.cases ?_ (fun r => ?_) r
        · simp only [setRow_same, insertUnit, Fin.cases_zero]; grind
        · simp only [setRow_same, setRow_ne _ _ (Fin.succ_ne_zero r), insertUnit, Fin.cases_succ, minor]
          rw [sum_skip j fun q => A r.succ q * (1 : Mat K (n + 1) (n + 1)) q c]
          have : (sum fun q => A r.succ q * (1 : Mat K (n + 1) (n + 1)) q c) = A r.succ c :=
            congrFun (congrFun (Mat.mul_one A) r.succ) c
          rw [this]; grind
      rw [clear, (insertUnit_alternating h j).eq_det (minor A j), insertUnit_one h j.val j.isLt]
      grind

/-- The determinant is multiplicative. -/
theorem det_mul (A B : Mat K n n) : det (A * B) = det A * det B := by
  have row (A : Mat K n n) (i v) :
      setRow A i v * B = setRow (A * B) i fun c => sum fun p => v p * B p c := by
    funext r; by_cases h : r = i
    · subst h; rw [setRow_same]; funext c; simp only [mul_apply, setRow_same]
    · rw [setRow_ne _ _ h]; funext c; simp only [mul_apply, setRow_ne _ _ h]
  have h : Alternating fun A : Mat K n n => det (A * B) := by
    refine ⟨fun A i u v => ?_, fun A i c v => ?_, fun A i j hij e => ?_⟩
    · simp only [row]; rw [← det_alternating.add]; congr 2; funext c
      rw [← sum_add]; exact sum_congr fun _ => by grind
    · simp only [row]; rw [← det_alternating.smul]; congr 2; funext c
      rw [← sum_mul_left]; exact sum_congr fun _ => by grind
    · exact det_alternating.alt _ i j hij (by funext c; simp only [mul_apply, e])
  have := h.eq_det A
  simpa only [Mat.one_mul] using this

theorem IsInv.det_mul_det {A W : Mat K n n} (h : IsInv A W) : det A * det W = 1 := by
  rw [← det_mul, h.right, det_one]

/-- A zero first column gives determinant zero. -/
theorem det_zero_column (A : Mat K (n + 1) (n + 1)) (h : ∀ r, A r 0 = 0) : det A = 0 := by
  have e : A * setRow (1 : Mat K (n + 1) (n + 1)) 0 (fun _ => 0) = A := by
    conv => rhs; rw [← Mat.mul_one A]
    funext i; funext j
    refine sum_congr fun p => ?_
    refine Fin.cases ?_ (fun p => ?_) p
    · rw [h, setRow_same]; grind
    · rw [setRow_ne _ _ (Fin.succ_ne_zero p)]
  rw [← e, det_mul, det_alternating.zeroRow]; grind

/-- The matrix `[[p, qᵀ], [r, M]]`. -/
def border (p : K) (q r : Vec K n) (M : Mat K n n) : Mat K (n + 1) (n + 1) := fun i j =>
  Fin.cases (Fin.cases p q j) (fun i => Fin.cases (r i) (M i) j) i

omit [CommRing K] in
theorem border_ext (A : Mat K (n + 1) (n + 1)) :
    A = border (A 0 0) (fun j => A 0 j.succ) (fun i => A i.succ 0) fun i j => A i.succ j.succ := by
  funext i; funext j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl

theorem border_mul (p p' : K) (q r q' r' : Vec K n) (M M' : Mat K n n) :
    border p q r M * border p' q' r' M' =
      border (p * p' + dot q r') (fun j => p * q' j + dot q fun i => M' i j)
        (fun i => r i * p' + dot (M i) r') (outer r q' + M * M') := by
  funext i; funext j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl

omit [CommRing K] in
theorem minor_border (p : K) (q r : Vec K n) (M : Mat K n n) : minor (border p q r M) 0 = M := by
  funext i; funext j; simp only [minor, skip_zero, border, Fin.cases_succ]

theorem det_succ (A : Mat K (n + 1) (n + 1)) : det A = A 0 0 * det (minor A 0) +
    sum fun j : Fin n => alternate K (j.val + 1) * (A 0 j.succ * det (minor A j.succ)) := by
  have : det A = alternate K 0 * (A 0 0 * det (minor A 0)) +
    sum fun j : Fin n => alternate K (j.val + 1) * (A 0 j.succ * det (minor A j.succ)) := rfl
  rw [this]; simp [alternate]; grind

theorem det_border_lower (p : K) (r : Vec K n) (M : Mat K n n) :
    det (border p (fun _ => 0) r M) = p * det M := by
  rw [det_succ, minor_border, sum_eq_zero fun j => by
    simp only [border, Fin.cases_zero, Fin.cases_succ]; grind]
  simp only [border, Fin.cases_zero]; grind

theorem det_border_upper : ∀ {n : Nat} (p : K) (q : Vec K n) (M : Mat K n n),
    det (border p q (fun _ => 0) M) = p * det M
  | 0, p, q, M => by
      rw [show q = fun _ => 0 from funext fun i => i.elim0]; exact det_border_lower _ _ _
  | n + 1, p, q, M => by
      rw [det_succ, minor_border, sum_eq_zero fun j => by
        rw [det_zero_column (minor _ j.succ) fun r => by simp only [minor, skip_succ_zero]; rfl]; grind]
      simp only [border, Fin.cases_zero]; grind

/-- Adding `u vᵀ` to the identity. -/
theorem det_one_add_outer (u v : Vec K n) : det (1 + outer u v) = 1 + dot v u := by
  have h1 : border 1 (fun _ => 0) u 1 * border 1 (fun j => -v j) (fun _ => 0) (1 + outer u v) =
      border 1 (fun j => -v j) u 1 := by
    rw [border_mul]
    congr 1
    · rw [dot, sum_eq_zero fun i => by grind]; grind
    · funext j; rw [dot, sum_eq_zero fun i => by grind]; grind
    · funext i; rw [dot, sum_eq_zero fun i => by grind]; grind
    · rw [Mat.one_mul]; apply Mat.ext; intro i j; simp only [add_apply, outer_apply]; grind
  have h2 : border 1 v (fun _ => 0) 1 * border 1 (fun j => -v j) u 1 =
      border (1 + dot v u) (fun _ => 0) u 1 := by
    rw [border_mul]
    congr 1
    · grind
    · funext j
      have := congrFun (congrFun (Mat.mul_one (fun (_ : Fin 1) => v)) 0) j
      simp only [mul_apply] at this
      rw [dot, this]; grind
    · funext i
      have := congrFun (congrFun (Mat.one_mul (fun i (_ : Fin 1) => u i)) i) 0
      simp only [mul_apply] at this
      rw [dot, this]; grind
    · rw [Mat.mul_one]; apply Mat.ext; intro i j; simp only [add_apply, outer_apply]; grind
  have e1 := congrArg det h1
  have e2 := congrArg det h2
  rw [det_mul, det_border_lower, det_border_upper, det_one] at e1
  rw [det_mul, det_border_upper, det_border_lower, det_one, ← e1] at e2
  grind

/-- Adding `u vᵀ` to a matrix with inverse `W` multiplies the determinant by `1 + vᵀ W u`. -/
theorem det_add_outer {A W : Mat K n n} (h : IsInv A W) (u v : Vec K n) :
    det (A + outer u v) = det A * (1 + dot v (W.app u)) := by
  rw [← det_one_add_outer, ← det_mul, Mat.mul_add, Mat.mul_one, mul_outer, ← app_mul, h.right]
  congr 2
  apply Mat.ext; intro i j
  have := congrFun (congrFun (Mat.one_mul (fun i (_ : Fin 1) => u i)) i) 0
  simp only [mul_apply] at this
  simp only [outer_apply, app, this]

/-- Eliminating the first row and column with a nonzero corner entry. -/
theorem det_pivot {F : Type} [Field F] {p : F} (hp : p ≠ 0) (q r : Vec F n) (M : Mat F n n) :
    det (border p q r M) = p * det (M - scale p⁻¹ (outer r q)) := by
  have h : border 1 (fun _ => 0) (fun i => r i * p⁻¹) 1 *
      border p q (fun _ => 0) (M - scale p⁻¹ (outer r q)) = border p q r M := by
    rw [border_mul]
    congr 1
    · rw [dot, sum_eq_zero fun i => by grind]; grind
    · funext j; rw [dot, sum_eq_zero fun i => by grind]; grind
    · funext i; rw [dot, sum_eq_zero fun i => by grind]; grind
    · rw [Mat.one_mul]; apply Mat.ext; intro i j
      simp only [add_apply, sub_apply, outer_apply, scale_apply]; grind
  rw [← h, det_mul, det_border_lower, det_border_upper, det_one]; grind

end ExactObstructions.ExactMatrix

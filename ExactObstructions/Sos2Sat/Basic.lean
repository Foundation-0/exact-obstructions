import ExactObstructions.SchurEig.Basic

/-!
Signed graphs, assignments of signs to the vertices, frustrated edges, and the pairing `⟨Z, I + H⟩`.

A signed graph on `n` vertices is a symmetric matrix `H` with zero diagonal and entries in
`{-1, 0, 1}`. The edge `ij` asks for `x i * x j = H i j`. It is *frustrated* by `x` when this fails.
Each such constraint is the conjunction of two clauses with two literals each, so a signed graph is
an instance of 2-SAT whose clauses come in pairs (`edge_clauses`).
-/

namespace ExactObstructions.Sos2Sat

open ExactMatrix ExactMatrix.Mat SchurEig

variable {n : Nat}

/-! ### Sums over ordered pairs -/

/-- Sum over all ordered pairs `(i, j)`. -/
def dsum (f : Fin n → Fin n → Rat) : Rat := sum fun i => sum fun j => f i j

theorem dsum_congr {f g : Fin n → Fin n → Rat} (h : ∀ i j, f i j = g i j) : dsum f = dsum g :=
  sum_congr fun i => sum_congr fun j => h i j

theorem dsum_add (f g : Fin n → Fin n → Rat) :
    dsum (fun i j => f i j + g i j) = dsum f + dsum g := by
  simp only [dsum]; rw [← sum_add]; exact sum_congr fun i => sum_add _ _

theorem dsum_sub (f g : Fin n → Fin n → Rat) :
    dsum (fun i j => f i j - g i j) = dsum f - dsum g := by
  simp only [dsum]; rw [← sum_sub]; exact sum_congr fun i => sum_sub _ _

theorem dsum_mul_left (c : Rat) (f : Fin n → Fin n → Rat) :
    dsum (fun i j => c * f i j) = c * dsum f := by
  simp only [dsum]; rw [← sum_mul_left]; exact sum_congr fun i => sum_mul_left _ _

theorem dsum_nonneg {f : Fin n → Fin n → Rat} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ dsum f :=
  sum_nonneg _ fun i => sum_nonneg _ fun j => h i j

theorem dsum_le {f g : Fin n → Fin n → Rat} (h : ∀ i j, f i j ≤ g i j) : dsum f ≤ dsum g := by
  have := dsum_nonneg (f := fun i j => g i j - f i j) fun i j => by have := h i j; grind
  rw [dsum_sub] at this; grind

theorem eq_zero_of_sum_nonneg : ∀ {n : Nat} {f : Fin n → Rat}, (∀ i, 0 ≤ f i) → sum f = 0 →
    ∀ i, f i = 0
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, f, h, hs => by
      simp only [sum] at hs
      have h1 := h 0
      have h2 := sum_nonneg (fun i => f i.succ) fun i => h i.succ
      have h3 : f 0 = 0 := by grind
      have h4 := eq_zero_of_sum_nonneg (f := fun i => f i.succ) (fun i => h i.succ) (by grind)
      exact fun i => Fin.cases h3 h4 i

theorem single_le_sum : ∀ {n : Nat} {f : Fin n → Rat}, (∀ i, 0 ≤ f i) → ∀ j, f j ≤ sum f
  | 0, _, _ => fun j => j.elim0
  | _ + 1, f, h => by
      intro j
      simp only [sum]
      have h2 := sum_nonneg (fun i => f i.succ) fun i => h i.succ
      refine Fin.cases ?_ (fun j' => ?_) j
      · grind
      · have := single_le_sum (f := fun i => f i.succ) (fun i => h i.succ) j'
        have := h 0; grind

theorem eq_zero_of_dsum_nonneg {f : Fin n → Fin n → Rat} (h : ∀ i j, 0 ≤ f i j) (hs : dsum f = 0) :
    ∀ i j, f i j = 0 := fun i j =>
  eq_zero_of_sum_nonneg (h i)
    (eq_zero_of_sum_nonneg (fun i => sum_nonneg _ (h i)) hs i) j

theorem single_le_dsum {f : Fin n → Fin n → Rat} (h : ∀ i j, 0 ≤ f i j) (i j : Fin n) :
    f i j ≤ dsum f :=
  Rat.le_trans (single_le_sum (h i) j) (single_le_sum (fun i => sum_nonneg _ (h i)) i)

theorem sum_const_rat : ∀ {n : Nat} (c : Rat), sum (fun _ : Fin n => c) = (n : Rat) * c
  | 0, _ => by simp only [sum]; grind
  | n + 1, c => by simp only [sum]; rw [sum_const_rat, Rat.natCast_add]; grind

/-- A sum of natural numbers is a natural number. -/
theorem sum_natCast : ∀ {n : Nat} {f : Fin n → Rat}, (∀ i, ∃ m : Nat, f i = m) → ∃ m : Nat, sum f = m
  | 0, _, _ => ⟨0, rfl⟩
  | _ + 1, f, h => by
      obtain ⟨a, ha⟩ := h 0
      obtain ⟨b, hb⟩ := sum_natCast (f := fun i => f i.succ) fun i => h i.succ
      exact ⟨a + b, by simp only [sum]; rw [ha, hb, Rat.natCast_add]⟩

/-! ### Signed graphs and assignments -/

/-- `H` is a signed graph: symmetric, zero diagonal, entries `-1`, `0` or `1`. -/
structure Signed (H : Mat Rat n n) : Prop where
  symm : ∀ i j, H i j = H j i
  diag : ∀ i, H i i = 0
  sign : ∀ i j, H i j = 0 ∨ H i j = 1 ∨ H i j = -1

/-- `x` gives every vertex the value `1` or `-1`. -/
def Spin (x : Vec Rat n) : Prop := ∀ i, x i = 1 ∨ x i = -1

/-- `x` satisfies every edge constraint `x i * x j = H i j`. -/
def Satisfies (H : Mat Rat n n) (x : Vec Rat n) : Prop := ∀ i j, H i j ≠ 0 → x i * x j = H i j

/-- `Z` vanishes off the diagonal and the edges. -/
def Supported (H Z : Mat Rat n n) : Prop := ∀ i j, i ≠ j → H i j = 0 → Z i j = 0

/-- The pairing `⟨Z, I + H⟩ = Σ_ij Z_ij (I + H)_ij`. -/
def pairing (Z H : Mat Rat n n) : Rat := dsum fun i j => Z i j * ((1 : Mat Rat n n) i j + H i j)

/-- `1` if the ordered pair `(i, j)` is an edge frustrated by `x`, else `0`. -/
def frustAt (H : Mat Rat n n) (x : Vec Rat n) (i j : Fin n) : Rat :=
  if H i j ≠ 0 ∧ x i * x j ≠ H i j then 1 else 0

/-- The number of edges frustrated by `x`, each edge counted once. -/
def frust (H : Mat Rat n n) (x : Vec Rat n) : Rat :=
  sum fun i => sum fun j => if i < j then frustAt H x i j else 0

/-- `‖Z_off‖²`: the sum of the squares of the entries off the diagonal. -/
def offNormSq (Z : Mat Rat n n) : Rat := dsum fun i j => if i = j then 0 else Z i j * Z i j

/-- Every entry of `Z` off the diagonal lies in `[-M, M]`. -/
def OffBound (Z : Mat Rat n n) (M : Rat) : Prop := ∀ i j, i ≠ j → Z i j ≤ M ∧ -M ≤ Z i j

/-- `M` is the largest absolute value of an entry of `Z` off the diagonal. -/
def IsOffMax (Z : Mat Rat n n) (M : Rat) : Prop :=
  OffBound Z M ∧ ∃ i j, i ≠ j ∧ (Z i j = M ∨ Z i j = -M)

/-- `k` is the least number of frustrated edges over all assignments of signs. -/
structure IsMinFrust (H : Mat Rat n n) (k : Rat) : Prop where
  attained : ∃ x, Spin x ∧ frust H x = k
  least : ∀ x, Spin x → k ≤ frust H x

theorem IsMinFrust.unique {H : Mat Rat n n} {k l : Rat} (hk : IsMinFrust H k) (hl : IsMinFrust H l) :
    k = l := by
  obtain ⟨x, hx, ex⟩ := hk.attained
  obtain ⟨y, hy, ey⟩ := hl.attained
  have := hk.least y hy; have := hl.least x hx; grind

/-! ### Elementary facts -/

theorem spin_sq {x : Vec Rat n} (hx : Spin x) (i : Fin n) : x i * x i = 1 := by
  rcases hx i with h | h <;> rw [h] <;> decide +kernel

theorem spin_mul {x : Vec Rat n} (hx : Spin x) (i j : Fin n) : x i * x j = 1 ∨ x i * x j = -1 := by
  rcases hx i with h | h <;> rcases hx j with h' | h' <;> rw [h, h'] <;> decide +kernel

/-- On a frustrated edge the product of the two signs is the opposite of the edge sign. -/
theorem frustrated_mul {H : Mat Rat n n} (hH : Signed H) {x : Vec Rat n} (hx : Spin x) {i j : Fin n}
    (h0 : H i j ≠ 0) (h1 : x i * x j ≠ H i j) : x i * x j = -H i j := by
  rcases hH.sign i j with h | h | h <;> rcases spin_mul hx i j with h' | h' <;> grind

theorem frustAt_cases (H : Mat Rat n n) (x : Vec Rat n) (i j : Fin n) :
    frustAt H x i j = 0 ∨ frustAt H x i j = 1 := by
  unfold frustAt; split <;> simp

theorem frustAt_nonneg (H : Mat Rat n n) (x : Vec Rat n) (i j : Fin n) : 0 ≤ frustAt H x i j := by
  rcases frustAt_cases H x i j with h | h <;> rw [h] <;> decide +kernel

theorem frustAt_diag {H : Mat Rat n n} (hH : Signed H) (x : Vec Rat n) (i : Fin n) :
    frustAt H x i i = 0 := by
  simp [frustAt, hH.diag i]

theorem frustAt_symm {H : Mat Rat n n} (hH : Signed H) (x : Vec Rat n) (i j : Fin n) :
    frustAt H x i j = frustAt H x j i := by
  simp only [frustAt, hH.symm i j, Rat.mul_comm (x i)]

/-- Counting ordered pairs counts every frustrated edge twice. -/
theorem dsum_frustAt {H : Mat Rat n n} (hH : Signed H) (x : Vec Rat n) :
    dsum (frustAt H x) = 2 * frust H x :=
  sum_symm_split _ (frustAt_diag hH x) (frustAt_symm hH x)

theorem frust_nonneg {H : Mat Rat n n} (hH : Signed H) (x : Vec Rat n) : 0 ≤ frust H x := by
  have := dsum_nonneg (frustAt_nonneg H x); rw [dsum_frustAt hH] at this; grind

theorem frust_natCast (H : Mat Rat n n) (x : Vec Rat n) : ∃ m : Nat, frust H x = m :=
  sum_natCast fun i => sum_natCast fun j => by
    unfold frustAt
    by_cases h : i < j
    · by_cases h' : H i j ≠ 0 ∧ x i * x j ≠ H i j
      · exact ⟨1, by simp [h, h']⟩
      · exact ⟨0, by simp [h, h']⟩
    · exact ⟨0, by simp [h]⟩

/-- A positive number of frustrated edges is at least one. -/
theorem one_le_frust {H : Mat Rat n n} (x : Vec Rat n) (h : frust H x ≠ 0) : 1 ≤ frust H x := by
  obtain ⟨m, hm⟩ := frust_natCast H x
  rw [hm] at h ⊢
  have : m ≠ 0 := fun e => h (by rw [e]; rfl)
  have h1 : ((1 : Nat) : Rat) ≤ m := Rat.natCast_le_natCast.mpr (by omega)
  exact h1

/-- No edge is frustrated exactly when every constraint holds. -/
theorem satisfies_iff {H : Mat Rat n n} (hH : Signed H) (x : Vec Rat n) :
    Satisfies H x ↔ frust H x = 0 := by
  constructor
  · intro h
    have : dsum (frustAt H x) = 0 := by
      rw [dsum_congr (g := fun _ _ => (0 : Rat)) fun i j => by
        unfold frustAt; split
        · rename_i h'; exact absurd (h i j h'.1) h'.2
        · rfl]
      simp only [dsum]; rw [sum_eq_zero fun i => sum_zero]
    rw [dsum_frustAt hH] at this; grind
  · intro h i j hij
    have h2 : dsum (frustAt H x) = 0 := by rw [dsum_frustAt hH, h]; decide +kernel
    have := eq_zero_of_dsum_nonneg (frustAt_nonneg H x) h2 i j
    apply Classical.byContradiction; intro hn
    simp [frustAt, hij, hn] at this

/-! ### The 2-SAT form -/

/-- For literals `u = a x_i` and `v = c x_j` with values `±1`, this is `1` when the clause `u ∨ v`
is violated (both literals equal `-1`) and `0` otherwise. -/
def clauseViolated (a c xi xj : Rat) : Rat := ((a * xi + c * xj - 1) * (a * xi + c * xj - 1) - 1) / 8

/-- The edge `x i * x j = s` is the pair of clauses `(x_i ∨ -s x_j)` and `(-x_i ∨ s x_j)`. Exactly one
of them is violated when the edge is frustrated, and none otherwise. -/
theorem edge_clauses {xi xj s : Rat} (hi : xi = 1 ∨ xi = -1) (hj : xj = 1 ∨ xj = -1)
    (hs : s = 1 ∨ s = -1) :
    clauseViolated 1 (-s) xi xj + clauseViolated (-1) s xi xj = if xi * xj ≠ s then 1 else 0 := by
  rcases hi with h | h <;> rcases hj with h' | h' <;> rcases hs with h'' | h'' <;>
    (subst h h' h''; decide +kernel)

end ExactObstructions.Sos2Sat

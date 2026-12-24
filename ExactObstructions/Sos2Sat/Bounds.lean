import ExactObstructions.Sos2Sat.Basic

/-!
The certificate and its bounds, for any number of vertices.

Let `H` be a signed graph and `Z` a positive semidefinite matrix that vanishes off the diagonal and
the edges. For every assignment of signs `x`,

    ⟨Z, x xᵀ⟩ = ⟨Z, I + H⟩ + Σ_{ij} gap_ij Z_ij,

where `gap_ij = -2 H_ij` on frustrated edges and `0` elsewhere (`quad_eq_pairing_add`). The left side
is at least `0`. Everything below follows from this identity.
-/

namespace ExactObstructions.Sos2Sat

open ExactMatrix ExactMatrix.Mat SchurEig

variable {n : Nat} {H Z : Mat Rat n n} {x : Vec Rat n}

/-- The weight `-2 H_ij` of a frustrated ordered pair, `0` for the other pairs. -/
def gap (H : Mat Rat n n) (x : Vec Rat n) (i j : Fin n) : Rat := -2 * H i j * frustAt H x i j

theorem quad_eq_dsum (Z : Mat Rat n n) (x : Vec Rat n) :
    quad Z x = dsum fun i j => Z i j * (x i * x j) := by
  simp only [quad, dot, app, dsum]
  exact sum_congr fun i => by rw [← sum_mul_left]; exact sum_congr fun j => by grind

theorem term_eq (hH : Signed H) (hZ : Supported H Z) (hx : Spin x) (i j : Fin n) :
    Z i j * (x i * x j) = Z i j * ((1 : Mat Rat n n) i j + H i j) + gap H x i j * Z i j := by
  simp only [gap, frustAt, one_apply]
  by_cases hij : i = j
  · subst hij; simp only [hH.diag, ite_true, spin_sq hx]; grind
  · simp only [hij, ite_false]
    by_cases h0 : H i j = 0
    · rw [hZ i j hij h0]; grind
    · by_cases h1 : x i * x j = H i j
      · simp only [h1]; grind
      · have := frustrated_mul hH hx h0 h1
        simp only [h0, h1, ne_eq, not_false_eq_true, and_self, ite_true]; grind

/-- The basic identity `⟨Z, x xᵀ⟩ = ⟨Z, I + H⟩ + Σ gap_ij Z_ij`. -/
theorem quad_eq_pairing_add (hH : Signed H) (hZ : Supported H Z) (hx : Spin x) :
    quad Z x = pairing Z H + dsum fun i j => gap H x i j * Z i j := by
  rw [quad_eq_dsum, dsum_congr (term_eq hH hZ hx), dsum_add]; rfl

theorem neg_pairing_le (hH : Signed H) (hZ : Supported H Z) (hp : PSD Z) (hx : Spin x) :
    -pairing Z H ≤ dsum fun i j => gap H x i j * Z i j := by
  have := quad_eq_pairing_add hH hZ hx; have := hp x; grind

/-! ### Certificates of unsatisfiability -/

/-- If `⟨Z, I + H⟩ < 0`, no assignment satisfies every edge, and every assignment frustrates at
least one edge. -/
theorem unsat (hH : Signed H) (hZ : Supported H Z) (hp : PSD Z) (hneg : pairing Z H < 0)
    (hx : Spin x) : ¬ Satisfies H x ∧ 1 ≤ frust H x := by
  have key : frust H x ≠ 0 := by
    intro h0
    have h2 : dsum (frustAt H x) = 0 := by rw [dsum_frustAt hH, h0]; decide +kernel
    have hz := eq_zero_of_dsum_nonneg (frustAt_nonneg H x) h2
    have : (dsum fun i j => gap H x i j * Z i j) = 0 := by
      rw [dsum_congr (g := fun _ _ => (0 : Rat)) fun i j => by simp only [gap, hz i j]; grind]
      simp only [dsum]; rw [sum_eq_zero fun i => sum_zero]
    have := neg_pairing_le hH hZ hp hx; grind
  exact ⟨fun h => key ((satisfies_iff hH x).mp h), one_le_frust x key⟩

/-! ### The bound with the largest entry -/

theorem gap_mul_le (hH : Signed H) {M : Rat} (hM : OffBound Z M) (i j : Fin n) :
    gap H x i j * Z i j ≤ 2 * M * frustAt H x i j := by
  simp only [gap, frustAt]
  split
  · rename_i h
    have hij : i ≠ j := fun e => h.1 (by rw [e]; exact hH.diag j)
    have := hM i j hij
    rcases hH.sign i j with h' | h' | h'
    · exact absurd h' h.1
    · rw [h']; grind
    · rw [h']; grind
  · grind

/-- `-⟨Z, I + H⟩ ≤ 4 k M` for every assignment, where `k` is its number of frustrated edges and `M`
bounds the entries of `Z` off the diagonal. -/
theorem linf_bound (hH : Signed H) (hZ : Supported H Z) (hp : PSD Z) {M : Rat} (hM : OffBound Z M)
    (hx : Spin x) : -pairing Z H ≤ 4 * frust H x * M := by
  have h1 := neg_pairing_le hH hZ hp hx
  have h2 := dsum_le (gap_mul_le (x := x) hH hM)
  rw [dsum_mul_left, dsum_frustAt hH] at h2
  grind

/-! ### Cauchy-Schwarz over ordered pairs -/

theorem dsum_sq_expand (a b : Fin n → Fin n → Rat) (A C : Rat) :
    dsum (fun i j => (A * b i j - C * a i j) * (A * b i j - C * a i j)) =
      A * A * dsum (fun i j => b i j * b i j) - 2 * (A * C) * dsum (fun i j => a i j * b i j) +
        C * C * dsum (fun i j => a i j * a i j) := by
  rw [← dsum_mul_left, ← dsum_mul_left, ← dsum_mul_left, ← dsum_sub, ← dsum_add]
  exact dsum_congr fun i j => by grind

theorem cauchy_schwarz_dsum (a b : Fin n → Fin n → Rat) :
    dsum (fun i j => a i j * b i j) * dsum (fun i j => a i j * b i j) ≤
      dsum (fun i j => a i j * a i j) * dsum (fun i j => b i j * b i j) := by
  have hA := dsum_nonneg fun i j => sq_nonneg (a i j)
  have hB := dsum_nonneg fun i j => sq_nonneg (b i j)
  by_cases h0 : dsum (fun i j => a i j * a i j) = 0
  · have ha := eq_zero_of_dsum_nonneg (fun i j => sq_nonneg (a i j)) h0
    have : dsum (fun i j => a i j * b i j) = 0 := by
      rw [dsum_congr (g := fun _ _ => (0 : Rat)) fun i j => by rw [eq_zero_of_sq (ha i j)]; grind]
      simp only [dsum]; rw [sum_eq_zero fun i => sum_zero]
    rw [this, h0]; grind
  · have hpos : 0 < dsum (fun i j => a i j * a i j) := by grind
    have h1 := dsum_nonneg fun i j =>
      sq_nonneg (dsum (fun i j => a i j * a i j) * b i j - dsum (fun i j => a i j * b i j) * a i j)
    rw [dsum_sq_expand] at h1
    apply Classical.byContradiction; intro hn
    have := Rat.mul_pos hpos (show 0 < dsum (fun i j => a i j * b i j) * dsum (fun i j => a i j * b i j)
      - dsum (fun i j => a i j * a i j) * dsum (fun i j => b i j * b i j) by grind)
    grind

/-- In the case of equality, `b` is a multiple of `a`. -/
theorem cauchy_schwarz_eq (a b : Fin n → Fin n → Rat)
    (heq : dsum (fun i j => a i j * b i j) * dsum (fun i j => a i j * b i j) =
      dsum (fun i j => a i j * a i j) * dsum (fun i j => b i j * b i j)) :
    ∀ i j, dsum (fun i j => a i j * a i j) * b i j = dsum (fun i j => a i j * b i j) * a i j := by
  have h1 : dsum (fun i j =>
      (dsum (fun i j => a i j * a i j) * b i j - dsum (fun i j => a i j * b i j) * a i j) *
      (dsum (fun i j => a i j * a i j) * b i j - dsum (fun i j => a i j * b i j) * a i j)) = 0 := by
    rw [dsum_sq_expand]; grind
  intro i j
  have := eq_zero_of_sq (eq_zero_of_dsum_nonneg (fun i j => sq_nonneg _) h1 i j)
  grind

/-! ### The bound with the Frobenius norm -/

/-- `Z` with its diagonal set to zero. -/
def offPart (Z : Mat Rat n n) : Mat Rat n n := fun i j => if i = j then 0 else Z i j

theorem dsum_offPart_sq (Z : Mat Rat n n) :
    dsum (fun i j => offPart Z i j * offPart Z i j) = offNormSq Z :=
  dsum_congr fun i j => by simp only [offPart]; split <;> grind

theorem dsum_gap_offPart (hH : Signed H) :
    dsum (fun i j => gap H x i j * offPart Z i j) = dsum fun i j => gap H x i j * Z i j :=
  dsum_congr fun i j => by
    simp only [offPart]; split
    · rename_i h; subst h; simp only [gap, frustAt_diag hH]; grind
    · rfl

theorem dsum_gap_sq (hH : Signed H) :
    dsum (fun i j => gap H x i j * gap H x i j) = 8 * frust H x := by
  have : dsum (fun i j => gap H x i j * gap H x i j) = 4 * dsum (frustAt H x) := by
    rw [← dsum_mul_left]
    exact dsum_congr fun i j => by
      simp only [gap, frustAt]; split
      · rename_i h
        rcases hH.sign i j with h' | h' | h'
        · exact absurd h' h.1
        · rw [h']; decide +kernel
        · rw [h']; decide +kernel
      · grind
  rw [this, dsum_frustAt hH]; grind

theorem sq_le_sq_of {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hab ha
  have h2 := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_trans ha hab)
  grind

/-- `(-⟨Z, I + H⟩)² ≤ 8 k ‖Z_off‖²` for every assignment with `k` frustrated edges, when
`⟨Z, I + H⟩ ≤ 0`. -/
theorem frobenius_bound (hH : Signed H) (hZ : Supported H Z) (hp : PSD Z) (hneg : pairing Z H ≤ 0)
    (hx : Spin x) : (-pairing Z H) * (-pairing Z H) ≤ 8 * frust H x * offNormSq Z := by
  have h1 := neg_pairing_le hH hZ hp hx
  have h2 := cauchy_schwarz_dsum (gap H x) (offPart Z)
  rw [dsum_gap_offPart hH, dsum_gap_sq hH, dsum_offPart_sq] at h2
  have h3 := sq_le_sq_of (show 0 ≤ -pairing Z H by grind) h1
  grind

/-! ### The constant `8` is never attained -/

theorem psd_diag_nonneg (hp : PSD Z) (i : Fin n) : 0 ≤ Z i i := by
  have := hp fun l => if l = i then 1 else 0
  have e : quad Z (fun l => if l = i then 1 else 0) = Z i i := by
    simp only [quad, dot, app]
    rw [sum_congr (g := fun l => if l = i then Z i i else 0) fun l => by
      split
      · rename_i h; subst h
        rw [sum_congr (g := fun m => if m = l then Z l l else 0) fun m => by split <;> grind]
        rw [sum_pick]; grind
      · grind]
    rw [sum_pick]
  grind

/-- A vector on which a symmetric positive semidefinite form vanishes lies in the kernel. -/
theorem psd_kernel (hs : Zᵀ = Z) (hp : PSD Z) {v : Vec Rat n} (hq : quad Z v = 0) :
    ∀ i, Z.app v i = 0 := by
  have h := cauchy_schwarz hs hp (Z.app v) v
  rw [hq] at h
  have h0 : dot (Z.app v) (Z.app v) * dot (Z.app v) (Z.app v) ≤ 0 := by grind
  have := sq_nonneg (dot (Z.app v) (Z.app v))
  exact eq_zero_of_dot_self _ (eq_zero_of_sq (by grind))

/-- On every finite signed graph the Frobenius bound is strict: `(-⟨Z, I + H⟩)² < 8 k ‖Z_off‖²` for
every assignment, when `⟨Z, I + H⟩ < 0` and `Z` is symmetric. -/
theorem frobenius_strict (hH : Signed H) (hZ : Supported H Z) (hs : Zᵀ = Z) (hp : PSD Z)
    (hneg : pairing Z H < 0) (hx : Spin x) :
    (-pairing Z H) * (-pairing Z H) < 8 * frust H x * offNormSq Z := by
  have hle := frobenius_bound hH hZ hp (Rat.le_of_lt hneg) hx
  apply Rat.lt_of_le_of_ne hle
  intro heq
  -- the names of the three sums
  have h1 := neg_pairing_le hH hZ hp hx
  have hq := quad_eq_pairing_add hH hZ hx
  have hk := (unsat hH hZ hp hneg hx).2
  have hcs := cauchy_schwarz_dsum (gap H x) (offPart Z)
  rw [dsum_gap_offPart hH, dsum_gap_sq hH, dsum_offPart_sq] at hcs
  have hsq := sq_le_sq_of (show 0 ≤ -pairing Z H by grind) h1
  generalize hS : (dsum fun i j => gap H x i j * Z i j) = S at h1 hq hcs hsq
  -- equality forces `-⟨Z, I + H⟩ = S`, so `⟨Z, x xᵀ⟩ = 0`
  have hSS : S * S = -pairing Z H * -pairing Z H := by grind
  have hS_eq : S = -pairing Z H := by
    apply Classical.byContradiction; intro hne
    have hlt : -pairing Z H < S := Rat.lt_of_le_of_ne h1 (Ne.symm hne)
    have := Rat.mul_lt_mul_of_pos_left hlt (show 0 < -pairing Z H by grind)
    have := Rat.mul_lt_mul_of_pos_left hlt (show 0 < S by grind)
    grind
  have hq0 : quad Z x = 0 := by grind
  have hker := psd_kernel hs hp hq0
  -- equality in Cauchy-Schwarz: `8 k Z_ij = S gap_ij` off the diagonal
  have hcs_eq := cauchy_schwarz_eq (gap H x) (offPart Z) (by
    rw [dsum_gap_offPart hH, hS, dsum_gap_sq hH, dsum_offPart_sq]; grind)
  rw [dsum_gap_offPart hH, hS, dsum_gap_sq hH] at hcs_eq
  -- a frustrated edge `(i, j)`
  obtain ⟨i, j, hij⟩ : ∃ i j, frustAt H x i j ≠ 0 := by
    apply Classical.byContradiction; intro hn
    have hz : ∀ i j, frustAt H x i j = 0 := fun i j =>
      Classical.byContradiction fun h => hn ⟨i, j, h⟩
    have : dsum (frustAt H x) = 0 := by
      rw [dsum_congr (g := fun _ _ => (0 : Rat)) hz]; simp only [dsum]; rw [sum_eq_zero fun i => sum_zero]
    rw [dsum_frustAt hH] at this; grind
  -- row `i` of `Z x`, multiplied by `8 k x_i`, is a sum of terms that are all at least `0`
  have hrow : 0 = sum fun l => 8 * frust H x * (Z i l * (x i * x l)) := by
    rw [sum_mul_left]
    have : (sum fun l => Z i l * (x i * x l)) = x i * Z.app x i := by
      simp only [app]; rw [← sum_mul_left]; exact sum_congr fun l => by grind
    rw [this, hker i]; grind
  have hterm : ∀ l, 0 ≤ 8 * frust H x * (Z i l * (x i * x l)) ∧
      (l = j → 0 < 8 * frust H x * (Z i l * (x i * x l))) := by
    intro l
    by_cases hil : i = l
    · subst hil
      rw [spin_sq hx]
      have := psd_diag_nonneg hp i
      have hji : j ≠ i := fun e => hij (by rw [e]; exact frustAt_diag hH x i)
      refine ⟨?_, fun e => absurd e.symm hji⟩
      have := Rat.mul_nonneg (show 0 ≤ 8 * frust H x by grind) this; grind
    · have e := hcs_eq i l
      simp only [offPart, hil, ite_false] at e
      rw [show 8 * frust H x * (Z i l * (x i * x l)) = (8 * frust H x * Z i l) * (x i * x l) by grind, e]
      simp only [gap, frustAt]
      split
      · rename_i h
        have hm := frustrated_mul hH hx h.1 h.2
        have hHsq : H i l * H i l = 1 := by
          rcases hH.sign i l with h' | h' | h'
          · exact absurd h' h.1
          · rw [h']; decide +kernel
          · rw [h']; decide +kernel
        have : S * (-2 * H i l * 1) * (x i * x l) = 2 * S := by
          rw [hm]; grind
        rw [this]; exact ⟨by grind, fun _ => by grind⟩
      · rename_i h
        refine ⟨by grind, fun e' => ?_⟩
        subst e'
        exact absurd (by simp only [frustAt]; exact ite_eq_right_iff.mpr fun h' => absurd h' h) hij
  have h1 := (hterm j).2 rfl
  have h2 := single_le_sum (fun l => (hterm l).1) j
  grind

/-! ### The same statements for the least number of frustrated edges `k*` -/

section Least

variable {k : Rat}

theorem unsat_least (hH : Signed H) (hZ : Supported H Z) (hp : PSD Z) (hneg : pairing Z H < 0)
    (hk : IsMinFrust H k) : 1 ≤ k := by
  obtain ⟨x, hx, e⟩ := hk.attained; rw [← e]; exact (unsat hH hZ hp hneg hx).2

theorem linf_bound_least (hH : Signed H) (hZ : Supported H Z) (hp : PSD Z) {M : Rat}
    (hM : OffBound Z M) (hk : IsMinFrust H k) : -pairing Z H ≤ 4 * k * M := by
  obtain ⟨x, hx, e⟩ := hk.attained; rw [← e]; exact linf_bound hH hZ hp hM hx

theorem frobenius_bound_least (hH : Signed H) (hZ : Supported H Z) (hp : PSD Z)
    (hneg : pairing Z H ≤ 0) (hk : IsMinFrust H k) :
    (-pairing Z H) * (-pairing Z H) ≤ 8 * k * offNormSq Z := by
  obtain ⟨x, hx, e⟩ := hk.attained; rw [← e]; exact frobenius_bound hH hZ hp hneg hx

theorem frobenius_strict_least (hH : Signed H) (hZ : Supported H Z) (hs : Zᵀ = Z) (hp : PSD Z)
    (hneg : pairing Z H < 0) (hk : IsMinFrust H k) :
    (-pairing Z H) * (-pairing Z H) < 8 * k * offNormSq Z := by
  obtain ⟨x, hx, e⟩ := hk.attained; rw [← e]; exact frobenius_strict hH hZ hs hp hneg hx

/-- The ratio `(-⟨Z, I + H⟩)² / (k* ‖Z_off‖²)` is strictly below `8` on every finite signed graph. -/
theorem ratio_lt_eight (hH : Signed H) (hZ : Supported H Z) (hs : Zᵀ = Z) (hp : PSD Z)
    (hneg : pairing Z H < 0) (hk : IsMinFrust H k) :
    (-pairing Z H) * (-pairing Z H) / (k * offNormSq Z) < 8 := by
  have h := frobenius_strict_least hH hZ hs hp hneg hk
  have h0 : 0 < (-pairing Z H) * (-pairing Z H) := Rat.mul_pos (by grind) (by grind)
  have hpos : 0 < k * offNormSq Z := by grind
  rw [div_lt_iff hpos]; grind

/-- If the bound with the largest entry holds with equality for some assignment, that assignment
frustrates the least possible number of edges. -/
theorem least_of_linf_eq (hH : Signed H) (hZ : Supported H Z) (hp : PSD Z) {M : Rat}
    (hM : OffBound Z M) (hMpos : 0 < M) {x : Vec Rat n} (hx : Spin x)
    (heq : 4 * frust H x * M = -pairing Z H) : IsMinFrust H (frust H x) := by
  refine ⟨⟨x, hx, rfl⟩, fun y hy => ?_⟩
  have h := linf_bound hH hZ hp hM hy
  apply Classical.byContradiction; intro hn
  have := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp hn) hMpos
  grind

/-- If `⟨Z, I + H⟩ < 0` and some assignment frustrates a single edge, then `k* = 1`. -/
theorem least_one_of_unsat (hH : Signed H) (hZ : Supported H Z) (hp : PSD Z)
    (hneg : pairing Z H < 0) {x : Vec Rat n} (hx : Spin x) (h1 : frust H x = 1) :
    IsMinFrust H 1 :=
  ⟨⟨x, hx, h1⟩, fun _ hy => (unsat hH hZ hp hneg hy).2⟩

end Least

end ExactObstructions.Sos2Sat

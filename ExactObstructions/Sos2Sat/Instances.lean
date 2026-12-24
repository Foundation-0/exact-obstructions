import ExactObstructions.Sos2Sat.Book

/-!
Exact certificates on small signed graphs.

* The bound with the largest entry holds with equality on the complete graphs `K₆` and `K₈` with all
  edges negative (`k* = 6` and `k* = 12`) and on `K₃,₃` minus a perfect matching with two positive
  triangles added (`k* = 3`). In each case the certificate alone proves the value of `k*`.
* The certificates for the cycles `C₄`, `C₅` and for the same six vertex graph, which arose in
  correlation matrix completion, prove unsatisfiability unchanged (`k* = 1, 1, 3`).

Every number here is checked by evaluation in the kernel (`decide +kernel`).
-/

namespace ExactObstructions.Sos2Sat

open ExactMatrix ExactMatrix.Mat SchurEig

variable {n r : Nat}

/-! ### Weighted Gram matrices -/

/-- Row `k` of `B` multiplied by `w k`. -/
def rowScale (w : Vec Rat r) (B : Mat Rat r n) : Mat Rat r n := fun k i => w k * B k i

/-- `Σ_k w_k b_k b_kᵀ` for the rows `b_k` of `B`. -/
def wgram (w : Vec Rat r) (B : Mat Rat r n) : Mat Rat n n := Bᵀ * rowScale w B

theorem wgram_psd {w : Vec Rat r} (hw : ∀ k, 0 ≤ w k) (B : Mat Rat r n) : PSD (wgram w B) := by
  intro v
  have e : (rowScale w B).app v = fun k => w k * B.app v k := by
    funext k; simp only [app, rowScale]; rw [← sum_mul_left]; exact sum_congr fun _ => by grind
  rw [wgram, quad, app_mul, dot_app, tr_tr, e]
  exact sum_nonneg _ fun k => by
    have := Rat.mul_nonneg (hw k) (sq_nonneg (B.app v k)); grind

theorem wgram_symm (w : Vec Rat r) (B : Mat Rat r n) : (wgram w B)ᵀ = wgram w B := by
  apply Mat.ext; intro i j
  simp only [wgram, rowScale, tr_apply, mul_apply]
  exact sum_congr fun _ => by grind

/-! ### Data -/

/-- A matrix from a list of rows. -/
def ofRows (m n : Nat) (rows : List (List Rat)) : Mat Rat m n := fun i j =>
  (rows.getD i.val []).getD j.val 0

/-- The signed graph with the listed edges `(a, b, sign)`. -/
def ofEdges (n : Nat) (edges : List (Nat × Nat × Rat)) : Mat Rat n n := fun i j =>
  (edges.map fun e => if (e.1 = i.val ∧ e.2.1 = j.val) ∨ (e.1 = j.val ∧ e.2.1 = i.val) then e.2.2
    else 0).sum

/-- The complete graph with every edge negative. -/
def completeNeg (n : Nat) : Mat Rat n n := fun i j => if i = j then 0 else -1

/-- The all-ones matrix `J = 1 1ᵀ`. -/
def allOnes (n : Nat) : Mat Rat n n := wgram (fun _ : Fin 1 => 1) fun _ _ => 1

/-- Half of the vertices get `1`, the other half `-1`. -/
def halves (n : Nat) : Vec Rat n := fun i => if 2 * i.val < n then 1 else -1

/-! ### `K₆` and `K₈` with all edges negative -/

theorem k6_exact :
    Signed (completeNeg 6) ∧ Supported (completeNeg 6) (allOnes 6) ∧ PSD (allOnes 6) ∧
    pairing (allOnes 6) (completeNeg 6) = -24 ∧ IsOffMax (allOnes 6) 1 ∧
    IsMinFrust (completeNeg 6) 6 ∧ 4 * 6 * 1 = -pairing (allOnes 6) (completeNeg 6) := by
  have hH : Signed (completeNeg 6) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hZ : Supported (completeNeg 6) (allOnes 6) := by unfold Supported; decide +kernel
  have hM : OffBound (allOnes 6) 1 := by unfold OffBound; decide +kernel
  have hx : Spin (halves 6) := by unfold Spin; decide +kernel
  have hk : frust (completeNeg 6) (halves 6) = 6 := by decide +kernel
  have hp : pairing (allOnes 6) (completeNeg 6) = -24 := by decide +kernel
  have hpsd : PSD (allOnes 6) := wgram_psd (w := fun _ => 1) (fun _ => by decide +kernel) _
  have hmin := least_of_linf_eq hH hZ hpsd hM (by decide +kernel) hx (by rw [hk, hp]; decide +kernel)
  rw [hk] at hmin
  exact ⟨hH, hZ, hpsd, hp, ⟨hM, 0, 1, by decide, Or.inl (by decide +kernel)⟩, hmin,
    by rw [hp]; decide +kernel⟩

theorem k8_exact :
    Signed (completeNeg 8) ∧ Supported (completeNeg 8) (allOnes 8) ∧ PSD (allOnes 8) ∧
    pairing (allOnes 8) (completeNeg 8) = -48 ∧ IsOffMax (allOnes 8) 1 ∧
    IsMinFrust (completeNeg 8) 12 ∧ 4 * 12 * 1 = -pairing (allOnes 8) (completeNeg 8) := by
  have hH : Signed (completeNeg 8) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hZ : Supported (completeNeg 8) (allOnes 8) := by unfold Supported; decide +kernel
  have hM : OffBound (allOnes 8) 1 := by unfold OffBound; decide +kernel
  have hx : Spin (halves 8) := by unfold Spin; decide +kernel
  have hk : frust (completeNeg 8) (halves 8) = 12 := by decide +kernel
  have hp : pairing (allOnes 8) (completeNeg 8) = -48 := by decide +kernel
  have hpsd : PSD (allOnes 8) := wgram_psd (w := fun _ => 1) (fun _ => by decide +kernel) _
  have hmin := least_of_linf_eq hH hZ hpsd hM (by decide +kernel) hx (by rw [hk, hp]; decide +kernel)
  rw [hk] at hmin
  exact ⟨hH, hZ, hpsd, hp, ⟨hM, 0, 1, by decide, Or.inl (by decide +kernel)⟩, hmin,
    by rw [hp]; decide +kernel⟩

/-! ### `K₃,₃` minus a perfect matching, with two positive triangles -/

/-- Vertices `0, 1, 2` and `3, 4, 5`. The cross edges `i, 3 + j` with `i ≠ j` carry the signs of a
cyclic orientation, and both triangles are positive. -/
def k33mH : Mat Rat 6 6 := ofEdges 6
  [(0, 4, 1), (0, 5, -1), (1, 3, -1), (1, 5, 1), (2, 3, 1), (2, 4, -1),
   (0, 1, 1), (0, 2, 1), (1, 2, 1), (3, 4, 1), (3, 5, 1), (4, 5, 1)]

/-- The certificate with parameter `t = 3/5`: weights `1/(6t)`, `1/(2t)` on the vectors
`(3t, -3t, 0, -1, -1, 2)` and `(t, t, -2t, 1, -1, 0)`. -/
def k33mZ : Mat Rat 6 6 := wgram (fun k : Fin 2 => if k.val = 0 then 5/18 else 5/6)
  (ofRows 2 6 [[9/5, -9/5, 0, -1, -1, 2], [3/5, 3/5, -6/5, 1, -1, 0]])

/-- All ones. -/
def ones6 : Vec Rat 6 := fun _ => 1

theorem k33m_exact :
    Signed k33mH ∧ Supported k33mH k33mZ ∧ PSD k33mZ ∧ pairing k33mZ k33mH = -12 ∧
    IsOffMax k33mZ 1 ∧ IsMinFrust k33mH 3 ∧ 4 * 3 * 1 = -pairing k33mZ k33mH := by
  have hH : Signed k33mH := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hZ : Supported k33mH k33mZ := by unfold Supported; decide +kernel
  have hM : OffBound k33mZ 1 := by unfold OffBound; decide +kernel
  have hx : Spin ones6 := by unfold Spin; decide +kernel
  have hk : frust k33mH ones6 = 3 := by decide +kernel
  have hp : pairing k33mZ k33mH = -12 := by decide +kernel
  have hpsd : PSD k33mZ := wgram_psd (fun k => by revert k; decide +kernel) _
  have hmin := least_of_linf_eq hH hZ hpsd hM (by decide +kernel) hx (by rw [hk, hp]; decide +kernel)
  rw [hk] at hmin
  exact ⟨hH, hZ, hpsd, hp, ⟨hM, 0, 4, by decide, Or.inr (by decide +kernel)⟩, hmin,
    by rw [hp]; decide +kernel⟩

/-! ### Cycles -/

/-- The cycle `C₄` with one negative edge. -/
def c4H : Mat Rat 4 4 := ofEdges 4 [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, -1)]

/-- Squares of `(q, -1, q, 0)` and `(-q, 0, q, -1)` with `q = 3/4`. -/
def c4Z : Mat Rat 4 4 := wgram (fun _ : Fin 2 => 1) (ofRows 2 4 [[3/4, -1, 3/4, 0], [-3/4, 0, 3/4, -1]])

/-- The cycle `C₅` with one negative edge. -/
def c5H : Mat Rat 5 5 := ofEdges 5 [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (0, 4, -1)]

/-- With `r = 5/6`: weights `4r² - 1`, `1`, `2r` on `(1, -2r, 1, 0, 0)`, `(1, 0, -(4r² - 1), 2r, 0)`
and `(1, 0, 0, -1, 2r)`. -/
def c5Z : Mat Rat 5 5 := wgram (fun k : Fin 3 => if k.val = 0 then 16/9 else if k.val = 1 then 1 else 5/3)
  (ofRows 3 5 [[1, -5/3, 1, 0, 0], [1, 0, -16/9, 5/3, 0], [1, 0, 0, -1, 5/3]])

theorem c4_unsat :
    Signed c4H ∧ Supported c4H c4Z ∧ PSD c4Z ∧ pairing c4Z c4H = -7/4 ∧
    (∀ x, Spin x → ¬ Satisfies c4H x) ∧ IsMinFrust c4H 1 := by
  have hH : Signed c4H := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hZ : Supported c4H c4Z := by unfold Supported; decide +kernel
  have hp : pairing c4Z c4H = -7/4 := by decide +kernel
  have hpsd : PSD c4Z := wgram_psd (fun _ => by decide +kernel) _
  have hneg : pairing c4Z c4H < 0 := by rw [hp]; decide +kernel
  refine ⟨hH, hZ, hpsd, hp, fun x hx => (unsat hH hZ hpsd hneg hx).1, ?_⟩
  exact least_one_of_unsat hH hZ hpsd hneg (x := fun _ => 1) (fun _ => Or.inl rfl) (by decide +kernel)

theorem c5_unsat :
    Signed c5H ∧ Supported c5H c5Z ∧ PSD c5Z ∧ pairing c5Z c5H = -445/81 ∧
    (∀ x, Spin x → ¬ Satisfies c5H x) ∧ IsMinFrust c5H 1 := by
  have hH : Signed c5H := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hZ : Supported c5H c5Z := by unfold Supported; decide +kernel
  have hp : pairing c5Z c5H = -445/81 := by decide +kernel
  have hpsd : PSD c5Z := wgram_psd (fun k => by revert k; decide +kernel) _
  have hneg : pairing c5Z c5H < 0 := by rw [hp]; decide +kernel
  refine ⟨hH, hZ, hpsd, hp, fun x hx => (unsat hH hZ hpsd hneg hx).1, ?_⟩
  exact least_one_of_unsat hH hZ hpsd hneg (x := fun _ => 1) (fun _ => Or.inl rfl) (by decide +kernel)

theorem k33m_unsat : ∀ x, Spin x → ¬ Satisfies k33mH x := by
  obtain ⟨hH, hZ, hpsd, hp, -⟩ := k33m_exact
  exact fun x hx => (unsat hH hZ hpsd (by rw [hp]; decide +kernel) hx).1

/-! ### The Frobenius ratios on these graphs, all below `8` -/

theorem small_ratios :
    (-pairing (allOnes 6) (completeNeg 6)) * (-pairing (allOnes 6) (completeNeg 6)) /
        (6 * offNormSq (allOnes 6)) = 16/5 ∧
    (-pairing (allOnes 8) (completeNeg 8)) * (-pairing (allOnes 8) (completeNeg 8)) /
        (12 * offNormSq (allOnes 8)) = 24/7 ∧
    (-pairing k33mZ k33mH) * (-pairing k33mZ k33mH) / (3 * offNormSq k33mZ) = 4050/1351 ∧
    (-pairing c4Z c4H) * (-pairing c4Z c4H) / (1 * offNormSq c4Z) = 49/72 ∧
    (-pairing c5Z c5H) * (-pairing c5Z c5H) / (1 * offNormSq c5Z) = 7921/21924 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end ExactObstructions.Sos2Sat

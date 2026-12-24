import ExactObstructions.SchurEig.Witness

/-!
Vectors with two entries and two by two matrices.
-/

namespace ExactObstructions.SchurEig

open ExactMatrix ExactMatrix.Mat

/-- The vector `(x, y)`. -/
def vec2 (x y : Rat) : Vec Rat 2 := fun i => match i with
  | 0 => x
  | 1 => y

/-- The matrix with rows `(a, b)` and `(c, e)`. -/
def mat2 (a b c e : Rat) : Mat Rat 2 2 := fun i => match i with
  | 0 => vec2 a b
  | 1 => vec2 c e

theorem vec2_eta (a : Vec Rat 2) : a = vec2 (a 0) (a 1) := by
  funext i; match i with
  | 0 | 1 => rfl

theorem quad_mat2 (a b c e x y : Rat) :
    quad (mat2 a b c e) (vec2 x y) = a * (x * x) + (b + c) * (x * y) + e * (y * y) := by
  show x * (a * x + (b * y + 0)) + (y * (c * x + (e * y + 0)) + 0) = _
  grind

theorem dot_vec2 (x y u v : Rat) : dot (vec2 x y) (vec2 u v) = x * u + y * v := by
  show x * u + (y * v + 0) = _
  grind

theorem outer_vec2 (x y u v : Rat) : outer (vec2 x y) (vec2 u v) = mat2 (x * u) (x * v) (y * u) (y * v) := by
  funext i j; match i with
  | 0 | 1 => match j with
    | 0 | 1 => rfl

theorem app_mat2 (a b c e x y : Rat) :
    (mat2 a b c e).app (vec2 x y) = vec2 (a * x + b * y) (c * x + e * y) := by
  funext i; match i with
  | 0 => show a * x + (b * y + 0) = a * x + b * y; grind
  | 1 => show c * x + (e * y + 0) = c * x + e * y; grind

theorem mat2_symm (a b c : Rat) : (mat2 a b b c)ᵀ = mat2 a b b c := by
  funext i j; match i with
  | 0 | 1 => match j with
    | 0 | 1 => rfl

theorem score_mat2 (a b c e a' b' c' e' s x y : Rat) :
    score (mat2 a b c e) (mat2 a' b' c' e') s (vec2 x y) =
      (a * (x * x) + (b + c) * (x * y) + e * (y * y)) /
        (a' * (x * x) + (b' + c') * (x * y) + e' * (y * y) + s * (x * x + y * y)) := by
  rw [score, quad_mat2, quad_mat2, dot_vec2]

/-- A two by two symmetric matrix is positive semidefinite exactly when its diagonal and its
determinant are not negative. -/
theorem psd_mat2 {a b c : Rat} : PSD (mat2 a b b c) ↔ 0 ≤ a ∧ 0 ≤ c ∧ b * b ≤ a * c := by
  constructor
  · intro h
    have h1 := h (vec2 1 0); have h2 := h (vec2 0 1)
    rw [quad_mat2] at h1 h2
    have ha : 0 ≤ a := by grind
    have hc : 0 ≤ c := by grind
    refine ⟨ha, hc, ?_⟩
    have cs := cauchy_schwarz (mat2_symm a b c) h (vec2 1 0) (vec2 0 1)
    rw [app_mat2, dot_vec2, quad_mat2, quad_mat2] at cs; grind
  · rintro ⟨ha, hc, hb⟩ v
    rw [vec2_eta v, quad_mat2]
    generalize v 0 = x; generalize v 1 = y
    by_cases h0 : a = 0
    · have : b = 0 := eq_zero_of_sq (by have := sq_nonneg b; grind)
      have h1 := Rat.mul_nonneg hc (sq_nonneg y)
      rw [this, h0]; grind
    · have h1 := sq_nonneg (a * x + b * y)
      have h2 := Rat.mul_nonneg (show 0 ≤ a * c - b * b by grind) (sq_nonneg y)
      apply Classical.byContradiction; intro hn
      have := Rat.mul_pos (show 0 < a by grind)
        (show 0 < -(a * (x * x) + (b + b) * (x * y) + c * (y * y)) by grind)
      grind

end ExactObstructions.SchurEig

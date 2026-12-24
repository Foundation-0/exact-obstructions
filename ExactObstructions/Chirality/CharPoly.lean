import ExactObstructions.ExactMatrix

/-!
Power sums of traces for a four by four matrix, and the Cayley-Hamilton identity written with them.
-/

namespace ExactObstructions.Chirality

open Lean.Grind ExactMatrix ExactMatrix.Mat

variable {K : Type} [CommRing K]

theorem det_four (A : Mat K 4 4) : det A =
    A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
      A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
    A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
      A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
    A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
      A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
    A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
      A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  simp only [det, sum, minor, skip, alternate]
  simp
  grind

/-- Sum of the principal two by two minors. -/
def minorSum2 (A : Mat K 4 4) : K :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 0 0 * A 3 3 - A 0 3 * A 3 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
  (A 1 1 * A 3 3 - A 1 3 * A 3 1) +
  (A 2 2 * A 3 3 - A 2 3 * A 3 2)

/-- Sum of the principal three by three minors. -/
def minorSum3 (A : Mat K 4 4) : K :=
  (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
    A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) +
  (A 0 0 * (A 1 1 * A 3 3 - A 1 3 * A 3 1) - A 0 1 * (A 1 0 * A 3 3 - A 1 3 * A 3 0) +
    A 0 3 * (A 1 0 * A 3 1 - A 1 1 * A 3 0)) +
  (A 0 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 0 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
    A 0 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
  (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
    A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))

theorem minorSum2_eq (A : Mat K 4 4) : 2 * minorSum2 A = trace A * trace A - trace (A * A) := by
  simp only [minorSum2, trace, mul_apply, sum]; simp; grind

theorem minorSum3_eq (A : Mat K 4 4) :
    3 * minorSum3 A = minorSum2 A * trace A - trace A * trace (A * A) + trace (A * (A * A)) := by
  simp only [minorSum2, minorSum3, trace, mul_apply, sum]; simp; grind

/-- Cayley-Hamilton for four by four matrices, entry by entry. -/
theorem cayley_hamilton (A : Mat K 4 4) (i j : Fin 4) :
    (A * (A * (A * A))) i j - trace A * (A * (A * A)) i j + minorSum2 A * (A * A) i j -
      minorSum3 A * A i j + det A * (1 : Mat K 4 4) i j = 0 := by
  rw [det_four]
  simp only [minorSum2, minorSum3, trace, mul_apply, sum, one_apply]
  match i, j with
  | 0, 0 => simp; grind
  | 0, 1 => simp; grind
  | 0, 2 => simp; grind
  | 0, 3 => simp; grind
  | 1, 0 => simp; grind
  | 1, 1 => simp; grind
  | 1, 2 => simp; grind
  | 1, 3 => simp; grind
  | 2, 0 => simp; grind
  | 2, 1 => simp; grind
  | 2, 2 => simp; grind
  | 2, 3 => simp; grind
  | 3, 0 => simp; grind
  | 3, 1 => simp; grind
  | 3, 2 => simp; grind
  | 3, 3 => simp; grind

end ExactObstructions.Chirality

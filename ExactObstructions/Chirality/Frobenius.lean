import ExactObstructions.Chirality.CharPoly

/-!
The heart of the obstruction. If `C` has order five, `F⁴ = 1` and `F C = C² F` for four by four
matrices over a field where 2 and 5 are nonzero, then `det F = -1`. Only traces are used.
-/

namespace ExactObstructions.Chirality

open Lean.Grind ExactMatrix ExactMatrix.Mat

section Ring

variable {K : Type} [CommRing K] {n : Nat}

theorem trace_add (A B : Mat K n n) : trace (A + B) = trace A + trace B := sum_add _ _
theorem trace_sub (A B : Mat K n n) : trace (A - B) = trace A - trace B := sum_sub _ _
theorem trace_scale (c : K) (A : Mat K n n) : trace (scale c A) = c * trace A := sum_mul_left _ _
theorem trace_one_four : trace (1 : Mat K 4 4) = 4 := by simp [trace, sum, one_apply]; grind

/-- Conjugate matrices have equal trace. -/
theorem trace_conj {X Y G Z : Mat K n n} (hYX : Y * X = 1) (h : X * (G * Y) = Z) :
    trace Z = trace G := by
  rw [← h, trace_mul_comm, Mat.mul_assoc, hYX, Mat.mul_one]

/-- Cayley-Hamilton multiplied by any matrix on the right. -/
theorem cayley_hamilton_mul (A X : Mat K 4 4) :
    A * (A * (A * (A * X))) = scale (trace A) (A * (A * (A * X))) - scale (minorSum2 A) (A * (A * X)) +
      scale (minorSum3 A) (A * X) - scale (det A) X := by
  have h : A * (A * (A * A)) = scale (trace A) (A * (A * A)) - scale (minorSum2 A) (A * A) +
      scale (minorSum3 A) A - scale (det A) 1 := by
    apply Mat.ext; intro i j
    have := cayley_hamilton A i j
    simp only [sub_apply, add_apply, scale_apply]; grind
  have := congrArg (· * X) h
  simpa only [Mat.sub_mul, Mat.add_mul, scale_mul, Mat.mul_assoc, Mat.one_mul] using this

theorem cayley_hamilton_trace (A X : Mat K 4 4) :
    trace (A * (A * (A * (A * X)))) = trace A * trace (A * (A * (A * X))) -
      minorSum2 A * trace (A * (A * X)) + minorSum3 A * trace (A * X) - det A * trace X := by
  rw [cayley_hamilton_mul, trace_sub, trace_add, trace_sub]; simp only [trace_scale]

end Ring

variable {K : Type} [Field K] (two : (2 : K) ≠ 0) (five : (5 : K) ≠ 0)
include five

/-- A matrix of order five in dimension four with these traces is the identity. -/
theorem eq_one_of_trace_four {C : Mat K 4 4} (hC : C * (C * (C * (C * C))) = 1) (ht : trace C = 4)
    (h2 : minorSum2 C = 6) (h3 : minorSum3 C = 4) (hd : det C = 1) : C = 1 := by
  have e (X) := cayley_hamilton_mul C X
  simp only [ht, h2, h3, hd] at e
  have e0 := e 1; have e1 := e C; have e2 := e (C * C); have e3 := e (C * (C * C))
  simp only [hC, Mat.mul_one] at e0 e1 e2 e3
  apply Mat.ext; intro i j
  have e0 := congrFun (congrFun e0 i) j
  have e1 := congrFun (congrFun e1 i) j
  have e2 := congrFun (congrFun e2 i) j
  have e3 := congrFun (congrFun e3 i) j
  simp only [sub_apply, add_apply, scale_apply] at e0 e1 e2 e3
  grind

include two
/-- **Key lemma.** Four by four matrices with `C⁵ = 1`, `F⁴ = 1` and `F C = C² F`: either `C = 1`, or
`F` reverses orientation. -/
theorem frobenius_det {C F : Mat K 4 4} (hC : C * (C * (C * (C * C))) = 1)
    (hF : F * (F * (F * F)) = 1) (hFC : F * C = C * (C * F)) (hne : C ≠ 1) : det F = -1 := by
  have hCX (X : Mat K 4 4) : C * (C * (C * (C * (C * X)))) = X := by
    have := congrArg (· * X) hC; simpa only [Mat.mul_assoc, Mat.one_mul] using this
  have hFCX (X : Mat K 4 4) : F * (C * X) = C * (C * (F * X)) := by
    have := congrArg (· * X) hFC; simpa only [Mat.mul_assoc] using this
  have hF' : F * (F * F) * F = 1 := by simpa only [Mat.mul_assoc] using hF
  -- `C`, `C²`, `C³`, `C⁴` are conjugate
  have t2 : trace (C * C) = trace C :=
    trace_conj hF' (by simp only [hFCX, hF, Mat.mul_one])
  have t4 : trace (C * (C * (C * C))) = trace (C * C) :=
    trace_conj hF' (by simp only [Mat.mul_assoc, hFCX, hF, Mat.mul_one])
  have t3 : trace (C * (C * C)) = trace (C * (C * (C * C))) :=
    trace_conj hF' (by simp only [Mat.mul_assoc, hFCX, hF, Mat.mul_one, hC])
  -- determinants
  have dF := congrArg det hF
  have dC := congrArg det hC
  have dFC := congrArg det hFC
  simp only [det_mul, det_one] at dF dC dFC
  have hd : det C = 1 := by grind
  -- coefficients of the characteristic polynomial of `C`
  have n2 := minorSum2_eq C
  have n3 := minorSum3_eq C
  have c0 := cayley_hamilton_trace C 1
  have c4 := cayley_hamilton_trace C (C * (C * (C * C)))
  simp only [Mat.mul_one, hC, trace_one_four, t3, t4, t2, hd] at n2 n3 c0 c4
  have h3 : minorSum3 C = trace C := by grind
  have hcase : trace C = 4 ∨ trace C = -1 := by
    have : (trace C - 4) * (trace C + 1) = 0 := by grind
    grind
  rcases hcase with ht | ht
  · exact absurd (eq_one_of_trace_four five hC ht (by grind) (by grind) hd) hne
  -- otherwise `1 + C + C² + C³ + C⁴ = 0`, and the powers of `F` have trace zero
  have h2 : minorSum2 C = 1 := by grind
  have key (G : Mat K 4 4) (h1 : trace (C * G) = trace G) (h2' : trace (C * (C * G)) = trace G)
      (h3' : trace (C * (C * (C * G))) = trace G) (h4' : trace (C * (C * (C * (C * G)))) = trace G) :
      trace G = 0 := by
    have := cayley_hamilton_trace C G
    rw [h1, h2', h3', h4', ht, h2, h3, ht, hd] at this; grind
  have i1 : C * (C * (C * C)) * C = 1 := by simpa only [Mat.mul_assoc] using hC
  have i2 : C * (C * C) * (C * C) = 1 := by simpa only [Mat.mul_assoc] using hC
  have i3 : C * C * (C * (C * C)) = 1 := by simpa only [Mat.mul_assoc] using hC
  have f1 : trace F = 0 := by
    apply key
    · exact trace_conj hC (by simp only [Mat.mul_assoc, hFC, hCX])
    · exact trace_conj i3 (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
    · exact trace_conj i2 (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
    · exact trace_conj i1 (by simp only [hFCX, hFC, hCX])
  have f2 : trace (F * F) = 0 := by
    apply key
    · exact trace_conj i3 (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
    · exact trace_conj i1 (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
    · exact trace_conj hC (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
    · exact trace_conj i2 (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
  have f3 : trace (F * (F * F)) = 0 := by
    apply key
    · exact trace_conj i2 (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
    · exact trace_conj hC (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
    · exact trace_conj i1 (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
    · exact trace_conj i3 (by simp only [Mat.mul_assoc, hFCX, hFC, hCX])
  have := cayley_hamilton_trace F 1
  simp only [Mat.mul_one, hF, f1, f2, f3, trace_one_four] at this
  grind

end ExactObstructions.Chirality

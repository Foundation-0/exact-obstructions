import ExactObstructions.SchurEig.Nuisance

/-!
Changes of description that leave every score unchanged, for any number of sensors and targets.
-/

namespace ExactObstructions.SchurEig

open ExactMatrix ExactMatrix.Mat

variable {d d' k m : Nat}

/-- The same model with the target `Y` replaced by `T Y`. -/
def Joint.retarget (J : Joint d k) (T : Mat Rat k k) : Joint d k :=
  ⟨J.XX, J.XY * Tᵀ, T * (J.YY * Tᵀ)⟩

/-- The same model with the sensors `X` replaced by `Q X`. -/
def Joint.rotate (J : Joint d k) (Q : Mat Rat d' d) : Joint d' k :=
  ⟨Q * (J.XX * Qᵀ), Q * J.XY, J.YY⟩

theorem retarget_isInv {J : Joint d k} {W T T' : Mat Rat k k} (hW : IsInv J.YY W) (hT : IsInv T T') :
    IsInv (J.retarget T).YY (T'ᵀ * (W * T')) := by
  have h1 := hT.mul (hW.mul hT.tr)
  rwa [Mat.mul_assoc] at h1

/-- **Target coordinates do not matter.** An invertible change of the target variables leaves the
signal, the conditional covariance and every score unchanged. -/
theorem target_invariance {J : Joint d k} {W T T' W' : Mat Rat k k} (hW : IsInv J.YY W)
    (hT : IsInv T T') (hW' : IsInv (J.retarget T).YY W') :
    (J.retarget T).signal W' = J.signal W ∧ (J.retarget T).cond W' = J.cond W ∧
    ∀ s a, score ((J.retarget T).signal W') ((J.retarget T).cond W') s a =
      score (J.signal W) (J.cond W) s a := by
  have h : (J.retarget T).signal W' = J.signal W := by
    rw [hW'.unique (retarget_isInv hW hT)]
    simp only [Joint.signal, Joint.retarget]
    rw [tr_mul, tr_tr, Mat.mul_assoc J.XY, Mat.mul_assoc T'ᵀ, ← Mat.mul_assoc Tᵀ, hT.tr.right,
      Mat.one_mul, Mat.mul_assoc W, ← Mat.mul_assoc T', hT.left, Mat.one_mul]
  have h2 : (J.retarget T).cond W' = J.cond W := by
    simp only [Joint.cond]; rw [h]; rfl
  exact ⟨h, h2, fun s a => by rw [h, h2]⟩

theorem rotate_back (Q : Mat Rat d' d) (hQ : Qᵀ * Q = 1) (a : Vec Rat d) : Qᵀ.app (Q.app a) = a := by
  rw [← app_mul, hQ]; funext i
  exact congrFun (congrFun (Mat.one_mul fun i (_ : Fin 1) => a i) i) 0

theorem quad_conj (Q : Mat Rat d' d) (hQ : Qᵀ * Q = 1) (A : Mat Rat d d) (a : Vec Rat d) :
    quad (Q * (A * Qᵀ)) (Q.app a) = quad A a := by
  have h := rotate_back Q hQ a
  rw [quad, app_mul, app_mul, h, dot_app, h]; rfl

/-- **Orthogonal changes of the sensors do not matter.** If `Qᵀ Q = I`, the probe `Q a` on the sensors `Q X` scores the
same as `a` on `X`. -/
theorem sensor_invariance (J : Joint d k) (W : Mat Rat k k) (Q : Mat Rat d' d) (hQ : Qᵀ * Q = 1)
    (s : Rat) (a : Vec Rat d) :
    score ((J.rotate Q).signal W) ((J.rotate Q).cond W) s (Q.app a) =
      score (J.signal W) (J.cond W) s a := by
  have h1 : (J.rotate Q).signal W = Q * (J.signal W * Qᵀ) := by
    simp only [Joint.signal, Joint.rotate]; rw [tr_mul]; simp only [Mat.mul_assoc]
  have h2 : (J.rotate Q).cond W = Q * (J.cond W * Qᵀ) := by
    simp only [Joint.cond]; rw [h1, Mat.sub_mul, Mat.mul_sub]; rfl
  have h3 : dot (Q.app a) (Q.app a) = dot a a := by rw [dot_app, rotate_back Q hQ]
  unfold score; rw [h1, h2, quad_conj Q hQ, quad_conj Q hQ, h3]

/-- **Disturbance coordinates do not matter.** If `X = A Y + C N` and `N` is replaced by `T N`, the
covariance `C cov(N) Cᵀ` of the sensors given `Y` is unchanged. -/
theorem nuisance_invariance (C : Mat Rat d m) (N T T' : Mat Rat m m) (hT : IsInv T T') :
    (C * T') * ((T * (N * Tᵀ)) * (C * T')ᵀ) = C * (N * Cᵀ) := by
  rw [tr_mul]; simp only [Mat.mul_assoc]
  rw [← Mat.mul_assoc Tᵀ, hT.tr.right, Mat.one_mul, ← Mat.mul_assoc T', hT.left, Mat.one_mul]

/-- The condition `Qᵀ Q = I` cannot be dropped: stretching one sensor by two changes a score. -/
theorem stretch_changes_score :
    let J := Joint.ofFactors (Nuisance.sensors 1 10) Nuisance.targetY
    let Q := mat2 1 0 0 2
    score ((J.rotate Q).signal 1) ((J.rotate Q).cond 1) (1/10) (Q.app (Nuisance.best 1 10 (1/10))) ≠
      score (J.signal 1) (J.cond 1) (1/10) (Nuisance.best 1 10 (1/10)) := by decide +kernel

end ExactObstructions.SchurEig

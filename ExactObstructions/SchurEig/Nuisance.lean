import ExactObstructions.SchurEig.Two

/-!
Two sensors share a strong disturbance: `X₁ = Y + ρ M U` and `X₂ = M U`, with independent `Y`, `U` of
unit variance and sensor noise `s`. Probes that follow the largest variance, or the sensor that carries
the target, lose their signal as `M` grows. The whitened probe does not.
-/

namespace ExactObstructions.SchurEig.Nuisance

open ExactMatrix ExactMatrix.Mat

variable (ρ M s : Rat)

/-- `(X₁, X₂)` in terms of `(Y, U)`. -/
def sensors : Mat Rat 2 2 := mat2 1 (ρ * M) 0 M
/-- The target `Y`. -/
def targetY : Mat Rat 1 2 := fun _ => vec2 1 0
/-- The disturbance `U` as a target. -/
def targetU : Mat Rat 1 2 := fun _ => vec2 0 1

/-- Covariance of the two sensors. -/
def total : Mat Rat 2 2 := mat2 (1 + ρ * ρ * (M * M)) (ρ * (M * M)) (ρ * (M * M)) (M * M)
def signalY : Mat Rat 2 2 := mat2 1 0 0 0
def condY : Mat Rat 2 2 := mat2 (ρ * ρ * (M * M)) (ρ * (M * M)) (ρ * (M * M)) (M * M)
def signalU : Mat Rat 2 2 := mat2 (ρ * ρ * (M * M)) (ρ * (M * M)) (ρ * (M * M)) (M * M)
def condU : Mat Rat 2 2 := mat2 1 0 0 0

/-- The four matrices are the ones computed from the model. -/
theorem model_blocks :
    (Joint.ofFactors (sensors ρ M) targetY).XX = total ρ M ∧
    (Joint.ofFactors (sensors ρ M) targetU).XX = total ρ M ∧
    IsInv (Joint.ofFactors (sensors ρ M) targetY).YY 1 ∧
    IsInv (Joint.ofFactors (sensors ρ M) targetU).YY 1 ∧
    (Joint.ofFactors (sensors ρ M) targetY).signal 1 = signalY ∧
    (Joint.ofFactors (sensors ρ M) targetY).cond 1 = condY ρ M ∧
    (Joint.ofFactors (sensors ρ M) targetU).signal 1 = signalU ρ M ∧
    (Joint.ofFactors (sensors ρ M) targetU).cond 1 = condU := by
  have one1 : ∀ i j : Fin 1, i = 0 ∧ j = 0 := by decide
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    funext i j
    first
    | (obtain ⟨rfl, rfl⟩ := one1 i j
       simp [Joint.ofFactors, targetY, targetU, Mat.mul_apply, sum, vec2, Mat.one_apply, tr_apply] <;> grind)
    | (match i with
       | 0 | 1 => match j with
         | 0 | 1 =>
           simp [Joint.cond, Joint.signal, Joint.ofFactors, sensors, targetY, targetU, total, signalY,
             condY, signalU, condU, Mat.mul_apply, sum, mat2, vec2, tr_apply] <;> grind)

/-- The whitened probe `(s + M², -ρ M²)`. -/
def best : Vec Rat 2 := vec2 (s + M * M) (-(ρ * (M * M)))
/-- The direction in which the disturbance enters. -/
def loading : Vec Rat 2 := vec2 ρ 1
/-- The sensor that carries the target. -/
def naive : Vec Rat 2 := vec2 1 0

variable {ρ M s}

theorem condY_psd : PSD (condY ρ M) := by
  have h1 := sq_nonneg M
  have h2 := Rat.mul_nonneg (sq_nonneg ρ) h1
  exact psd_mat2.mpr ⟨h2, h1, by grind⟩

theorem condU_psd : PSD condU := psd_mat2.mpr (by decide +kernel)

/-- `s + M² (1 + ρ²)` is positive. -/
theorem den_pos (hs : 0 < s) : 0 < s + M * M * (1 + ρ * ρ) := by
  have h1 := Rat.mul_nonneg (sq_nonneg M) (sq_nonneg ρ)
  have h2 := sq_nonneg M
  grind

/-- **Best score.** The whitened probe reaches `(s + M²) / (s (s + M² (1 + ρ²)))`. -/
theorem best_score (hs : 0 < s) :
    score signalY (condY ρ M) s (best ρ M s) =
      (s + M * M) / (s * (s + M * M * (1 + ρ * ρ))) := by
  have h1 := den_pos (ρ := ρ) (M := M) hs
  have h2 := sq_nonneg M
  have h3 : 0 < s + M * M := by grind
  have h4 := Rat.mul_pos hs h1
  have h5 := Rat.mul_pos h4 h3
  simp only [signalY, condY, best]; rw [score_mat2]
  have e : ρ * ρ * (M * M) * ((s + M * M) * (s + M * M)) +
      (ρ * (M * M) + ρ * (M * M)) * ((s + M * M) * -(ρ * (M * M))) +
      M * M * (-(ρ * (M * M)) * -(ρ * (M * M))) +
      s * ((s + M * M) * (s + M * M) + -(ρ * (M * M)) * -(ρ * (M * M))) =
      s * (s + M * M * (1 + ρ * ρ)) * (s + M * M) := by grind
  rw [e]; grind

/-- No probe does better, for any `ρ`, `M` and `s > 0`. -/
theorem best_is_max (hs : 0 < s) (a : Vec Rat 2) :
    score signalY (condY ρ M) s a ≤ score signalY (condY ρ M) s (best ρ M s) := by
  have h1 := den_pos (ρ := ρ) (M := M) hs
  have h4 := Rat.mul_pos hs h1
  rw [best_score hs]
  have hr : signalY = outer (vec2 1 0) (vec2 1 0) := by
    rw [outer_vec2]; simp only [signalY]; congr 1 <;> decide +kernel
  let t := (s * (s + M * M * (1 + ρ * ρ)))⁻¹
  have ht : t * (s * (s + M * M * (1 + ρ * ρ))) = 1 := Rat.inv_mul_cancel _ (by grind)
  have := rankOne_le (C := condY ρ M) (r := vec2 1 0) (p := vec2 (t * (s + M * M)) (t * -(ρ * (M * M))))
    (mat2_symm _ _ _) (condY_psd (ρ := ρ) (M := M)) hs (fun i => by
      simp only [condY]; rw [app_mat2]
      match i with
      | 0 | 1 => simp only [vec2]; grind) a
  rw [dot_vec2] at this
  rw [hr, Rat.div_def]; grind

theorem naive_score : score signalY (condY ρ M) s naive = 1 / (ρ * ρ * (M * M) + s) := by
  simp only [signalY, condY, naive]; rw [score_mat2]; congr 1 <;> grind

theorem loading_score : score signalY (condY ρ M) s (loading ρ) =
    ρ * ρ / (M * M * ((1 + ρ * ρ) * (1 + ρ * ρ)) + s * (1 + ρ * ρ)) := by
  simp only [signalY, condY, loading]; rw [score_mat2]; congr 1 <;> grind

/-- The second sensor alone carries no information about `Y`: its score is zero, not merely small. -/
theorem second_sensor_score : score signalY (condY ρ M) s (vec2 0 1) = 0 := by
  simp only [signalY, condY]; rw [score_mat2, Rat.div_def]; grind

/-- Gain over the naive probe. -/
theorem best_over_naive (hs : 0 < s) (hρ : ρ ≠ 0) (hM : M ≠ 0) :
    score signalY (condY ρ M) s (best ρ M s) / score signalY (condY ρ M) s naive =
      1 + ρ * ρ * ((M * M) * (M * M)) / (s * (s + M * M * (1 + ρ * ρ))) := by
  have h1 := Rat.mul_pos (sq_pos hρ) (sq_pos hM)
  have h2 := Rat.mul_pos hs (den_pos (ρ := ρ) (M := M) hs)
  rw [best_score hs, naive_score]
  have h3 : ρ * ρ * (M * M) + s ≠ 0 := by grind
  have h4 : s * (s + M * M * (1 + ρ * ρ)) ≠ 0 := by grind
  grind

/-- The best score stays above a bound that does not contain `M`. -/
theorem best_floor (hs : 0 < s) :
    1 / ((1 + ρ * ρ) * s) ≤ score signalY (condY ρ M) s (best ρ M s) := by
  have h0 := sq_nonneg ρ
  have h1 := den_pos (ρ := ρ) (M := M) hs
  have h2 := Rat.mul_pos hs h1
  have h3 := Rat.mul_pos (show 0 < 1 + ρ * ρ by grind) hs
  rw [best_score hs, le_div_iff h2]
  have e : 1 / ((1 + ρ * ρ) * s) * (s * (s + M * M * (1 + ρ * ρ))) = s / (1 + ρ * ρ) + M * M := by
    have : 1 + ρ * ρ ≠ 0 := by grind
    have : s ≠ 0 := by grind
    grind
  have h4 : s / (1 + ρ * ρ) ≤ s := by
    rw [div_le_iff (by grind)]
    have := Rat.mul_nonneg (Rat.le_of_lt hs) h0; grind
  rw [e]; grind

theorem naive_collapse (hs : 0 < s) (hρ : ρ ≠ 0) (hM : M ≠ 0) :
    score signalY (condY ρ M) s naive < 1 / (ρ * ρ * (M * M)) := by
  have h1 := Rat.mul_pos (sq_pos hρ) (sq_pos hM)
  rw [naive_score, div_lt_iff (by grind)]
  have : 1 / (ρ * ρ * (M * M)) * (ρ * ρ * (M * M) + s) = 1 + s * (ρ * ρ * (M * M))⁻¹ := by grind
  have h2 := Rat.mul_pos hs (Rat.inv_pos.mpr h1)
  rw [this]; grind

theorem loading_collapse (hs : 0 < s) (hM : M ≠ 0) :
    score signalY (condY ρ M) s (loading ρ) < 1 / (M * M) := by
  have h0 := sq_nonneg ρ
  have h1 := sq_pos hM
  have h3 := Rat.mul_pos hs (show 0 < 1 + ρ * ρ by grind)
  have h4 := Rat.mul_pos h1 (Rat.mul_pos (show 0 < 1 + ρ * ρ by grind) (show 0 < 1 + ρ * ρ by grind))
  rw [loading_score, div_lt_iff (by grind)]
  have e : 1 / (M * M) * (M * M * ((1 + ρ * ρ) * (1 + ρ * ρ)) + s * (1 + ρ * ρ)) =
      (1 + ρ * ρ) * (1 + ρ * ρ) + s * (1 + ρ * ρ) * (M * M)⁻¹ := by grind
  have h5 := Rat.mul_pos h3 (Rat.inv_pos.mpr h1)
  have h6 := Rat.mul_nonneg h0 h0
  rw [e]; grind

/-- **Following the largest variance fails.** Whatever probe has the largest variance per unit length,
its score is at most `1 / (M² (1 + ρ²) - 1 + s)`. The exact top direction may be irrational, so the
hypothesis compares `a` with all rational probes. -/
theorem max_variance_collapse (hs : 0 < s) (hM : 1 ≤ M * M) {a : Vec Rat 2} (ha : ∃ i, a i ≠ 0)
    (hmax : ∀ b, quad (total ρ M) b * dot a a ≤ quad (total ρ M) a * dot b b) :
    score signalY (condY ρ M) s a ≤ 1 / (M * M * (1 + ρ * ρ) - 1 + s) := by
  have h0 := sq_nonneg ρ
  have hv : 0 ≤ M * M * (ρ * ρ) := Rat.mul_nonneg (by grind) h0
  have hd := score_den_pos (condY_psd (ρ := ρ) (M := M)) hs ha
  have hl := hmax (loading ρ)
  have hpos := dot_self_pos ha
  rw [vec2_eta a] at hl hd hpos ⊢
  generalize a 0 = x at hl hd hpos ⊢; generalize a 1 = y at hl hd hpos ⊢
  simp only [total, loading, condY] at hl hd
  rw [quad_mat2, quad_mat2, dot_vec2, dot_vec2] at hl
  rw [quad_mat2, dot_vec2] at hd
  rw [dot_vec2] at hpos
  have hy := sq_nonneg y
  -- variance of `a` is at least `M² (1 + ρ²)` per unit length
  have h1 : M * M * (1 + ρ * ρ) * (x * x + y * y) ≤
      (1 + ρ * ρ * (M * M)) * (x * x) + (ρ * (M * M) + ρ * (M * M)) * (x * y) + M * M * (y * y) := by
    have h2 := Rat.mul_nonneg h0 (Rat.le_of_lt hpos)
    apply Classical.byContradiction; intro hn
    have := Rat.mul_pos (show 0 < 1 + ρ * ρ by grind) (show 0 < M * M * (1 + ρ * ρ) * (x * x + y * y) -
      ((1 + ρ * ρ * (M * M)) * (x * x) + (ρ * (M * M) + ρ * (M * M)) * (x * y) + M * M * (y * y)) by grind)
    grind
  simp only [signalY, condY]
  have hV : 0 < M * M * (1 + ρ * ρ) - 1 + s := by grind
  rw [score_mat2, div_le_iff hd]
  have h3 := Rat.mul_nonneg (show 0 ≤ M * M * (1 + ρ * ρ) - 1 + s by grind) hy
  have h4 (z : Rat) : 1 / (M * M * (1 + ρ * ρ) - 1 + s) * z = z / (M * M * (1 + ρ * ρ) - 1 + s) := by
    grind
  rw [h4, le_div_iff hV]; grind

/-- Exact gains at three settings. The first two ratios compare with the naive probe and with the
loading direction, for `ρ = 1`, `M = 10`, `s = 1/10`. -/
theorem gains_exact :
    score signalY (condY 1 10) (1/10) (best 1 10 (1/10)) = 10010 / 2001 ∧
    score signalY (condY 1 10) (1/10) (best 1 10 (1/10)) /
      score signalY (condY 1 10) (1/10) naive = 1002001 / 2001 ∧
    score signalY (condY 1 10) (1/10) (best 1 10 (1/10)) /
      score signalY (condY 1 10) (1/10) (loading 1) = 2002 ∧
    score signalY (condY 2 50) (1/4) (best 2 50 (1/4)) /
      score signalY (condY 2 50) (1/4) naive = 400050001 / 50001 := by decide +kernel

/-! ### Exchanging the target and the disturbance -/

/-- **Reversal.** For every `ρ`, every `M ≠ 0` and every `s > 0` the two probes `(1, -ρ)` and `(0, 1)`
change places when the question changes from `Y` to `U`. The sensors are the same. -/
theorem reversal (hs : 0 < s) (hM : M ≠ 0) :
    score signalY (condY ρ M) s (vec2 0 1) = 0 ∧ 0 < score signalY (condY ρ M) s (vec2 1 (-ρ)) ∧
    score (signalU ρ M) condU s (vec2 1 (-ρ)) = 0 ∧ 0 < score (signalU ρ M) condU s (vec2 0 1) := by
  have h0 := sq_nonneg ρ
  have h1 := Rat.mul_pos hs (show 0 < 1 + ρ * ρ by grind)
  refine ⟨second_sensor_score, ?_, ?_, ?_⟩
  · simp only [signalY, condY]; rw [score_mat2, lt_div_iff (by grind)]; grind
  · simp only [signalU, condU]; rw [score_mat2, Rat.div_def]; grind
  · have := sq_pos hM
    simp only [signalU, condU]; rw [score_mat2, lt_div_iff (by grind)]; grind

/-- The best probe for `U` is `(ρ s, 1 + s)`. -/
theorem best_for_U (hs : 0 < s) (hM : M ≠ 0) (a : Vec Rat 2) :
    score (signalU ρ M) condU s a ≤ score (signalU ρ M) condU s (vec2 (ρ * s) (1 + s)) ∧
    score (signalU ρ M) condU s (vec2 (ρ * s) (1 + s)) =
      ρ * ρ * (M * M) / (1 + s) + M * M / s := by
  have hr : signalU ρ M = outer (vec2 (ρ * M) M) (vec2 (ρ * M) M) := by
    rw [outer_vec2]; simp only [signalU]; congr 1 <;> grind
  have h1 : 1 + s ≠ 0 := by grind
  have h2 : s ≠ 0 := by grind
  have hp : ∀ i, condU.app (vec2 (ρ * M / (1 + s)) (M / s)) i + s * vec2 (ρ * M / (1 + s)) (M / s) i =
      vec2 (ρ * M) M i := by
    intro i; simp only [condU]; rw [app_mat2]
    match i with
    | 0 | 1 => simp only [vec2]; grind
  have hle := rankOne_le (mat2_symm _ _ _) condU_psd hs hp a
  have heq := rankOne_eq condU_psd hs hp ⟨1, by
    show M / s ≠ 0
    intro e; apply hM
    have : M / s * s = M := by grind
    rw [← this, e]; grind⟩
  have hsm : (fun i => (M / (s * (1 + s))) * vec2 (ρ * s) (1 + s) i) =
      vec2 (ρ * M / (1 + s)) (M / s) := by
    funext i; match i with
    | 0 | 1 => simp only [vec2]; grind
  have hc : M / (s * (1 + s)) ≠ 0 := by
    intro e; apply hM
    have h3 : s * (1 + s) ≠ 0 := by have := Rat.mul_pos hs (show 0 < 1 + s by grind); grind
    have : M / (s * (1 + s)) * (s * (1 + s)) = M := by grind
    rw [← this, e]; grind
  have hv := score_smul (signalU ρ M) condU s _ hc (vec2 (ρ * s) (1 + s))
  rw [hsm] at hv
  rw [← hv, hr, heq, dot_vec2]
  exact ⟨by rw [dot_vec2] at hle; exact hle, by grind⟩

theorem reversal_exact :
    score signalY (condY 1 10) (1/10) (vec2 1 (-1)) = 5 ∧
    score signalY (condY 1 10) (1/10) (vec2 0 1) = 0 ∧
    score (signalU 1 10) condU (1/10) (vec2 1 (-1)) = 0 ∧
    score (signalU 1 10) condU (1/10) (vec2 0 1) = 1000 ∧
    score (signalU 1 10) condU (1/10) (vec2 (1/10) (11/10)) = 12000 / 11 := by decide +kernel

end ExactObstructions.SchurEig.Nuisance

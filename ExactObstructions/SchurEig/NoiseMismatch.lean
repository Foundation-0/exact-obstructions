import ExactObstructions.SchurEig.Nuisance

/-!
The whitened probe computed with a wrong noise level `h` in place of `s`. Too small a value is harmless,
too large a value is not.
-/

namespace ExactObstructions.SchurEig.Nuisance

open ExactMatrix ExactMatrix.Mat

variable {ρ M s h : Rat}

/-- Fraction of the best score that is lost when the probe is built with noise level `h`. -/
def loss (ρ M s h : Rat) : Rat :=
  1 - score signalY (condY ρ M) s (best ρ M h) / score signalY (condY ρ M) s (best ρ M s)

/-- `ρ² M² h² + s ((h + M²)² + ρ² M⁴)`. -/
def lossDen (ρ M s h : Rat) : Rat :=
  ρ * ρ * (M * M) * (h * h) + s * ((h + M * M) * (h + M * M) + ρ * ρ * ((M * M) * (M * M)))

theorem lossDen_pos (hs : 0 < s) (hM : M ≠ 0) (hh : 0 ≤ h) : 0 < lossDen ρ M s h := by
  have h0 := sq_nonneg ρ
  have h1 := sq_pos hM
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg h0 (Rat.le_of_lt h1)) (sq_nonneg h)
  have h3 := sq_pos (show h + M * M ≠ 0 by grind)
  have h4 := Rat.mul_nonneg h0 (sq_nonneg (M * M))
  have h5 := Rat.mul_pos hs (show 0 < (h + M * M) * (h + M * M) + ρ * ρ * ((M * M) * (M * M)) by grind)
  unfold lossDen; grind

theorem kept_quotient {a b c d : Rat} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    1 - (1 - a / b / (c / d)) = a * d / (b * c) := by grind

/-- Fraction of the best score that is kept. -/
theorem kept_eq (hs : 0 < s) (hM : M ≠ 0) (hh : 0 ≤ h) : 1 - loss ρ M s h =
    (h + M * M) * (h + M * M) * (s * (s + M * M * (1 + ρ * ρ))) / (lossDen ρ M s h * (s + M * M)) := by
  have h1 := lossDen_pos (ρ := ρ) hs hM hh
  have h2 := den_pos (ρ := ρ) (M := M) hs
  have h3 := sq_pos hM
  have h4 := Rat.mul_pos hs h2
  have e : score signalY (condY ρ M) s (best ρ M h) = (h + M * M) * (h + M * M) / lossDen ρ M s h := by
    simp only [signalY, condY, best, lossDen]; rw [score_mat2]; congr 1 <;> grind
  rw [loss, e, best_score hs]
  have h5 : lossDen ρ M s h ≠ 0 := by grind
  have h6 : s * (s + M * M * (1 + ρ * ρ)) ≠ 0 := by grind
  have h7 : s + M * M ≠ 0 := by grind
  exact kept_quotient h5 h7 h6

/-- **Exact loss.** It is quadratic in the error `h - s`. -/
theorem loss_eq (hs : 0 < s) (hM : M ≠ 0) (hh : 0 ≤ h) : loss ρ M s h =
    ρ * ρ * ((M * M) * (M * M)) * ((h - s) * (h - s)) / ((s + M * M) * lossDen ρ M s h) := by
  have h1 := lossDen_pos (ρ := ρ) hs hM hh
  have h3 := sq_pos hM
  have h5 := Rat.mul_pos h1 (show 0 < s + M * M by grind)
  have hk := kept_eq (ρ := ρ) hs hM hh
  have e : loss ρ M s h = 1 - (1 - loss ρ M s h) := by grind
  rw [e, hk]
  have key : lossDen ρ M s h * (s + M * M) -
      (h + M * M) * (h + M * M) * (s * (s + M * M * (1 + ρ * ρ))) =
      ρ * ρ * ((M * M) * (M * M)) * ((h - s) * (h - s)) := by unfold lossDen; grind
  rw [← key, Rat.mul_comm (s + M * M)]
  grind

/-- **Assuming too little noise is safe.** For `0 ≤ h ≤ s` the loss is at most
`ρ²/(1 + ρ²) · s/M²`, however small `h` is. -/
theorem underestimate_safe (hs : 0 < s) (hM : M ≠ 0) (hh : 0 ≤ h) (hle : h ≤ s) :
    loss ρ M s h ≤ ρ * ρ * s / ((1 + ρ * ρ) * (M * M)) := by
  have h0 := sq_nonneg ρ
  have hm := sq_pos hM
  have h1 := lossDen_pos (ρ := ρ) hs hM hh
  have h2 := Rat.mul_pos (show 0 < s + M * M by grind) h1
  have h3 := Rat.mul_pos (show 0 < 1 + ρ * ρ by grind) hm
  rw [loss_eq hs hM hh, div_le_iff h2]
  have e (z : Rat) : ρ * ρ * s / ((1 + ρ * ρ) * (M * M)) * z = ρ * ρ * s * z / ((1 + ρ * ρ) * (M * M)) := by
    grind
  rw [e, le_div_iff h3]
  -- compare the two sides after removing the common factor `ρ²`
  have a1 : (h - s) * (h - s) ≤ s * s := by
    have := Rat.mul_nonneg hh (show 0 ≤ 2 * s - h by grind); grind
  have a2 : s * ((M * M) * (M * M) * (1 + ρ * ρ)) ≤ lossDen ρ M s h := by
    have b1 := Rat.mul_nonneg (Rat.mul_nonneg h0 (Rat.le_of_lt hm)) (sq_nonneg h)
    have b2 := Rat.mul_nonneg (Rat.le_of_lt hs) (show 0 ≤ h * h + 2 * (h * (M * M)) by
      have := sq_nonneg h
      have := Rat.mul_nonneg hh (Rat.le_of_lt hm); grind)
    unfold lossDen; grind
  have hP : 0 ≤ (M * M) * (M * M) * ((1 + ρ * ρ) * (M * M)) :=
    Rat.mul_nonneg (sq_nonneg _) (Rat.le_of_lt h3)
  have a3 := Rat.mul_le_mul_of_nonneg_left a1 hP
  have a4 := Rat.mul_le_mul_of_nonneg_left a2 (Rat.mul_nonneg (Rat.le_of_lt hs) (Rat.le_of_lt hm))
  have a5 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hs) (Rat.le_of_lt hs)) (Rat.le_of_lt h1)
  have a6 : (M * M) * (M * M) * ((h - s) * (h - s)) * ((1 + ρ * ρ) * (M * M)) ≤
      s * ((s + M * M) * lossDen ρ M s h) := by grind
  have := Rat.mul_le_mul_of_nonneg_left a6 h0
  grind

/-- **Above the true level the loss only grows.** -/
theorem loss_mono {h₁ h₂ : Rat} (hs : 0 < s) (hM : M ≠ 0) (h1 : s ≤ h₁) (h12 : h₁ ≤ h₂) :
    loss ρ M s h₁ ≤ loss ρ M s h₂ := by
  have h0 := sq_nonneg ρ
  have hm := sq_pos hM
  have p1 := lossDen_pos (ρ := ρ) (h := h₁) hs hM (by grind)
  have p2 := lossDen_pos (ρ := ρ) (h := h₂) hs hM (by grind)
  have k1 := kept_eq (ρ := ρ) (h := h₁) hs hM (by grind)
  have k2 := kept_eq (ρ := ρ) (h := h₂) hs hM (by grind)
  have hq : 0 < s + M * M := by grind
  have hc := Rat.mul_pos hs (den_pos (ρ := ρ) (M := M) hs)
  -- the polynomial inequality behind the claim
  have b1 := Rat.mul_nonneg (show 0 ≤ h₁ - s by grind) (show 0 ≤ h₂ by grind)
  have b2 := Rat.mul_nonneg (show 0 ≤ h₂ - s by grind) (show 0 ≤ h₁ by grind)
  have b3 := Rat.mul_nonneg (Rat.le_of_lt hm) (show 0 ≤ h₁ + h₂ - 2 * s by grind)
  have b4 : 0 ≤ 2 * (h₁ * h₂) - s * (h₁ + h₂) + M * M * (h₁ + h₂ - 2 * s) := by grind
  have b5 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h0 (sq_nonneg (M * M)))
    (show 0 ≤ h₂ - h₁ by grind)) b4
  have b6 : (h₂ + M * M) * (h₂ + M * M) * lossDen ρ M s h₁ ≤
      (h₁ + M * M) * (h₁ + M * M) * lossDen ρ M s h₂ := by unfold lossDen; grind
  have : 1 - loss ρ M s h₂ ≤ 1 - loss ρ M s h₁ := by
    rw [k1, k2, div_le_iff (Rat.mul_pos p2 hq)]
    have e (x z : Rat) : x / (lossDen ρ M s h₁ * (s + M * M)) * z =
      x * z / (lossDen ρ M s h₁ * (s + M * M)) := by grind
    rw [e, le_div_iff (Rat.mul_pos p1 hq)]
    have := Rat.mul_le_mul_of_nonneg_left b6 (Rat.le_of_lt (Rat.mul_pos hc hq))
    grind
  grind

/-- **Assuming far too much noise is costly.** From `h = M²` on, at most the fraction
`4 (1 + ρ²) s / (ρ² M²)` of the best score is kept. -/
theorem overestimate_collapse (hs : 0 < s) (hρ : ρ ≠ 0) (hM : M ≠ 0) (hh : M * M ≤ h) :
    1 - loss ρ M s h ≤ 4 * (1 + ρ * ρ) * s / (ρ * ρ * (M * M)) := by
  have h0 := sq_pos hρ
  have hm := sq_pos hM
  have p1 := lossDen_pos (ρ := ρ) (h := h) hs hM (by grind)
  have hq : 0 < s + M * M := by grind
  have hc := den_pos (ρ := ρ) (M := M) hs
  have hr := Rat.mul_pos h0 hm
  rw [kept_eq hs hM (by grind), div_le_iff (Rat.mul_pos p1 hq)]
  have e (z : Rat) : 4 * (1 + ρ * ρ) * s / (ρ * ρ * (M * M)) * z =
      4 * (1 + ρ * ρ) * s * z / (ρ * ρ * (M * M)) := by grind
  rw [e, le_div_iff hr]
  have a1 : (h + M * M) * (h + M * M) ≤ 4 * (h * h) := by
    have := Rat.mul_nonneg (show 0 ≤ h - M * M by grind) (show 0 ≤ 3 * h + M * M by grind); grind
  have a2 : ρ * ρ * (M * M) * (h * h) ≤ lossDen ρ M s h := by
    have := Rat.mul_nonneg (Rat.le_of_lt hs) (show 0 ≤ (h + M * M) * (h + M * M) +
      ρ * ρ * ((M * M) * (M * M)) by
        have := sq_nonneg (h + M * M)
        have := Rat.mul_nonneg (Rat.le_of_lt h0) (sq_nonneg (M * M)); grind)
    unfold lossDen; grind
  have a3 : s + M * M * (1 + ρ * ρ) ≤ (1 + ρ * ρ) * (s + M * M) := by
    have := Rat.mul_nonneg (Rat.le_of_lt h0) (Rat.le_of_lt hs); grind
  have b1 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hr)
  have b2 : (h + M * M) * (h + M * M) * (ρ * ρ * (M * M)) ≤ 4 * lossDen ρ M s h := by grind
  have b3 := Rat.mul_le_mul_of_nonneg_left b2 (Rat.le_of_lt (Rat.mul_pos hs hc))
  have b4 := Rat.mul_le_mul_of_nonneg_left a3 (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos hs p1)
    (show (0 : Rat) < 4 by decide)))
  grind

/-- At the scale `h² = M² s (1 + ρ²)/ρ²` less than half of the score is lost. Half is reached later. -/
theorem loss_lt_half_at_scale (hs : 0 < s) (hM : M ≠ 0) (hh : 0 ≤ h)
    (hscale : ρ * ρ * (h * h) = (1 + ρ * ρ) * (M * M) * s) : loss ρ M s h < 1 / 2 := by
  have h0 := sq_nonneg ρ
  have hm := sq_pos hM
  have hq : 0 < s + M * M := by grind
  have p1 := lossDen_pos (ρ := ρ) (h := h) hs hM hh
  have k := kept_eq (ρ := ρ) hs hM hh
  have hP := Rat.mul_pos p1 hq
  have hms := Rat.mul_pos hm hs
  -- `ρ ≠ 0`, because the right side of the scale equation is positive
  have hr : 0 < ρ * ρ := by
    apply Classical.byContradiction; intro hn
    have : ρ * ρ = 0 := by grind
    rw [this] at hscale; grind
  have hd : (h + M * M) * (h + M * M) * (s * (s + M * M * (1 + ρ * ρ))) * 2 - lossDen ρ M s h * (s + M * M) =
      s * ((h * h + 2 * (h * (M * M))) * (s + (1 + 2 * (ρ * ρ)) * (M * M)) -
        2 * (ρ * ρ) * ((M * M) * (M * M)) * s) := by
    unfold lossDen; grind
  have hpos : 0 < (h * h + 2 * (h * (M * M))) * (s + (1 + 2 * (ρ * ρ)) * (M * M)) -
      2 * (ρ * ρ) * ((M * M) * (M * M)) * s := by
    have a1 := Rat.mul_nonneg hh (Rat.le_of_lt hm)
    have a2 := Rat.mul_nonneg a1 (show 0 ≤ s + (1 + 2 * (ρ * ρ)) * (M * M) by
      have := Rat.mul_nonneg h0 (Rat.le_of_lt hm); grind)
    have a3 := Rat.mul_nonneg (sq_nonneg h) (Rat.le_of_lt hs)
    have a4 : ρ * ρ * ((h * h) * ((1 + 2 * (ρ * ρ)) * (M * M)) - 2 * (ρ * ρ) * ((M * M) * (M * M)) * s) =
        (M * M) * ((M * M) * s) * (1 + 3 * (ρ * ρ)) := by grind
    have a5 := Rat.mul_pos (Rat.mul_pos hm hms) (show 0 < 1 + 3 * (ρ * ρ) by grind)
    have a6 : 0 < (h * h) * ((1 + 2 * (ρ * ρ)) * (M * M)) - 2 * (ρ * ρ) * ((M * M) * (M * M)) * s := by
      apply Classical.byContradiction; intro hn
      have := Rat.mul_nonneg h0 (show 0 ≤ -((h * h) * ((1 + 2 * (ρ * ρ)) * (M * M)) -
        2 * (ρ * ρ) * ((M * M) * (M * M)) * s) by grind)
      grind
    grind
  have h3 := Rat.mul_pos hs hpos
  have : 1 / 2 < 1 - loss ρ M s h := by
    rw [k, lt_div_iff hP]; grind
  grind

/-- Exact losses for `ρ = 1`, `M = 10`, `s = 1/10` when the noise is taken 100 times too small, and 10,
100 and 10000 times too large. -/
theorem losses_exact :
    loss 1 10 (1/10) (1/1000) = 27000000 / 55152069427 ∧
    loss 1 10 (1/10) (1/1000) < 1 / 2000 ∧
    loss 1 10 (1/10) 1 < 1 / 25 ∧
    3 / 4 < loss 1 10 (1/10) 10 ∧
    loss 1 10 (1/10) 1000 = 275427 / 276094 := by decide +kernel

/-- In the same setting every assumed level from `100` on loses more than 99 percent. -/
theorem collapse_exact {h : Rat} (hh : 100 ≤ h) : 99 / 100 < loss 1 10 (1/10) h := by
  have h1 := overestimate_collapse (ρ := 1) (M := 10) (s := 1/10) (h := h) (by decide +kernel)
    (by decide) (by decide) (by grind)
  have h2 : (4 * (1 + 1 * 1) * (1/10) / (1 * 1 * (10 * 10)) : Rat) = 1 / 125 := by decide +kernel
  rw [h2] at h1; grind

end ExactObstructions.SchurEig.Nuisance

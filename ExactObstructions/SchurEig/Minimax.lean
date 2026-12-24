import ExactObstructions.SchurEig.Two

/-!
Two standardized sensors have known correlations with the target, but the correlation `c` between the
sensors was never measured. It is only known that the full correlation matrix is positive semidefinite.
For each setting we find the probe with the best guaranteed score.
-/

namespace ExactObstructions.SchurEig.Minimax

open ExactMatrix ExactMatrix.Mat

/-- Signal matrix for correlations `r₁`, `r₂` with the target. -/
def signal (r₁ r₂ : Rat) : Mat Rat 2 2 := mat2 (r₁ * r₁) (r₁ * r₂) (r₁ * r₂) (r₂ * r₂)
/-- Covariance of the two sensors given the target. -/
def cond (r₁ r₂ c : Rat) : Mat Rat 2 2 :=
  mat2 (1 - r₁ * r₁) (c - r₁ * r₂) (c - r₁ * r₂) (1 - r₂ * r₂)
/-- Score of the probe `a` when the unknown correlation is `c`. -/
def value (r₁ r₂ s c : Rat) (a : Vec Rat 2) : Rat := score (signal r₁ r₂) (cond r₁ r₂ c) s a

/-- `v` is the largest score that can be guaranteed against every `c` in `I`, and `a` guarantees it: `a`
scores at least `v` for all `c` in `I`, and every probe scores at most `v` for some `c` in `I`. -/
structure IsMinimax (I : Rat → Prop) (r₁ r₂ s : Rat) (a : Vec Rat 2) (v : Rat) : Prop where
  guarantee : ∀ c, I c → v ≤ value r₁ r₂ s c a
  optimal : ∀ b, ∃ c, I c ∧ value r₁ r₂ s c b ≤ v

/-- The guaranteed value is unique. -/
theorem IsMinimax.unique {I r₁ r₂ s a b v w} (h : IsMinimax I r₁ r₂ s a v)
    (h' : IsMinimax I r₁ r₂ s b w) : v = w := by
  obtain ⟨c, hc, h1⟩ := h'.optimal a
  obtain ⟨c', hc', h2⟩ := h.optimal b
  have := h.guarantee c hc
  have := h'.guarantee c' hc'
  grind

theorem IsMinimax.congr {I I' : Rat → Prop} {r₁ r₂ s a v} (h : IsMinimax I r₁ r₂ s a v)
    (e : ∀ c, I' c ↔ I c) : IsMinimax I' r₁ r₂ s a v :=
  ⟨fun c hc => h.guarantee c ((e c).mp hc), fun b =>
    let ⟨c, hc, hv⟩ := h.optimal b; ⟨c, (e c).mpr hc, hv⟩⟩

/-- Joint model of the two sensors and the target, all of unit variance. -/
def model (r₁ r₂ c : Rat) : Joint 2 1 := ⟨mat2 1 c c 1, fun i _ => vec2 r₁ r₂ i, 1⟩

/-- `signal` and `cond` are the matrices of this model. -/
theorem model_blocks (r₁ r₂ c : Rat) :
    (model r₁ r₂ c).signal 1 = signal r₁ r₂ ∧ (model r₁ r₂ c).cond 1 = cond r₁ r₂ c := by
  constructor <;> funext i j <;>
  · match i with
    | 0 | 1 => match j with
      | 0 | 1 =>
        simp [Joint.cond, Joint.signal, model, signal, cond, Mat.mul_apply, sum, mat2, vec2,
          tr_apply] <;> grind

/-- The three variables admit the correlation `c` exactly when `cond` is positive semidefinite. -/
theorem model_psd_iff (r₁ r₂ c : Rat) : PSD (model r₁ r₂ c).full ↔ PSD (cond r₁ r₂ c) := by
  constructor
  · intro h
    have := Joint.psd_cond h (W := 1) ⟨Mat.mul_one _, Mat.one_mul _⟩
    rwa [(model_blocks r₁ r₂ c).2] at this
  · intro h v
    rw [stack_split v, Joint.quad_full]
    generalize (fun i => v (Fin.castAdd 1 i)) = a
    generalize hb : (fun j => v (Fin.natAdd 2 j)) = b
    have h1 := h a
    rw [vec2_eta a] at h1 ⊢
    generalize a 0 = x at h1 ⊢; generalize a 1 = y at h1 ⊢
    have e1 : dot (vec2 x y) ((model r₁ r₂ c).XY.app b) = (x * r₁ + y * r₂) * b 0 := by
      show x * (r₁ * b 0 + 0) + (y * (r₂ * b 0 + 0) + 0) = _; grind
    have e2 : quad (model r₁ r₂ c).YY b = b 0 * b 0 := by
      show quad (1 : Mat Rat 1 1) b = _
      rw [quad_one]; show b 0 * b 0 + 0 = _; grind
    have e3 : quad (model r₁ r₂ c).XX (vec2 x y) = 1 * (x * x) + (c + c) * (x * y) + 1 * (y * y) :=
      quad_mat2 _ _ _ _ _ _
    simp only [cond] at h1
    rw [quad_mat2] at h1
    have h2 := sq_nonneg (b 0 + (x * r₁ + y * r₂))
    rw [e1, e2, e3]; grind

theorem value_eq (r₁ r₂ s c x y : Rat) : value r₁ r₂ s c (vec2 x y) =
    (r₁ * x + r₂ * y) * (r₁ * x + r₂ * y) /
      ((1 - r₁ * r₁ + s) * (x * x) + 2 * (c - r₁ * r₂) * (x * y) + (1 - r₂ * r₂ + s) * (y * y)) := by
  simp only [value, signal, cond]; rw [score_mat2]; congr 1 <;> grind

/-! ### First setting: correlations `4/5` and `3/5`, noise `1/25`, nothing else known -/

/-- The admissible values of `c`. -/
theorem first_interval (c : Rat) : PSD (model (4/5) (3/5) c).full ↔ 0 ≤ c ∧ c ≤ 24/25 := by
  rw [model_psd_iff]; simp only [cond]; rw [psd_mat2]
  constructor
  · rintro ⟨_, _, h⟩
    constructor
    · apply Classical.byContradiction; intro hn
      have := Rat.mul_pos (show 0 < -c by grind) (show 0 < 24/25 - c by grind); grind
    · apply Classical.byContradiction; intro hn
      have := Rat.mul_pos (show 0 < c - 24/25 by grind) (show 0 < c by grind); grind
  · rintro ⟨h1, h2⟩
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    have := Rat.mul_nonneg h1 (show 0 ≤ 24/25 - c by grind); grind

/-- The first sensor alone is the best guaranteed choice, with value `8/5`. -/
theorem first_minimax :
    IsMinimax (fun c => PSD (model (4/5) (3/5) c).full) (4/5) (3/5) (1/25) (vec2 1 0) (8/5) := by
  refine IsMinimax.congr (I := fun c => 0 ≤ c ∧ c ≤ 24/25) ⟨fun c _ => ?_, fun b => ?_⟩ first_interval
  · rw [value_eq]
    have : (4/5 * 1 + 3/5 * 0) * (4/5 * 1 + 3/5 * 0) /
      ((1 - 4/5 * (4/5) + 1/25) * (1 * 1) + 2 * (c - 4/5 * (3/5)) * (1 * 0) +
        (1 - 3/5 * (3/5) + 1/25) * (0 * 0)) = (8/5 : Rat) := by
      have : (1 - 4/5 * (4/5) + 1/25) * (1 * 1) + 2 * (c - 4/5 * (3/5)) * (1 * 0) +
        (1 - 3/5 * (3/5) + 1/25) * (0 * 0) = (2/5 : Rat) := by grind
      rw [this]; decide +kernel
    rw [this]; exact Rat.le_refl
  · rw [vec2_eta b]
    generalize b 0 = x; generalize b 1 = y
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    by_cases hz : x * x + y * y = 0
    · have h1 : x = 0 := eq_zero_of_sq (by grind)
      have h2 : y = 0 := eq_zero_of_sq (by grind)
      refine ⟨0, by decide +kernel, ?_⟩
      rw [h1, h2]; decide +kernel
    by_cases hxy : 0 ≤ x * y
    · refine ⟨24/25, by decide +kernel, ?_⟩
      rw [value_eq, div_le_iff (by grind)]; grind
    · refine ⟨0, by decide +kernel, ?_⟩
      have h1 := sq_nonneg (3 * x + 4 * y)
      rw [value_eq, div_le_iff (by grind)]; grind

/-- Adding both sensors looks ten times better if `c = 0` is assumed, but guarantees less than `1`. -/
theorem first_plug_in :
    value (4/5) (3/5) (1/25) 0 (vec2 1 1) = 49/3 ∧ value (4/5) (3/5) (1/25) (24/25) (vec2 1 1) = 49/51 := by
  decide +kernel

/-! ### Second setting: a fourth variable with correlations `3/5` and `-3/5` to the sensors -/

/-- Correlation form of target `t`, sensors `x`, `y` and anchor `z`; `e` is the unknown correlation
between target and anchor. -/
def anchorForm (c e t x y z : Rat) : Rat :=
  t * t + x * x + y * y + z * z + 2 * (4/5 * (t * x) + 3/5 * (t * y) + e * (t * z) + c * (x * y) +
    3/5 * (x * z) - 3/5 * (y * z))

def shiftX (c i j t x z : Rat) : Rat := x + (4/5 - 3/5 * c) * (i * j) * t + 3/5 * i * z
def shiftY (c i j t y z : Rat) : Rat := y + (3/5 - 4/5 * c) * (i * j) * t - 3/5 * i * z

/-- Two completed squares, plus what is left in `t` and in `z`. -/
theorem anchorForm_squares {c i j t x y z : Rat} (hi : i * (1 - c) = 1) (hj : j * (1 + c) = 1) :
    anchorForm c (3/25 * i) t x y z =
      1/2 * ((1 + c) * ((shiftX c i j t x z + shiftY c i j t y z) *
        (shiftX c i j t x z + shiftY c i j t y z))) +
      1/2 * ((1 - c) * ((shiftX c i j t x z - shiftY c i j t y z) *
        (shiftX c i j t x z - shiftY c i j t y z))) + c * (24/25 - c) * (i * j) * (t * t) +
      (7/25 - c) * i * (z * z) := by
  -- the coefficients of `x + y` and `x - y` separately
  have hs : (1 + c) * (shiftX c i j t x z + shiftY c i j t y z) = (1 + c) * (x + y) + 7/5 * t := by
    unfold shiftX shiftY; grind
  have hd : (1 - c) * (shiftX c i j t x z - shiftY c i j t y z) =
      (1 - c) * (x - y) + 1/5 * t + 6/5 * z := by unfold shiftX shiftY; grind
  have es : shiftX c i j t x z + shiftY c i j t y z = x + y + 7/5 * j * t := by grind
  have ed : shiftX c i j t x z - shiftY c i j t y z = x - y + 1/5 * i * t + 6/5 * i * z := by grind
  have hij : i * j = 1/2 * (i + j) := by grind
  rw [es, ed, hij]; unfold anchorForm; grind

theorem four_terms {a b c d : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ 1/2 * a + 1/2 * b + c + d := by grind

/-- The anchor lowers the upper end of the interval from `24/25` to `7/25`. -/
theorem second_interval (c : Rat) :
    (∃ e, ∀ t x y z, 0 ≤ anchorForm c e t x y z) ↔ 0 ≤ c ∧ c ≤ 7/25 := by
  constructor
  · rintro ⟨e, h⟩
    have h1 : 0 ≤ c := by
      have h3 : PSD (cond (4/5) (3/5) c) := by
        intro a
        rw [vec2_eta a]; simp only [cond]; rw [quad_mat2]
        have := h (-(4/5 * a 0 + 3/5 * a 1)) (a 0) (a 1) 0
        unfold anchorForm at this; grind
      exact ((first_interval c).mp ((model_psd_iff _ _ _).mpr h3)).1
    refine ⟨h1, ?_⟩
    have := h 0 1 (-1) (-(6/5))
    unfold anchorForm at this; grind
  · rintro ⟨h1, h2⟩
    have hc : 1 - c ≠ 0 := by grind
    refine ⟨3 / (25 * (1 - c)), fun t x y z => ?_⟩
    -- complete squares for `x` and `y`; what remains is a sum of a `t²` and a `z²` term
    obtain ⟨i, hi⟩ : ∃ i, i * (1 - c) = 1 := ⟨(1 - c)⁻¹, Rat.inv_mul_cancel _ hc⟩
    obtain ⟨j, hj⟩ : ∃ j, j * (1 + c) = 1 := ⟨(1 + c)⁻¹, Rat.inv_mul_cancel _ (by grind)⟩
    have hi0 : 0 < i := by
      apply Classical.byContradiction; intro hn
      have := Rat.mul_nonneg (show 0 ≤ -i by grind) (show 0 ≤ 1 - c by grind); grind
    have hj0 : 0 < j := by
      apply Classical.byContradiction; intro hn
      have := Rat.mul_nonneg (show 0 ≤ -j by grind) (show 0 ≤ 1 + c by grind); grind
    have he : 3 / (25 * (1 - c)) = 3/25 * i := by grind
    have a1 := Rat.mul_nonneg (show 0 ≤ 1 + c by grind)
      (sq_nonneg (shiftX c i j t x z + shiftY c i j t y z))
    have a2 := Rat.mul_nonneg (show 0 ≤ 1 - c by grind)
      (sq_nonneg (shiftX c i j t x z - shiftY c i j t y z))
    have a3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h1 (show 0 ≤ 24/25 - c by grind))
      (Rat.le_of_lt (Rat.mul_pos hi0 hj0))) (sq_nonneg t)
    have a4 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 7/25 - c by grind) (Rat.le_of_lt hi0)) (sq_nonneg z)
    have key := anchorForm_squares (t := t) (x := x) (y := y) (z := z) hi hj
    rw [he, key]; exact four_terms a1 a2 a3 a4

/-- With the anchor, the best guaranteed probe mixes both sensors. Its value is `482/145`. -/
theorem second_minimax : IsMinimax (fun c => ∃ e, ∀ t x y z, 0 ≤ anchorForm c e t x y z)
    (4/5) (3/5) (1/25) (vec2 83 50) (482/145) := by
  refine IsMinimax.congr (I := fun c => 0 ≤ c ∧ c ≤ 7/25)
    ⟨fun c hc => ?_, fun b => ⟨7/25, by decide +kernel, ?_⟩⟩ second_interval
  · rw [value_eq, le_div_iff (by grind)]; grind
  · rw [vec2_eta b]
    generalize b 0 = x; generalize b 1 = y
    have h1 := sq_nonneg (50 * x - 83 * y)
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have h2 := sq_nonneg (x - y)
    by_cases hz : x * x + y * y = 0
    · have h1 : x = 0 := eq_zero_of_sq (by grind)
      have h2 : y = 0 := eq_zero_of_sq (by grind)
      rw [h1, h2]; decide +kernel
    · rw [value_eq, div_le_iff (by grind)]; grind

/-- More than twice the value without the anchor. -/
theorem second_beats_first : 2 * (8/5) < (482/145 : Rat) := by decide +kernel

/-! ### Third setting: correlations `1/2` and `1/2`, noise `1/10` -/

theorem third_interval (c : Rat) : PSD (model (1/2) (1/2) c).full ↔ -(1/2) ≤ c ∧ c ≤ 1 := by
  rw [model_psd_iff]; simp only [cond]; rw [psd_mat2]
  constructor
  · rintro ⟨_, _, h⟩
    constructor
    · apply Classical.byContradiction; intro hn
      have := Rat.mul_pos (show 0 < -(1/2) - c by grind) (show 0 < 1 - c by grind); grind
    · apply Classical.byContradiction; intro hn
      have := Rat.mul_pos (show 0 < c - 1 by grind) (show 0 < c + 1/2 by grind); grind
  · rintro ⟨h1, h2⟩
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    have := Rat.mul_nonneg (show 0 ≤ c + 1/2 by grind) (show 0 ≤ 1 - c by grind); grind

/-- Equal weights are optimal on every interval with the upper end `t`; the value is `5 / (6 + 10 t)`. -/
theorem third_minimax {t : Rat} (I : Rat → Prop) (ht : I t) (hI : ∀ c, I c → -(1/2) ≤ c ∧ c ≤ t)
    (h1 : t ≤ 1) : IsMinimax I (1/2) (1/2) (1/10) (vec2 1 1) (5 / (6 + 10 * t)) := by
  have h0 := (hI t ht).1
  refine ⟨fun c hc => ?_, fun b => ⟨t, ht, ?_⟩⟩
  · have := hI c hc
    rw [value_eq, le_div_iff (by grind)]
    have e (z : Rat) : 5 / (6 + 10 * t) * z = 5 * z / (6 + 10 * t) := by grind
    rw [e, div_le_iff (by grind)]; grind
  · rw [vec2_eta b]
    generalize b 0 = x; generalize b 1 = y
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have h3 := sq_nonneg (x - y)
    have h4 := sq_nonneg (x + y)
    by_cases hz : x * x + y * y = 0
    · have h1 : x = 0 := eq_zero_of_sq (by grind)
      have h2 : y = 0 := eq_zero_of_sq (by grind)
      have h5 : 0 ≤ 5 / (6 + 10 * t) := by rw [le_div_iff (by grind)]; grind
      rw [h1, h2, value_eq]
      have : (1/2 * 0 + 1/2 * 0 : Rat) * (1/2 * 0 + 1/2 * 0) = 0 := by decide +kernel
      rw [this, Rat.div_def, Rat.zero_mul]; exact h5
    · have h5 := Rat.mul_nonneg (show 0 ≤ t + 1/2 by grind) h4
      have h6 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) h3
      rw [value_eq, div_le_iff (by grind)]
      have e (z : Rat) : 5 / (6 + 10 * t) * z = 5 * z / (6 + 10 * t) := by grind
      rw [e, le_div_iff (by grind)]; grind

/-- With nothing else known the guaranteed value is `5/16`. -/
theorem third_open_minimax :
    IsMinimax (fun c => PSD (model (1/2) (1/2) c).full) (1/2) (1/2) (1/10) (vec2 1 1) (5/16) := by
  have := third_minimax (fun c => -(1/2) ≤ c ∧ c ≤ 1) (t := 1) (by decide +kernel) (fun _ h => h)
    (by decide)
  rw [show (5 / (6 + 10 * 1) : Rat) = 5/16 by decide +kernel] at this
  exact this.congr third_interval

/-- Four variables in a chain, neighbours correlated `2/3`, second neighbours uncorrelated. `c` is the
correlation of the two ends. -/
def chainForm (c x u v y : Rat) : Rat :=
  x * x + u * u + v * v + y * y + 2 * (2/3 * (x * u) + 2/3 * (u * v) + 2/3 * (v * y) + c * (x * y))

/-- The chain forces the ends to be negatively correlated. -/
theorem chain_interval (c : Rat) :
    (∀ x u v y, 0 ≤ chainForm c x u v y) ↔ -(11/15) ≤ c ∧ c ≤ -(1/3) := by
  constructor
  · intro h
    have h1 := h 1 (-2) 2 (-1)
    have h2 := h 1 (-(2/5)) (-(2/5)) 1
    unfold chainForm at h1 h2
    grind
  · rintro ⟨h1, h2⟩ x u v y
    let p := u + 6/5 * x - 4/5 * y
    let q := v + 6/5 * y - 4/5 * x
    have a1 := sq_nonneg (p + 2/3 * q)
    have a2 := sq_nonneg q
    have a3 := Rat.mul_nonneg (show 0 ≤ -(1/3) - c by grind) (sq_nonneg (x - y))
    have a4 := Rat.mul_nonneg (show 0 ≤ c + 11/15 by grind) (sq_nonneg (x + y))
    have key : chainForm c x u v y = (p + 2/3 * q) * (p + 2/3 * q) + 5/9 * (q * q) +
        1/2 * ((-(1/3) - c) * ((x - y) * (x - y))) + 1/2 * ((c + 11/15) * ((x + y) * (x + y))) := by
      simp only [chainForm, p, q]; grind
    rw [key]; grind

/-- The chain together with a target `t` of correlation `1/2` with both ends; `e` and `f` are its
unknown correlations with the two middle variables. -/
def chainTargetForm (c e f t x u v y : Rat) : Rat :=
  t * t + chainForm c x u v y + 2 * (1/2 * (t * x) + 1/2 * (t * y) + e * (t * u) + f * (t * v))

/-- With the target included, `c` lies between `-1/2` and `-1/3`, and every such value occurs. -/
theorem chain_target_interval (c : Rat) :
    (∃ e f, ∀ t x u v y, 0 ≤ chainTargetForm c e f t x u v y) ↔ -(1/2) ≤ c ∧ c ≤ -(1/3) := by
  constructor
  · rintro ⟨e, f, h⟩
    refine ⟨?_, ((chain_interval c).mp fun x u v y => ?_).2⟩
    · have := h 1 (-1) 0 0 (-1)
      unfold chainTargetForm chainForm at this; grind
    · have := h 0 x u v y
      unfold chainTargetForm at this; grind
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ : ∃ j, j * (1 + c) = 1 := ⟨(1 + c)⁻¹, Rat.inv_mul_cancel _ (by grind)⟩
    refine ⟨1/3 * j, 1/3 * j, fun t x u v y => ?_⟩
    have a1 := (chain_interval c).mpr ⟨by grind, h2⟩ (x + 1/2 * j * t) u v (y + 1/2 * j * t)
    have hj2 : j ≤ 2 := by
      apply Classical.byContradiction; intro hn
      have := Rat.mul_nonneg (show 0 ≤ j by grind) (show 0 ≤ c + 1/2 by grind); grind
    have a2 := Rat.mul_nonneg (show 0 ≤ 1 - 1/2 * j by grind) (sq_nonneg t)
    have key : chainTargetForm c (1/3 * j) (1/3 * j) t x u v y =
        chainForm c (x + 1/2 * j * t) u v (y + 1/2 * j * t) + (1 - 1/2 * j) * (t * t) := by
      simp only [chainTargetForm, chainForm]; grind
    rw [key]; grind

/-- With the chain the same probe `(1, 1)` is optimal and the guaranteed value is `15/8`. -/
theorem third_chain_minimax :
    IsMinimax (fun c => ∃ e f, ∀ t x u v y, 0 ≤ chainTargetForm c e f t x u v y)
      (1/2) (1/2) (1/10) (vec2 1 1) (15/8) := by
  have := third_minimax (fun c => -(1/2) ≤ c ∧ c ≤ -(1/3)) (t := -(1/3)) (by decide +kernel)
    (fun _ h => h) (by decide +kernel)
  rw [show (5 / (6 + 10 * -(1/3)) : Rat) = 15/8 by decide +kernel] at this
  exact this.congr chain_target_interval

/-- **Six times.** Any guaranteed value with the chain is exactly six times any guaranteed value
without it. A single sensor scores `5/17` whatever `c` is. -/
theorem third_six_times {a b : Vec Rat 2} {v w : Rat}
    (h : IsMinimax (fun c => PSD (model (1/2) (1/2) c).full) (1/2) (1/2) (1/10) a v)
    (h' : IsMinimax (fun c => ∃ e f, ∀ t x u v y, 0 ≤ chainTargetForm c e f t x u v y)
      (1/2) (1/2) (1/10) b w) : w = 6 * v := by
  rw [h.unique third_open_minimax, h'.unique third_chain_minimax]; decide +kernel

end ExactObstructions.SchurEig.Minimax

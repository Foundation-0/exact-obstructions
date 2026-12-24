import ExactObstructions.ExactMatrix

/-!
Quadratic forms over the rationals, the Cauchy-Schwarz inequality for positive semidefinite matrices,
and the best probe when the signal is a single direction.
-/

namespace ExactObstructions.SchurEig

open ExactMatrix ExactMatrix.Mat

variable {n : Nat}

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind

theorem eq_zero_of_sq {x : Rat} (h : x * x = 0) : x = 0 := by
  rcases Rat.mul_eq_zero.mp h with h | h <;> exact h

theorem sq_pos {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  have := sq_nonneg x
  have : x * x ≠ 0 := fun e => h (eq_zero_of_sq e)
  grind

theorem le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have e : b / c * c = b := by grind
  constructor
  · intro h
    have := Rat.mul_nonneg (show 0 ≤ b / c - a by grind) (Rat.le_of_lt hc); grind
  · intro h
    apply Classical.byContradiction; intro hn
    have := Rat.mul_pos (show 0 < a - b / c by grind) hc; grind

theorem div_le_iff {a b c : Rat} (hc : 0 < c) : b / c ≤ a ↔ b ≤ a * c := by
  have e : b / c * c = b := by grind
  constructor
  · intro h
    have := Rat.mul_nonneg (show 0 ≤ a - b / c by grind) (Rat.le_of_lt hc); grind
  · intro h
    apply Classical.byContradiction; intro hn
    have := Rat.mul_pos (show 0 < b / c - a by grind) hc; grind

theorem div_lt_iff {a b c : Rat} (hc : 0 < c) : b / c < a ↔ b < a * c := by
  have := le_div_iff (a := a) (b := b) hc
  grind

theorem lt_div_iff {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have := div_le_iff (a := a) (b := b) hc
  grind

theorem sum_nonneg : ∀ {n : Nat} (f : Fin n → Rat), (∀ i, 0 ≤ f i) → 0 ≤ sum f
  | 0, _, _ => by simp only [sum]; grind
  | _ + 1, f, h => by
      simp only [sum]
      have h1 := h 0
      have h2 := sum_nonneg (fun i => f i.succ) (fun i => h i.succ)
      grind

theorem dot_self_nonneg (a : Vec Rat n) : 0 ≤ dot a a := sum_nonneg _ fun _ => sq_nonneg _

theorem eq_zero_of_dot_self : ∀ {n : Nat} (a : Vec Rat n), dot a a = 0 → ∀ i, a i = 0
  | 0, _, _ => fun i => i.elim0
  | n + 1, a, h => by
      have h' : a 0 * a 0 + dot (fun i : Fin n => a i.succ) (fun i => a i.succ) = 0 := h
      have h1 := sq_nonneg (a 0)
      have h2 := dot_self_nonneg fun i : Fin n => a i.succ
      have h3 : a 0 = 0 := eq_zero_of_sq (by grind)
      have h4 := eq_zero_of_dot_self (fun i : Fin n => a i.succ) (by grind)
      exact fun i => Fin.cases h3 h4 i

theorem dot_self_pos {a : Vec Rat n} (h : ∃ i, a i ≠ 0) : 0 < dot a a := by
  have h1 := dot_self_nonneg a
  have h2 : dot a a ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := h; exact hi (eq_zero_of_dot_self a e i)
  grind

/-- Positive semidefinite: the quadratic form is never negative. -/
def PSD (A : Mat Rat n n) : Prop := ∀ a, 0 ≤ quad A a

theorem symm_swap {A : Mat Rat n n} (hA : Aᵀ = A) (a b : Vec Rat n) :
    dot a (A.app b) = dot b (A.app a) := by
  rw [dot_app, hA, dot_comm]

theorem app_combo (A : Mat Rat n n) (s t : Rat) (a b : Vec Rat n) :
    A.app (fun i => s * a i + t * b i) = fun i => s * A.app a i + t * A.app b i := by
  funext i
  simp only [app]
  rw [← sum_mul_left, ← sum_mul_left, ← sum_add]; exact sum_congr fun _ => by grind

theorem quad_combo {A : Mat Rat n n} (hA : Aᵀ = A) (s t : Rat) (a b : Vec Rat n) :
    quad A (fun i => s * a i + t * b i) =
      s * s * quad A a + 2 * (s * t) * dot a (A.app b) + t * t * quad A b := by
  have h := symm_swap hA a b
  simp only [quad]
  rw [app_combo, dot_add, dot_smul, dot_smul, dot_comm _ (A.app a), dot_comm _ (A.app b), dot_add,
    dot_smul, dot_smul, dot_add, dot_smul, dot_smul, dot_comm (A.app a) a, dot_comm (A.app b) b,
    dot_comm (A.app a) b, dot_comm (A.app b) a]
  grind

/-- Cauchy-Schwarz for a symmetric positive semidefinite matrix. -/
theorem cauchy_schwarz {A : Mat Rat n n} (hA : Aᵀ = A) (hp : PSD A) (a b : Vec Rat n) :
    dot a (A.app b) * dot a (A.app b) ≤ quad A a * quad A b := by
  have hb := hp b
  by_cases hq : quad A b = 0
  · have : dot a (A.app b) = 0 := by
      apply Classical.byContradiction; intro hne
      have h1 := hp fun i => 1 * a i + (-(quad A a + 1) / (2 * dot a (A.app b))) * b i
      rw [quad_combo hA, hq] at h1
      have h2 : 2 * (1 * (-(quad A a + 1) / (2 * dot a (A.app b)))) * dot a (A.app b) =
          -(quad A a + 1) := by grind
      grind
    rw [this, hq]; grind
  · have h1 := hp fun i => quad A b * a i + (-dot a (A.app b)) * b i
    rw [quad_combo hA] at h1
    have h2 : 0 ≤ quad A b * (quad A a * quad A b - dot a (A.app b) * dot a (A.app b)) := by grind
    apply Classical.byContradiction; intro hn
    have := Rat.mul_pos (show 0 < quad A b by grind)
      (show 0 < dot a (A.app b) * dot a (A.app b) - quad A a * quad A b by grind)
    grind

theorem quad_sub (A B : Mat Rat n n) (a : Vec Rat n) : quad (A - B) a = quad A a - quad B a := by
  simp only [quad]; rw [← dot_sub]; exact congrArg _ (funext fun i => app_sub_mat A B a i)

theorem quad_add (A B : Mat Rat n n) (a : Vec Rat n) : quad (A + B) a = quad A a + quad B a := by
  simp only [quad]; rw [← dot_add]; exact congrArg _ (funext fun i => app_add_mat A B a i)

theorem quad_scale (c : Rat) (A : Mat Rat n n) (a : Vec Rat n) : quad (scale c A) a = c * quad A a := by
  simp only [quad]; rw [← dot_smul]; exact congrArg _ (funext fun i => app_scale_mat c A a i)

theorem quad_one (a : Vec Rat n) : quad (1 : Mat Rat n n) a = dot a a := by
  have : (1 : Mat Rat n n).app a = a := by
    funext i
    exact congrFun (congrFun (Mat.one_mul fun i (_ : Fin 1) => a i) i) 0
  rw [quad, this]

theorem quad_outer (u v a : Vec Rat n) : quad (outer u v) a = dot u a * dot v a := by
  have : (outer u v).app a = fun i => dot v a * u i := funext fun i => by rw [app_outer]; grind
  rw [quad, this, dot_smul, dot_comm a u]; grind

theorem outer_symm (u : Vec Rat n) : (outer u u)ᵀ = outer u u := by
  apply Mat.ext; intro i j; simp only [tr_apply, outer_apply]; grind

/-- A matrix of the form `M Mᵀ` is positive semidefinite. -/
theorem psd_mul_tr {m : Nat} (M : Mat Rat n m) : PSD (M * Mᵀ) := by
  intro a
  rw [quad, app_mul, dot_app]; exact dot_self_nonneg _

/-! ### Scores -/

/-- Signal over noise of the probe `a`: signal matrix `B`, conditional covariance `C`, and sensor noise
`s` for a probe of unit length. The value does not change when `a` is rescaled. -/
def score (B C : Mat Rat n n) (s : Rat) (a : Vec Rat n) : Rat := quad B a / (quad C a + s * dot a a)

theorem score_den_pos {C : Mat Rat n n} (hC : PSD C) {s : Rat} (hs : 0 < s) {a : Vec Rat n}
    (ha : ∃ i, a i ≠ 0) : 0 < quad C a + s * dot a a := by
  have h1 := hC a
  have h2 := Rat.mul_pos hs (dot_self_pos ha)
  grind

theorem score_smul (B C : Mat Rat n n) (s c : Rat) (hc : c ≠ 0) (a : Vec Rat n) :
    score B C s (fun i => c * a i) = score B C s a := by
  have q (A : Mat Rat n n) : quad A (fun i => c * a i) = c * c * quad A a := by
    have : A.app (fun i => c * a i) = fun i => c * A.app a i := by
      funext i; simp only [app]; rw [← sum_mul_left]; exact sum_congr fun _ => by grind
    simp only [quad]; rw [this, dot_smul, dot_comm, dot_smul, dot_comm]; grind
  have d : dot (fun i => c * a i) (fun i => c * a i) = c * c * dot a a := by
    rw [dot_smul, dot_comm, dot_smul]; grind
  unfold score; rw [q, q, d]
  have hc2 : c * c ≠ 0 := fun e => hc (eq_zero_of_sq e)
  by_cases h : quad C a + s * dot a a = 0
  · have h' : c * c * quad C a + s * (c * c * dot a a) = 0 := by grind
    rw [h, h', Rat.div_def, Rat.div_def, Rat.inv_zero]; grind
  · have h' : c * c * quad C a + s * (c * c * dot a a) ≠ 0 := by
      intro e
      have : c * c * (quad C a + s * dot a a) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h1 | h1 <;> contradiction
    grind

/-- **Best probe for one signal direction.** If `(C + s I) p = r`, no probe scores more than `r · p`
against the signal `r rᵀ`. Any number of sensors. -/
theorem rankOne_le {C : Mat Rat n n} (hC : Cᵀ = C) (hp : PSD C) {s : Rat} (hs : 0 < s)
    {r p : Vec Rat n} (h : ∀ i, C.app p i + s * p i = r i) (a : Vec Rat n) :
    score (outer r r) C s a ≤ dot r p := by
  let A : Mat Rat n n := C + scale s 1
  have hA : Aᵀ = A := by
    apply Mat.ext; intro i j
    have h1 := congrFun (congrFun hC i) j
    have h2 := congrFun (congrFun (tr_one (K := Rat) (n := n)) i) j
    simp only [tr_apply] at h1 h2
    simp only [A, tr_apply, add_apply, scale_apply, h1, h2]
  have hq (a) : quad A a = quad C a + s * dot a a := by
    simp only [A]; rw [quad_add, quad_scale, quad_one]
  have hAp : A.app p = r := by
    funext i
    have h1 := congrFun (congrFun (Mat.one_mul fun i (_ : Fin 1) => p i) i) 0
    simp only [A]
    rw [app_add_mat, app_scale_mat, ← h i]
    exact congrArg (fun x => C.app p i + s * x) h1
  have hAP : PSD A := fun a => by
    rw [hq]
    have h1 := hp a
    have h2 := Rat.mul_nonneg (Rat.le_of_lt hs) (dot_self_nonneg a)
    grind
  have cs := cauchy_schwarz hA hAP a p
  rw [hAp] at cs
  have hrp : quad A p = dot r p := by rw [quad, hAp, dot_comm]
  have hrp0 := hAP p
  rw [hrp] at cs hrp0
  by_cases h0 : 0 < quad A a
  · unfold score
    rw [← hq, div_le_iff h0, quad_outer, dot_comm r a]; grind
  · have h1 : quad A a = 0 := by have := hAP a; grind
    unfold score; rw [← hq, h1, Rat.div_def, Rat.inv_zero]; grind

/-- The value `r · p` is attained by `p`. -/
theorem rankOne_eq {C : Mat Rat n n} (hp : PSD C) {s : Rat} (hs : 0 < s)
    {r p : Vec Rat n} (h : ∀ i, C.app p i + s * p i = r i) (hp0 : ∃ i, p i ≠ 0) :
    score (outer r r) C s p = dot r p := by
  have hd := score_den_pos hp hs hp0
  have e : quad C p + s * dot p p = dot r p := by
    simp only [quad]; rw [← dot_smul, ← dot_add, dot_comm r p]
    exact congrArg _ (funext h)
  unfold score; rw [quad_outer]; rw [e] at hd ⊢; grind

end ExactObstructions.SchurEig

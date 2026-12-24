import ExactObstructions.SchurEig.Basic

/-!
Updating a joint covariance matrix after a noisy linear observation, for any number of sensors, any
number of target variables and any number of observations.
-/

namespace ExactObstructions.SchurEig

open ExactMatrix ExactMatrix.Mat

variable {d k : Nat}

/-- Covariance after observing `aᵀ X + noise`, where the noise has variance `s`. -/
def downdate (S : Mat Rat d d) (a : Vec Rat d) (s : Rat) : Mat Rat d d :=
  S - scale (quad S a + s)⁻¹ (outer (S.app a) (S.app a))

theorem downdate_symm {S : Mat Rat d d} (h : Sᵀ = S) (a s) : (downdate S a s)ᵀ = downdate S a s := by
  apply Mat.ext; intro i j
  have := congrFun (congrFun h i) j
  simp only [tr_apply] at this
  simp only [downdate, tr_apply, sub_apply, scale_apply, outer_apply, this]; grind

theorem dot_downdate {S : Mat Rat d d} (h : Sᵀ = S) (a s) (b c : Vec Rat d) :
    dot b ((downdate S a s).app c) =
      dot b (S.app c) - (quad S a + s)⁻¹ * (dot b (S.app a) * dot a (S.app c)) := by
  have : (downdate S a s).app c =
      fun i => S.app c i - ((quad S a + s)⁻¹ * dot (S.app a) c) * S.app a i := by
    funext i; simp only [downdate]; rw [app_sub_mat, app_scale_mat, app_outer]; grind
  rw [this, dot_sub, dot_smul, dot_comm (S.app a) c, symm_swap h c a]; grind

/-- Observing never makes a covariance matrix indefinite. -/
theorem downdate_psd {S : Mat Rat d d} (h : Sᵀ = S) (hp : PSD S) (a) {s : Rat} (hs : 0 < s) :
    PSD (downdate S a s) := by
  intro b
  have cs := cauchy_schwarz h hp b a
  have ha := hp a
  have hb := hp b
  have hg : 0 < quad S a + s := by grind
  have h1 := Rat.mul_nonneg hb (Rat.le_of_lt hs)
  have e := dot_downdate h a s b b
  have h2 : (quad S a + s)⁻¹ * (dot b (S.app a) * dot a (S.app b)) ≤ quad S b := by
    rw [symm_swap h a b, Rat.mul_comm, ← Rat.div_def, div_le_iff hg]; grind
  simp only [quad] at e h2 ⊢; grind

/-! ### The joint covariance of sensors `X` and targets `Y` -/

/-- The blocks of the covariance matrix of `(X, Y)`. -/
structure Joint (d k : Nat) where
  XX : Mat Rat d d
  XY : Mat Rat d k
  YY : Mat Rat k k

/-- A vector on the sensors followed by one on the targets. -/
def stack (a : Vec Rat d) (b : Vec Rat k) : Vec Rat (d + k) := fun i => Fin.addCases a b i

theorem stack_split (v : Vec Rat (d + k)) :
    v = stack (fun i => v (Fin.castAdd k i)) (fun j => v (Fin.natAdd d j)) := by
  funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [stack]

theorem sum_last : ∀ {n : Nat} (f : Fin (n + 1) → Rat),
    sum f = sum (fun i => f i.castSucc) + f (Fin.last n)
  | 0, f => by simp only [sum]; grind
  | n + 1, f => by
      have h1 : sum f = f 0 + sum fun i : Fin (n + 1) => f i.succ := rfl
      have h2 : sum (fun i : Fin (n + 1) => f i.castSucc) =
        f 0 + sum fun i : Fin n => f i.succ.castSucc := rfl
      rw [h1, h2, sum_last]
      show f 0 + (sum (fun i : Fin n => f i.castSucc.succ) + f (Fin.last n).succ) = _
      have h3 : sum (fun i : Fin n => f i.castSucc.succ) = sum fun i : Fin n => f i.succ.castSucc := rfl
      have h4 : f (Fin.last n).succ = f (Fin.last (n + 1)) := rfl
      rw [h3, h4]; grind

theorem sum_split : ∀ {k : Nat} (f : Fin (d + k) → Rat),
    sum f = sum (fun i => f (Fin.castAdd k i)) + sum fun j => f (Fin.natAdd d j)
  | 0, f => by
      have : sum (fun j : Fin 0 => f (Fin.natAdd d j)) = 0 := rfl
      rw [this]
      have : sum f = sum fun i : Fin d => f (Fin.castAdd 0 i) := rfl
      grind
  | k + 1, f => by
      have h1 := sum_last (n := d + k) f
      have h2 := sum_split (k := k) fun i => f i.castSucc
      have h3 := sum_last (n := k) fun j => f (Fin.natAdd d j)
      have h4 : sum (fun i : Fin d => f (Fin.castAdd k i).castSucc) =
        sum fun i : Fin d => f (Fin.castAdd (k + 1) i) := rfl
      have h5 : sum (fun j : Fin k => f (Fin.natAdd d j).castSucc) =
        sum fun j : Fin k => f (Fin.natAdd d j.castSucc) := rfl
      have h6 : f (Fin.last (d + k)) = f (Fin.natAdd d (Fin.last k)) := rfl
      rw [h1, h2, h3, h4, h5, h6]; grind

theorem dot_stack (a a' : Vec Rat d) (b b' : Vec Rat k) :
    dot (stack a b) (stack a' b') = dot a a' + dot b b' := by
  simp only [dot]; rw [sum_split]; simp [stack]

namespace Joint

/-- The whole covariance matrix of `(X, Y)`. -/
def full (J : Joint d k) : Mat Rat (d + k) (d + k) := fun i =>
  Fin.addCases (fun i => stack (J.XX i) (J.XY i)) (fun j => stack (J.XYᵀ j) (J.YY j)) i

/-- The covariance matrix is symmetric. -/
def Symm (J : Joint d k) : Prop := J.XXᵀ = J.XX ∧ J.YYᵀ = J.YY

theorem full_symm {J : Joint d k} (h : J.Symm) : J.fullᵀ = J.full := by
  apply Mat.ext; intro i j
  have hX := fun i j => congrFun (congrFun h.1 i) j
  have hY := fun i j => congrFun (congrFun h.2 i) j
  simp only [tr_apply] at hX hY
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [full, stack, tr_apply, hX, hY]

theorem full_app (J : Joint d k) (a : Vec Rat d) (b : Vec Rat k) : J.full.app (stack a b) =
    stack (fun i => J.XX.app a i + J.XY.app b i) fun j => J.XYᵀ.app a j + J.YY.app b j := by
  funext i
  show dot (J.full i) (stack a b) = _
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · have : J.full (Fin.castAdd k i) = stack (J.XX i) (J.XY i) := by simp [full]
    rw [this, dot_stack]; simp [stack, dot, app]
  · have : J.full (Fin.natAdd d j) = stack (J.XYᵀ j) (J.YY j) := by simp [full]
    rw [this, dot_stack]; simp [stack, dot, app]

theorem quad_full (J : Joint d k) (a : Vec Rat d) (b : Vec Rat k) :
    quad J.full (stack a b) = quad J.XX a + 2 * dot a (J.XY.app b) + quad J.YY b := by
  have h : dot b (J.XYᵀ.app a) = dot a (J.XY.app b) := by rw [dot_app, tr_tr, dot_comm]
  simp only [quad]; rw [full_app, dot_stack, dot_add, dot_add, h]; grind

/-- The part of the sensor covariance explained by `Y`. `W` is the inverse of `YY`. -/
def signal (J : Joint d k) (W : Mat Rat k k) : Mat Rat d d := J.XY * (W * J.XYᵀ)

/-- The covariance of `X` given `Y` (the Schur complement). -/
def cond (J : Joint d k) (W : Mat Rat k k) : Mat Rat d d := J.XX - J.signal W

/-- Condition all blocks on the observation `aᵀ X + noise`. -/
def observe (J : Joint d k) (a : Vec Rat d) (s : Rat) : Joint d k where
  XX := downdate J.XX a s
  XY := J.XY - scale (quad J.XX a + s)⁻¹ (outer (J.XX.app a) (J.XYᵀ.app a))
  YY := J.YY - scale (quad J.XX a + s)⁻¹ (outer (J.XYᵀ.app a) (J.XYᵀ.app a))

theorem app_zero {m n : Nat} (A : Mat Rat m n) (i) : A.app (fun _ => 0) i = 0 :=
  sum_eq_zero fun _ => by grind

/-- `observe` is conditioning of the whole matrix with the probe `(a, 0)`. -/
theorem full_observe (J : Joint d k) (a : Vec Rat d) (s : Rat) :
    (J.observe a s).full = downdate J.full (stack a fun _ => 0) s := by
  have hv : J.full.app (stack a fun _ => 0) = stack (J.XX.app a) (J.XYᵀ.app a) := by
    rw [full_app]
    congr 1 <;> funext i <;> rw [app_zero] <;> grind
  have hq : quad J.full (stack a fun _ => 0) = quad J.XX a := by
    simp only [quad]; rw [hv, dot_stack]
    have : dot (fun _ : Fin k => (0 : Rat)) (J.XYᵀ.app a) = 0 := sum_eq_zero fun _ => by grind
    rw [this]; grind
  apply Mat.ext; intro i j
  simp only [downdate, hv, hq]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [full, stack, observe, downdate, tr_apply] <;> grind

theorem observe_symm {J : Joint d k} (h : J.Symm) (a s) : (J.observe a s).Symm := by
  refine ⟨downdate_symm h.1 a s, ?_⟩
  apply Mat.ext; intro i j
  have := congrFun (congrFun h.2 i) j
  simp only [tr_apply] at this
  simp only [observe, tr_apply, sub_apply, scale_apply, outer_apply, this]; grind

theorem observe_psd {J : Joint d k} (h : J.Symm) (hp : PSD J.full) (a) {s : Rat} (hs : 0 < s) :
    PSD (J.observe a s).full := by
  rw [full_observe]; exact downdate_psd (full_symm h) hp _ hs

theorem psd_XX {J : Joint d k} (hp : PSD J.full) : PSD J.XX := by
  intro a
  have := hp (stack a fun _ => 0)
  rw [quad_full] at this
  have h1 : dot a (J.XY.app fun _ => 0) = 0 := sum_eq_zero fun i => by rw [app_zero]; grind
  have h2 : quad J.YY (fun _ => 0) = 0 := sum_eq_zero fun i => by grind
  grind

theorem quad_signal (J : Joint d k) (W : Mat Rat k k) (a : Vec Rat d) :
    quad (J.signal W) a = quad W (J.XYᵀ.app a) := by
  simp only [quad, signal]; rw [app_mul, app_mul, dot_app]

/-- The conditional covariance is positive semidefinite. -/
theorem psd_cond {J : Joint d k} (hp : PSD J.full) {W : Mat Rat k k} (hW : IsInv J.YY W) :
    PSD (J.cond W) := by
  intro a
  have h := hp (stack a fun j => (-1) * W.app (J.XYᵀ.app a) j)
  have e {m : Nat} (A : Mat Rat m k) (v : Vec Rat k) :
      A.app (fun j => (-1) * v j) = fun i => (-1) * A.app v i := by
    funext i; simp only [app]; rw [← sum_mul_left]; exact sum_congr fun _ => by grind
  have h1 : J.YY.app (W.app (J.XYᵀ.app a)) = J.XYᵀ.app a := by
    rw [← app_mul, hW.right]; funext i
    exact congrFun (congrFun (Mat.one_mul fun i (_ : Fin 1) => J.XYᵀ.app a i) i) 0
  rw [quad_full, e, dot_smul] at h
  have h2 : quad J.YY (fun j => (-1) * W.app (J.XYᵀ.app a) j) = quad (J.signal W) a := by
    rw [quad, e, h1, dot_smul, dot_comm, dot_smul, quad_signal, quad]; grind
  have h3 : dot a (J.XY.app (W.app (J.XYᵀ.app a))) = quad (J.signal W) a := by
    rw [quad_signal, quad, dot_app]
  rw [h2, h3] at h
  rw [cond, quad_sub]; grind

end Joint

/-! ### One observation -/

section Step

variable {J : Joint d k} {W : Mat Rat k k} {a : Vec Rat d} {s : Rat}

/-- The predicted variance of the observation, with `Y` unknown and with `Y` known. -/
theorem variance_split (J : Joint d k) (W : Mat Rat k k) (a : Vec Rat d) (s : Rat) :
    quad J.XX a + s = (quad (J.cond W) a + s) + quad W (J.XYᵀ.app a) := by
  rw [Joint.cond, quad_sub, Joint.quad_signal]; grind

/-- Inverse of the target covariance after the observation. -/
def nextInv (J : Joint d k) (W : Mat Rat k k) (a : Vec Rat d) (s : Rat) : Mat Rat k k :=
  W + scale (quad (J.cond W) a + s)⁻¹ (outer (W.app (J.XYᵀ.app a)) (W.app (J.XYᵀ.app a)))

theorem app_inv (hW : IsInv J.YY W) (u : Vec Rat k) : J.YY.app (W.app u) = u := by
  rw [← app_mul, hW.right]; funext i
  exact congrFun (congrFun (Mat.one_mul fun i (_ : Fin 1) => u i) i) 0

theorem observe_isInv (hJ : J.Symm) (hW : IsInv J.YY W) (hg : quad J.XX a + s ≠ 0)
    (hh : quad (J.cond W) a + s ≠ 0) : IsInv (J.observe a s).YY (nextInv J W a s) := by
  have hWs := hW.symmetric hJ.2
  have hv := variance_split J W a s
  have hr : (J.observe a s).YY * nextInv J W a s = 1 := by
    have e1 : J.YY * outer (W.app (J.XYᵀ.app a)) (W.app (J.XYᵀ.app a)) =
        outer (J.XYᵀ.app a) (W.app (J.XYᵀ.app a)) := by rw [mul_outer, app_inv hW]
    have e2 : outer (J.XYᵀ.app a) (J.XYᵀ.app a) * W = outer (J.XYᵀ.app a) (W.app (J.XYᵀ.app a)) := by
      rw [outer_mul, hWs]
    have e3 : outer (J.XYᵀ.app a) (J.XYᵀ.app a) * outer (W.app (J.XYᵀ.app a)) (W.app (J.XYᵀ.app a)) =
        scale (quad W (J.XYᵀ.app a)) (outer (J.XYᵀ.app a) (W.app (J.XYᵀ.app a))) := by
      rw [mul_outer]; apply Mat.ext; intro i j
      simp only [outer_apply, scale_apply, app_outer, quad]; grind
    simp only [Joint.observe, nextInv]
    rw [Mat.sub_mul, Mat.mul_add, Mat.mul_add, hW.right, mul_scale, e1, scale_mul, e2, scale_mul,
      mul_scale, e3]
    apply Mat.ext; intro i j
    simp only [sub_apply, add_apply, scale_apply]
    grind
  have hsym : (nextInv J W a s)ᵀ = nextInv J W a s := by
    apply Mat.ext; intro i j
    have := congrFun (congrFun hWs i) j
    simp only [tr_apply] at this
    simp only [nextInv, tr_apply, add_apply, scale_apply, outer_apply, this]; grind
  refine ⟨hr, ?_⟩
  have := congrArg Mat.tr hr
  rwa [tr_mul, tr_one, (Joint.observe_symm hJ a s).2, hsym] at this

/-- **Conditioning on `Y` and conditioning on the observation commute.** The two covariance matrices
`XX` and `cond` can be updated separately, each with its own rank one correction. -/
theorem schur_downdate_comm (hJ : J.Symm) (hW : IsInv J.YY W) (hg : quad J.XX a + s ≠ 0)
    (hh : quad (J.cond W) a + s ≠ 0) {W' : Mat Rat k k} (hW' : IsInv (J.observe a s).YY W') :
    (J.observe a s).cond W' = downdate (J.cond W) a s := by
  rw [hW'.unique (observe_isInv hJ hW hg hh)]
  have hWs := hW.symmetric hJ.2
  have hv := variance_split J W a s
  let u := J.XYᵀ.app a
  let r : Vec Rat d := J.XY.app (W.app u)
  -- first factor times the new inverse
  have e1 : (J.observe a s).XY * nextInv J W a s = J.XY * W +
      scale (quad (J.cond W) a + s)⁻¹ (outer (fun i => r i - J.XX.app a i) (W.app u)) := by
    have a1 : J.XY * outer (W.app u) (W.app u) = outer r (W.app u) := by rw [mul_outer]
    have a2 : outer (J.XX.app a) u * W = outer (J.XX.app a) (W.app u) := by rw [outer_mul, hWs]
    have a3 : outer (J.XX.app a) u * outer (W.app u) (W.app u) =
        scale (quad W u) (outer (J.XX.app a) (W.app u)) := by
      rw [mul_outer]; apply Mat.ext; intro i j
      simp only [outer_apply, scale_apply, app_outer, quad]; grind
    simp only [Joint.observe, nextInv]
    rw [Mat.sub_mul, Mat.mul_add, Mat.mul_add, mul_scale, a1, scale_mul, a2, scale_mul, mul_scale, a3]
    apply Mat.ext; intro i j
    simp only [sub_apply, add_apply, scale_apply, outer_apply]
    change quad J.XX a + s = quad (J.cond W) a + s + quad W u at hv
    grind
  have b0 : J.XY * W * J.XYᵀ = J.signal W := by rw [Mat.mul_assoc]; rfl
  have b1 : (J.observe a s).XYᵀ =
      J.XYᵀ - scale (quad J.XX a + s)⁻¹ (outer u (J.XX.app a)) := by
    apply Mat.ext; intro i j
    simp only [Joint.observe, tr_apply, sub_apply, scale_apply, outer_apply, u]; grind
  have b2 : J.XY * W * outer u (J.XX.app a) = outer r (J.XX.app a) := by rw [mul_outer, app_mul]
  have b3 (z : Vec Rat d) : outer z (W.app u) * J.XYᵀ = outer z r := by rw [outer_mul, tr_tr]
  have b4 (z : Vec Rat d) : outer z (W.app u) * outer u (J.XX.app a) =
      scale (quad W u) (outer z (J.XX.app a)) := by
    rw [mul_outer]; apply Mat.ext; intro i j
    simp only [outer_apply, scale_apply, app_outer, quad]; rw [dot_comm (W.app u) u]; grind
  have hc : (J.cond W).app a = fun i => J.XX.app a i - r i := by
    funext i; simp only [Joint.cond, Joint.signal]; rw [app_sub_mat, app_mul, app_mul]
  simp only [Joint.cond, Joint.signal] at hc ⊢
  rw [← Mat.mul_assoc, e1, b1, Mat.mul_sub, Mat.add_mul, b0, mul_scale, Mat.add_mul, b2, scale_mul, b3,
    scale_mul, b4]
  apply Mat.ext; intro i j
  simp only [downdate, hc, Joint.observe, sub_apply, add_apply, scale_apply, outer_apply]
  simp only [Joint.cond, Joint.signal] at hv hh
  change quad J.XX a + s = quad (J.XX - J.XY * (W * J.XYᵀ)) a + s + quad W u at hv
  simp only [Joint.signal]
  rw [show J.XX - J.XY * (W * J.XYᵀ) = J.cond W from rfl] at hv hh ⊢
  grind

/-- One observation divides the target determinant by `1 + S`. -/
theorem det_observe (hW : IsInv J.YY W) (hg : quad J.XX a + s ≠ 0) :
    det (J.observe a s).YY * (quad J.XX a + s) = det J.YY * (quad (J.cond W) a + s) := by
  have e : (J.observe a s).YY =
      J.YY + outer (fun i => (-(quad J.XX a + s)⁻¹) * J.XYᵀ.app a i) (J.XYᵀ.app a) := by
    apply Mat.ext; intro i j
    simp only [Joint.observe, sub_apply, add_apply, scale_apply, outer_apply]; grind
  have h1 : W.app (fun i => (-(quad J.XX a + s)⁻¹) * J.XYᵀ.app a i) =
      fun i => (-(quad J.XX a + s)⁻¹) * W.app (J.XYᵀ.app a) i := by
    funext i; simp only [app]; rw [← sum_mul_left]; exact sum_congr fun _ => by grind
  have hv := variance_split J W a s
  rw [e, det_add_outer hW, h1, dot_smul]
  simp only [quad] at hv hg ⊢; grind

end Step

/-! ### Any number of observations -/

section Run

/-- The part of a list after its first entry. -/
def rest {α : Type} {T : Nat} (f : Fin (T + 1) → α) : Fin T → α := fun i => f i.succ

/-- Condition on `T` observations in turn. -/
def Joint.run : {T : Nat} → Joint d k → (Fin T → Vec Rat d) → (Fin T → Rat) → Joint d k
  | 0, J, _, _ => J
  | _ + 1, J, A, s => (J.observe (A 0) (s 0)).run (rest A) (rest s)

/-- Apply `T` rank one corrections to a single covariance matrix. -/
def downdates : {T : Nat} → Mat Rat d d → (Fin T → Vec Rat d) → (Fin T → Rat) → Mat Rat d d
  | 0, S, _, _ => S
  | _ + 1, S, A, s => downdates (downdate S (A 0) (s 0)) (rest A) (rest s)

/-- Signal to noise ratio `S` of the raw observation `aᵀ X + noise`, from `P = XX` and `Q = cond`. -/
def snr (P Q : Mat Rat d d) (a : Vec Rat d) (s : Rat) : Rat := quad (P - Q) a / (quad Q a + s)

/-- The product of `1 + S` over the observations. Only `P` and `Q` are updated. -/
def gains : {T : Nat} → Mat Rat d d → Mat Rat d d → (Fin T → Vec Rat d) → (Fin T → Rat) → Rat
  | 0, _, _, _, _ => 1
  | _ + 1, P, Q, A, s => (1 + snr P Q (A 0) (s 0)) *
      gains (downdate P (A 0) (s 0)) (downdate Q (A 0) (s 0)) (rest A) (rest s)

/-- **Chain rule.** After any number of observations with positive noise, the two separately updated
matrices are the blocks of the jointly updated model, and the product of the factors `1 + S` times the
final target determinant is the initial one. -/
theorem chain_rule : ∀ {T : Nat} {J : Joint d k} {W : Mat Rat k k} (_ : J.Symm) (_ : PSD J.full)
    (_ : IsInv J.YY W) (A : Fin T → Vec Rat d) (s : Fin T → Rat) (_ : ∀ t, 0 < s t),
    (J.run A s).XX = downdates J.XX A s ∧
    (∃ W', IsInv (J.run A s).YY W' ∧ (J.run A s).cond W' = downdates (J.cond W) A s) ∧
    gains J.XX (J.cond W) A s * det (J.run A s).YY = det J.YY
  | 0, J, W, _, _, hW, _, _, _ => by
      refine ⟨rfl, ⟨W, hW, rfl⟩, ?_⟩
      show 1 * det J.YY = det J.YY; grind
  | T + 1, J, W, hJ, hp, hW, A, s, hs => by
      have h0 := hs 0
      have h1 := Joint.psd_XX hp (A 0)
      have h2 := Joint.psd_cond hp hW (A 0)
      have hg : quad J.XX (A 0) + s 0 ≠ 0 := by grind
      have hh : quad (J.cond W) (A 0) + s 0 ≠ 0 := by grind
      have hW' := observe_isInv hJ hW hg hh
      have hc := schur_downdate_comm hJ hW hg hh hW'
      have ih := chain_rule (Joint.observe_symm hJ (A 0) (s 0)) (Joint.observe_psd hJ hp (A 0) h0) hW'
        (rest A) (rest s) fun t => hs t.succ
      rw [hc] at ih
      refine ⟨ih.1, ih.2.1, ?_⟩
      have hd := det_observe (a := A 0) (s := s 0) hW hg
      have h3 := ih.2.2
      show (1 + snr J.XX (J.cond W) (A 0) (s 0)) *
        gains (J.observe (A 0) (s 0)).XX (downdate (J.cond W) (A 0) (s 0)) (rest A) (rest s) *
        det ((J.observe (A 0) (s 0)).run (rest A) (rest s)).YY = _
      rw [Rat.mul_assoc, h3, snr, quad_sub]
      grind

/-- The product of `1 + S` as a ratio of target determinants. -/
theorem gains_eq_det_ratio {T : Nat} {J : Joint d k} {W : Mat Rat k k} (hJ : J.Symm) (hp : PSD J.full)
    (hW : IsInv J.YY W) (A : Fin T → Vec Rat d) (s : Fin T → Rat) (hs : ∀ t, 0 < s t) :
    gains J.XX (J.cond W) A s = det J.YY / det (J.run A s).YY := by
  obtain ⟨_, ⟨W', h', _⟩, h⟩ := chain_rule hJ hp hW A s hs
  have := h'.det_mul_det
  have hne : det (J.run A s).YY ≠ 0 := by intro e; rw [e] at this; grind
  rw [← h]; grind

/-- Covariance matrix of all `T` observations taken at once. -/
def batch {T : Nat} (S : Mat Rat d d) (A : Fin T → Vec Rat d) (s : Fin T → Rat) : Mat Rat T T :=
  fun i j => dot (A i) (S.app (A j)) + if i = j then s i else 0

/-- Its determinant is positive and splits into the predicted variances of the single steps. -/
theorem det_batch_succ {T : Nat} {S : Mat Rat d d} (hS : Sᵀ = S) (hp : PSD S)
    (A : Fin (T + 1) → Vec Rat d) (s : Fin (T + 1) → Rat) (hs : ∀ t, 0 < s t) :
    det (batch S A s) =
      (quad S (A 0) + s 0) * det (batch (downdate S (A 0) (s 0)) (rest A) (rest s)) := by
  have hg : quad S (A 0) + s 0 ≠ 0 := by have := hp (A 0); have := hs 0; grind
  have e0 : batch S A s 0 0 = quad S (A 0) + s 0 := by simp [batch, quad]
  rw [border_ext (batch S A s), e0, det_pivot hg]
  congr 2
  apply Mat.ext; intro i j
  have h1 : ¬ i.succ = 0 := Fin.succ_ne_zero i
  have h2 : ¬ 0 = j.succ := (Fin.succ_ne_zero j).symm
  simp only [sub_apply, scale_apply, outer_apply, batch, rest, Fin.succ_inj, h1, h2, ite_false]
  rw [dot_downdate hS]; grind

theorem det_batch_pos : ∀ {T : Nat} {S : Mat Rat d d} (_ : Sᵀ = S) (_ : PSD S)
    (A : Fin T → Vec Rat d) (s : Fin T → Rat) (_ : ∀ t, 0 < s t), 0 < det (batch S A s)
  | 0, _, _, _, _, _, _ => by show (0 : Rat) < 1; decide
  | T + 1, S, hS, hp, A, s, hs => by
      rw [det_batch_succ hS hp A s hs]
      have h1 := hp (A 0)
      have h2 := hs 0
      exact Rat.mul_pos (by grind) (det_batch_pos (downdate_symm hS _ _) (downdate_psd hS hp _ h2) _ _
        fun t => hs t.succ)

/-- **Batch form.** The product of the `T` factors is a ratio of two `T` by `T` determinants built from
the covariance matrices before any observation. -/
theorem gains_eq_batch_ratio : ∀ {T : Nat} {P Q : Mat Rat d d} (_ : Pᵀ = P) (_ : PSD P) (_ : Qᵀ = Q)
    (_ : PSD Q) (A : Fin T → Vec Rat d) (s : Fin T → Rat) (_ : ∀ t, 0 < s t),
    gains P Q A s = det (batch P A s) / det (batch Q A s)
  | 0, _, _, _, _, _, _, _, _, _ => by show (1 : Rat) = 1 / 1; decide +kernel
  | T + 1, P, Q, hP, hp, hQ, hq, A, s, hs => by
      have h0 := hs 0
      have ih := gains_eq_batch_ratio (downdate_symm hP (A 0) (s 0)) (downdate_psd hP hp (A 0) h0)
        (downdate_symm hQ (A 0) (s 0)) (downdate_psd hQ hq (A 0) h0) (rest A) (rest s) fun t => hs t.succ
      have h1 := det_batch_pos (downdate_symm hQ (A 0) (s 0)) (downdate_psd hQ hq (A 0) h0) (rest A)
        (rest s) fun t => hs t.succ
      have h2 := hq (A 0)
      rw [det_batch_succ hP hp A s hs, det_batch_succ hQ hq A s hs]
      show (1 + snr P Q (A 0) (s 0)) * gains _ _ (rest A) (rest s) = _
      rw [ih, snr, quad_sub]
      have h3 : quad Q (A 0) + s 0 ≠ 0 := by grind
      grind

end Run

end ExactObstructions.SchurEig

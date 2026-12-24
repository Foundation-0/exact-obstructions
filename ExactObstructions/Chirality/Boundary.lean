import ExactObstructions.Chirality.GoldenField

namespace ExactObstructions.Chirality

open Lean.Grind ExactMatrix ExactMatrix.Mat

/-- Install the field operations locally, so division on ordinary finite indices
keeps its usual meaning outside these proofs. -/
@[instance_reducible] def residueField {p : Nat} [NeZero p] (f : Fin p → Fin p)
    (h0 : f 0 = 0) (h1 : f 1 = 1) (hn : (0 : Fin p) ≠ 1)
    (hi : ∀ a, f (f a) = a) (hc : ∀ a, a ≠ 0 → a * f a = 1) : Field (Fin p) where
  toInv := ⟨f⟩
  toDiv := ⟨fun x y => x * f y⟩
  zpow := ⟨fun x z => match z with
    | .ofNat n => x ^ n
    | .negSucc n => f (x ^ (n+1))⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := hn
  inv_zero := h0
  mul_inv_cancel := hc _
  zpow_zero x := Fin.pow_zero x
  zpow_succ x n := Fin.pow_succ x n
  zpow_neg x z := by
    match z with
    | .ofNat 0 => change x ^ (0 : Nat) = f (x ^ (0 : Nat)); rw [Fin.pow_zero, h1]
    | .ofNat (n+1) => rfl
    | .negSucc n => exact (hi _).symm

local instance : Field (Fin 2) := residueField id rfl rfl (by decide) (by decide) (by decide)
local instance : Field (Fin 3) := residueField id rfl rfl (by decide) (by decide) (by decide)
local instance : Field (Fin 5) :=
  residueField (ofValues 0 1 3 2 4) rfl rfl (by decide) (by decide) (by decide)

theorem gf3_survives (φ : Rep (Fin 3) 5 4) (hc : φ fiveCycle ≠ 1) :
    det (φ fourCycle) = 2 ∧ (2 : Fin 3) = -1 ∧ det (φ fourCycle) ≠ 1 := by
  rcases s5_dim_four_dichotomy (by decide) (by decide) φ with h | h
  · exact absurd (h _ fiveCycle_even) hc
  · rw [h, sgn, ite_eq_right fourCycle_odd]; decide

theorem gf3_standard : det (stdRep (Fin 3) fourCycle) = 2 :=
  (gf3_survives _ (fun e => absurd
    (congrArg (fun p : Perm 5 => p 0) ((intFrame (Fin 3)).kernel fiveCycle e)) (by decide))).1

theorem gf2_breaks : ∃ φ : Rep (Fin 2) 5 4, (∀ g, det (φ g) = 1) ∧
    ∀ a b, φ a = φ b → a = b := by
  refine ⟨stdRep (Fin 2), fun g => ?_, fun _ _ => (intFrame _).injective⟩
  rw [det_of_parity, show det (stdRep (Fin 2) (nbr 0)) = 1 by decide +kernel]
  simp

/-- In the integer basis the same determinant controls reduction and isometry. -/
def form (K : Type) [CommRing K] : Mat K 4 4 := fun i j => if i = j then 2 else 1

theorem det_form (K : Type) [CommRing K] : det (form K) = 5 := by
  rw [det_four]; simp [form]; grind

theorem isometry_needs_root {K : Type} [Field K] (P : Mat K 4 4) {c : K} (hc : c ≠ 0)
    (h : Pᵀ * (form K * P) = scale c 1) : ∃ s : K, s * s = 5 := by
  have ht : det Pᵀ = det P := by rw [det_four, det_four]; simp only [tr_apply]; grind
  have e := congrArg det h
  rw [det_mul, det_mul, ht, det_form, det_scale_one] at e
  refine ⟨5 * det P / (c*c), ?_⟩
  grind

theorem no_rational_isometry (P : Mat Rat 4 4) {c : Rat} (hc : c ≠ 0) :
    Pᵀ * (form Rat * P) ≠ scale c 1 := by
  intro h
  obtain ⟨s, hs⟩ := isometry_needs_root P hc h
  exact rat_no_square_five s hs

/-- In characteristic zero the determinant condition is also sufficient. -/
theorem isometry_iff {K : Type} [Field K] [IsCharP K 0] :
    (∃ P : Mat K 4 4, Pᵀ * (form K * P) = 1) ↔ ∃ s : K, s * s = 5 := by
  constructor
  · rintro ⟨P, h⟩
    apply isometry_needs_root P (c := 1) (by grind)
    rw [h]; apply Mat.ext; intro i j; rw [scale_apply]; grind
  · rintro ⟨s, hs⟩
    let P := intL K * orthoB s
    have he : intB K * P = orthoB s := by
      unfold P
      rw [← Mat.mul_assoc]
      apply Mat.ext; intro i j
      rw [mul_apply]
      simp only [(intFrame K).right]
      rw [sum_congr (g := fun q => (1 : Mat K 5 5) i q * orthoB s q j -
        (if i = 4 then 1 else 0) * orthoB s q j) fun q => by grind, sum_sub, sum_mul_left,
        (orthoFrame hs).column]
      have := congrFun (congrFun (Mat.one_mul (orthoB s)) i) j
      rw [mul_apply] at this
      grind
    refine ⟨P, ?_⟩
    unfold form
    rw [← intB_gram, Mat.mul_assoc, he, ← Mat.mul_assoc, ← tr_mul, he, (orthoFrame hs).left]

/-- Two three-cycles on the first four letters identify the diagonal and
off-diagonal entries separately. Moving the fifth letter fixes their ratio. -/
theorem invariant_form {K : Type} [Field K] (G : Mat K 4 4)
    (h : ∀ g, Even g → (stdRep K g)ᵀ * (G * stdRep K g) = G) :
    G = scale (G 0 1) (form K) := by
  have e (g : Perm 5) (i j : Fin 4) : stdRep K g i j =
      (if i.castSucc = g j.castSucc then 1 else 0) - (if i.castSucc = g 4 then 1 else 0) := by
    change (intL K * (permMat K g * intB K)) i j = _
    rw [mul_apply, sum_congr (g := fun q => if q = i.castSucc then
      (permMat K g * intB K) q j else 0) fun q => by unfold intL; split <;> split <;> grind,
      sum_pick, mul_apply]
    have hj : j.castSucc ≠ 4 := (show ∀ j : Fin 4, j.castSucc ≠ 4 by decide) j
    rw [sum_congr (g := fun q => (if q = j.castSucc then permMat K g i.castSucc q else 0) -
        (if q = 4 then permMat K g i.castSucc q else 0)) fun q => by
          unfold intB; split <;> split <;> grind, sum_sub, sum_pick, sum_pick]
    rfl
  have a := h (nbr 0 * nbr 1) (by decide)
  have b := h (nbr 1 * nbr 2) (by decide)
  have c := h (nbr 2 * nbr 3) (by decide)
  have a00 := congrFun (congrFun a 0) 0
  have a01 := congrFun (congrFun a 0) 1
  have a02 := congrFun (congrFun a 0) 2
  have a03 := congrFun (congrFun a 0) 3
  have a10 := congrFun (congrFun a 1) 0
  have a11 := congrFun (congrFun a 1) 1
  have a12 := congrFun (congrFun a 1) 2
  have a13 := congrFun (congrFun a 1) 3
  have a30 := congrFun (congrFun a 3) 0
  have a31 := congrFun (congrFun a 3) 1
  have b01 := congrFun (congrFun b 0) 1
  have b02 := congrFun (congrFun b 0) 2
  have b20 := congrFun (congrFun b 2) 0
  have b22 := congrFun (congrFun b 2) 2
  have c00 := congrFun (congrFun c 0) 0
  clear h a b c
  simp [mul_apply, tr_apply, sum, e, nbr, nbrFun] at *
  apply Mat.ext; intro i j
  match i with
  | 0 | 1 | 2 | 3 => match j with
    | 0 | 1 | 2 | 3 => simp [scale_apply, form] <;> grind

/-- If the standard even action preserves the Euclidean metric in coordinates T,
its pullback is an invariant form. Thus the square root is necessary in any such
coordinates. The converse construction is given by orthoFrame and s5_in_o4. -/
theorem rotation_needs_root {K : Type} [Field K] (T : Mat K 4 4) (ht : det T ≠ 0)
    (h : ∀ g, Even g → (T * stdRep K g)ᵀ * (T * stdRep K g) = Tᵀ * T) :
    ∃ s : K, s * s = 5 := by
  have hf := invariant_form (Tᵀ * T) fun g hg => by
    rw [Mat.mul_assoc Tᵀ, ← Mat.mul_assoc, ← tr_mul, h g hg]
  have e := congrArg det hf
  have et : det Tᵀ = det T := by rw [det_four, det_four]; simp only [tr_apply]; grind
  rw [det_mul, et, det_scale, det_form] at e
  let c := (Tᵀ * T) 0 1
  change det T * det T = c ^ 4 * 5 at e
  have hc : c ≠ 0 := by grind
  exact ⟨det T / (c*c), by grind⟩

namespace ModFive

/-- In the basis eⱼ - e₄ the radical consists exactly of the constant vectors. -/
theorem radical (v : Vec (Fin 5) 4) :
    (∀ i, (form (Fin 5)).app v i = 0) ↔ ∀ i, v i = v 0 := by
  constructor
  · intro h i
    have h0 := h 0
    have hi := h i
    match i with
    | 0 | 1 | 2 | 3 => simp [app, form, sum] at h0 hi ⊢ <;> grind
  · intro h i
    match i with
    | 0 | 1 | 2 | 3 => simp [app, form, sum, h] <;> grind

/-- Images of eⱼ - e₄ after quotienting by the radical. -/
def point (j : Fin 5) (i : Fin 3) : Fin 5 :=
  if j.val = i.val then 1 else if j = 3 then -1 else 0

def action (g : Perm 5) : Mat (Fin 5) 3 3 := fun i j =>
  point (g j.castSucc.castSucc) i - point (g 4) i

theorem point_sum (g : Perm 5) (i : Fin 3) :
    point (g 0) i + point (g 1) i + point (g 2) i + point (g 3) i + point (g 4) i = 0 := by
  have hd : distinct g = true := by
    simp only [distinct, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    intro a _ b _
    by_cases h : a = b
    · exact .inl h
    · exact .inr fun e => h (g.injective e)
  have e : ∀ a b c d e : Fin 5, distinct (ofValues a b c d e) = true → ∀ i : Fin 3,
      point a i + point b i + point c i + point d i + point e i = 0 := by decide +kernel
  exact e _ _ _ _ _ (by rw [ofValues_eq]; exact hd) i

theorem acts (g : Perm 5) (a : Fin 5) (i : Fin 3) :
    (action g).app (point a) i = point (g a) i - point (g 4) i := by
  have h := point_sum g i
  change action g i 0 * point a 0 + (action g i 1 * point a 1 +
    (action g i 2 * point a 2 + 0)) = _
  have e : ∀ j : Fin 3, action g i j = point (g j.castSucc.castSucc) i - point (g 4) i := fun _ => rfl
  rw [e, e, e]
  change (point (g 0) i - point (g 4) i) * point a 0 +
    ((point (g 1) i - point (g 4) i) * point a 1 + ((point (g 2) i - point (g 4) i) * point a 2 + 0)) = _
  match a with
  | 0 | 1 | 2 | 3 | 4 => simp [point] at h ⊢ <;> grind

def quotientRep : Rep (Fin 5) 5 3 where
  toFun := action
  map_one := by apply Mat.ext; decide +kernel
  map_mul g h := by
    apply Mat.ext; intro i j
    rw [mul_apply]
    change _ = sum fun k => action g i k *
      (point (h j.castSucc.castSucc) k - point (h 4) k)
    rw [sum_congr (g := fun k => action g i k * point (h j.castSucc.castSucc) k -
        action g i k * point (h 4) k) fun k => by grind, sum_sub]
    change _ = (action g).app (point (h j.castSucc.castSucc)) i - (action g).app (point (h 4)) i
    rw [acts, acts]
    simp only [action, Perm.mul_apply]; grind

theorem quotient_det (g : Perm 5) : det (quotientRep g) = sgn (Fin 5) g := by
  rw [det_of_parity, show det (quotientRep (nbr 0)) = -1 by decide +kernel]; rfl

theorem quotient_faithful (g h : Perm 5) (e : quotientRep g = quotientRep h) : g = h := by
  have unique : ∀ a b c d : Fin 5, a ≠ b →
      (∀ i, point a i - point b i = point c i - point d i) → a = c ∧ b = d := by decide +kernel
  have key (j : Fin 3) : g j.castSucc.castSucc = h j.castSucc.castSucc ∧ g 4 = h 4 :=
    unique _ _ _ _ (fun he => (show ∀ j : Fin 3, j.castSucc.castSucc ≠ 4 by decide) j
      (g.injective he)) fun i => congrFun (congrFun e i) j
  have a : g 0 = h 0 := (key 0).1
  have b : g 1 = h 1 := (key 1).1
  have c : g 2 = h 2 := (key 2).1
  have d := (key 0).2
  apply Perm.ext; intro j
  match j with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 4 => exact d
  | 3 =>
    have t := h.right_inv (g 3)
    generalize h.invFun (g 3) = k at t
    match k with
    | 3 => exact t.symm
    | 0 | 1 | 2 | 4 =>
      first | rw [← a] at t | rw [← b] at t | rw [← c] at t | rw [← d] at t
      have := g.injective t; contradiction

theorem unipotent :
    let N := quotientRep fiveCycle - 1
    (∀ i j, (N * (N * N)) i j = 0) ∧ (∃ i j, (N * N) i j ≠ 0) := by decide +kernel

/-- The sign line cancels the sign of the quotient determinant. -/
def lifted : Rep (Fin 5) 5 4 where
  toFun g := border (sgn (Fin 5) g) (fun _ => 0) (fun _ => 0) (quotientRep g)
  map_one := by apply Mat.ext; decide +kernel
  map_mul g h := by
    rw [sgn_mul, quotientRep.map_mul]
    apply Mat.ext; intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [border, mul_apply, sum, Fin.cases_zero, Fin.cases_succ] <;> grind

theorem gf5_breaks : (∀ g, det (lifted g) = 1) ∧ ∀ a b, lifted a = lifted b → a = b := by
  refine ⟨fun g => ?_, fun a b e => quotient_faithful _ _ ?_⟩
  · unfold lifted; simp only [det_border_upper, quotient_det, sgn_sq]
  · apply Mat.ext; intro i j
    exact congrFun (congrFun e i.succ) j.succ

end ModFive
end ExactObstructions.Chirality

import ExactObstructions.Chirality.Obstruction

/-!
Explicit faithful representations. In four dimensions the determinant is the sign, so `A₅` consists of
rotations and `S₅` does not. One more dimension removes the obstruction.
-/

namespace ExactObstructions.Chirality

open Lean.Grind ExactMatrix ExactMatrix.Mat

section Ring

variable {K : Type} [CommRing K] {n : Nat}

/-- The permutation matrix that sends the basis vector `j` to `g j`. -/
def permMat (K : Type) [CommRing K] {n : Nat} (g : Perm n) : Mat K n n := fun i j => if i = g j then 1 else 0

theorem permMat_mul (g h : Perm n) : permMat K (g * h) = permMat K g * permMat K h := by
  apply Mat.ext; intro i j
  simp only [permMat, Mat.mul_apply, Perm.mul_apply]
  rw [← sum_pick (h j) fun q => if i = g q then (1 : K) else 0]
  exact sum_congr fun q => by split <;> split <;> grind

theorem permMat_one : permMat K (1 : Perm n) = 1 := rfl

/-- The natural representation by permutation matrices. -/
def permRep (K : Type) [CommRing K] (n : Nat) : Rep K n n := ⟨permMat K, permMat_one, permMat_mul⟩

theorem permMat_orthogonal (g : Perm n) : (permMat K g)ᵀ * permMat K g = 1 := by
  apply Mat.ext; intro i j
  simp only [permMat, Mat.mul_apply, tr_apply, Mat.one_apply]
  rw [sum_congr (g := fun q => if q = g j then (if i = j then 1 else 0 : K) else 0) fun q => ?_,
    sum_pick (g j) fun _ => (if i = j then 1 else 0 : K)]
  by_cases hq : q = g j
  · by_cases hij : i = j
    · simp only [hq, hij, ite_true]; grind
    · have : ¬ g j = g i := fun e => hij (g.injective e).symm
      simp only [hq, hij, this, ite_true, ite_false]; grind
  · simp only [hq, ite_false]; grind

/-- Every column of a permutation matrix sums to one. -/
theorem permMat_column (g : Perm n) (j : Fin n) : sum (fun i => permMat K g i j) = 1 := by
  have := sum_pick (g j) fun _ => (1 : K)
  simpa only [permMat] using this

/-- The determinant of a permutation matrix of size five is the sign. -/
theorem det_permMat (g : Perm 5) : det (permMat K g) = sgn K g := by
  have h0 : det (permMat K (nbr 0)) = -1 := by
    have h := (det_alternating (K := K) (n := 5)).swap 1 (i := 0) (j := 1) (by decide)
      ((1 : Mat K 5 5) 0) ((1 : Mat K 5 5) 1)
    rw [setRow_self, setRow_self, det_one] at h
    have : permMat K (nbr 0) = setRow (setRow 1 0 ((1 : Mat K 5 5) 1)) 1 ((1 : Mat K 5 5) 0) := by
      apply Mat.ext; intro i j
      have key : ∀ i j : Fin 5, (i = nbr 0 j) =
          (if i = 1 then (0 : Fin 5) = j else if i = 0 then (1 : Fin 5) = j else i = j) := by
        intro i j; apply propext; revert i j; decide
      simp only [permMat, setRow]
      by_cases h1 : i = 1
      · subst h1; have := key 1 j; simp only [ite_true] at this; simp only [ite_true, Mat.one_apply, this]
      · by_cases h2 : i = 0
        · subst h2; have := key 0 j; simp only [h1, ite_true, ite_false] at this
          simp only [h1, ite_true, ite_false, Mat.one_apply, this]
        · have := key i j; simp only [h1, h2, ite_false] at this
          simp only [h1, h2, ite_false, Mat.one_apply, this]
    rw [this]; grind
  have := det_of_parity (permRep K 5) g
  show det (permRep K 5 g) = _
  rw [this]; show (if Even g then 1 else det (permMat K (nbr 0))) = _
  rw [h0]; rfl

theorem sgn_mul (g h : Perm 5) : sgn K (g * h) = sgn K g * sgn K h := by
  simp only [← det_permMat, permMat_mul, det_mul]

theorem sgn_sq (g : Perm 5) : sgn K g * sgn K g = 1 := by unfold sgn; split <;> grind

theorem det_scale_one (c : K) : ∀ n, det (scale c (1 : Mat K n n)) = c ^ n
  | 0 => by simp only [det]; grind
  | n + 1 => by
      have : scale c (1 : Mat K (n + 1) (n + 1)) = border c (fun _ => 0) (fun _ => 0) (scale c 1) := by
        apply Mat.ext; intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp only [scale_apply, Mat.one_apply, border, Fin.cases_zero, ite_true]; grind
        · simp only [scale_apply, Mat.one_apply, border, Fin.cases_zero, Fin.cases_succ,
            (Fin.succ_ne_zero j).symm, ite_false]; grind
        · simp only [scale_apply, Mat.one_apply, border, Fin.cases_zero, Fin.cases_succ,
            Fin.succ_ne_zero i, ite_false]; grind
        · simp only [scale_apply, Mat.one_apply, border, Fin.cases_succ, Fin.succ_inj]
      rw [this, det_border_lower, det_scale_one c n]; grind

theorem det_scale (c : K) (A : Mat K n n) : det (scale c A) = c ^ n * det A := by
  rw [← det_scale_one, ← det_mul, scale_mul, Mat.one_mul]

/-- `S₅` as rotations of five dimensional space: the permutation matrix times the sign. -/
def signedRep (K : Type) [CommRing K] : Rep K 5 5 where
  toFun g := scale (sgn K g) (permMat K g)
  map_one := by
    apply Mat.ext; intro i j
    have : sgn K (1 : Perm 5) = 1 := by simp only [sgn, show Even 1 from by decide, ite_true]
    rw [this, permMat_one, scale_apply]; grind
  map_mul g h := by
    rw [scale_mul, mul_scale, permMat_mul, sgn_mul]
    apply Mat.ext; intro i j; simp only [scale_apply]; grind

/-- Every matrix of `signedRep` is orthogonal with determinant one. -/
theorem signedRep_rotation (g : Perm 5) :
    (signedRep K g)ᵀ * signedRep K g = 1 ∧ det (signedRep K g) = 1 := by
  constructor
  · show (scale (sgn K g) (permMat K g))ᵀ * scale (sgn K g) (permMat K g) = 1
    have : (scale (sgn K g) (permMat K g))ᵀ = scale (sgn K g) (permMat K g)ᵀ := rfl
    rw [this, scale_mul, mul_scale, permMat_orthogonal]
    apply Mat.ext; intro i j
    have := sgn_sq (K := K) g
    simp only [scale_apply]; grind
  · show det (scale (sgn K g) (permMat K g)) = 1
    rw [det_scale, det_permMat]
    have := sgn_sq (K := K) g
    grind

/-- Coordinates on the vectors with coordinate sum zero: the columns of `B` span them and `L` reads the
coordinates off. The complement of the span is the direction `w`. -/
structure Frame (L : Mat K 4 5) (B : Mat K 5 4) (w : Vec K 5) : Prop where
  left : L * B = 1
  right : ∀ i j, (B * L) i j = (1 : Mat K 5 5) i j - w i
  column : ∀ j, sum (fun i => B i j) = 0

namespace Frame

variable {L : Mat K 4 5} {B : Mat K 5 4} {w : Vec K 5}

/-- Permutation matrices preserve the vectors of coordinate sum zero. -/
theorem intertwine (h : Frame L B w) (g : Perm 5) :
    B * (L * (permMat K g * B)) = permMat K g * B := by
  have hc (j) : sum (fun i => (permMat K g * B) i j) = 0 := by
    simp only [Mat.mul_apply]
    rw [sum_comm, ← h.column j]
    refine sum_congr fun q => ?_
    rw [sum_mul_right, permMat_column]; grind
  rw [← Mat.mul_assoc]
  apply Mat.ext; intro i j
  rw [Mat.mul_apply]
  simp only [h.right]
  rw [sum_congr (g := fun q => (1 : Mat K 5 5) i q * (permMat K g * B) q j -
      w i * (permMat K g * B) q j) fun q => by grind, sum_sub, sum_mul_left, hc]
  have := congrFun (congrFun (Mat.one_mul (permMat K g * B)) i) j
  rw [Mat.mul_apply] at this; rw [this]; grind

/-- The four dimensional representation on vectors of coordinate sum zero. -/
def rep (h : Frame L B w) : Rep K 5 4 where
  toFun g := L * (permMat K g * B)
  map_one := by rw [permMat_one, Mat.one_mul, h.left]
  map_mul g k := by
    rw [Mat.mul_assoc L, Mat.mul_assoc (permMat K g), h.intertwine, permMat_mul, Mat.mul_assoc]

/-- It preserves the Gram matrix of the chosen basis. -/
theorem gram (h : Frame L B w) (g : Perm 5) :
    (h.rep g)ᵀ * ((Bᵀ * B) * h.rep g) = Bᵀ * B := by
  have e : B * h.rep g = permMat K g * B := h.intertwine g
  rw [Mat.mul_assoc Bᵀ, e, ← Mat.mul_assoc, ← tr_mul, e, tr_mul, Mat.mul_assoc,
    ← Mat.mul_assoc (permMat K g)ᵀ, permMat_orthogonal, Mat.one_mul]

end Frame

end Ring

section Field

variable {K : Type} [Field K] {L : Mat K 4 5} {B : Mat K 5 4} {w : Vec K 5}

theorem Frame.kernel (h : Frame L B w) (g : Perm 5) (e : h.rep g = 1) : g = 1 := by
  have hB : permMat K g * B = B := by
    have := h.intertwine g
    rw [show L * (permMat K g * B) = 1 from e, Mat.mul_one] at this; exact this.symm
  have hBL : permMat K g * (B * L) = B * L := by rw [← Mat.mul_assoc, hB]
  -- all columns of `permMat K g - 1` agree
  have hcol (i j) : permMat K g i j - (1 : Mat K 5 5) i j =
      sum (fun q => permMat K g i q * w q) - w i := by
    have h1 := congrFun (congrFun hBL i) j
    rw [Mat.mul_apply] at h1
    simp only [h.right] at h1
    rw [sum_congr (g := fun q => permMat K g i q * (1 : Mat K 5 5) q j -
      permMat K g i q * w q) fun q => by grind, sum_sub] at h1
    have h2 := congrFun (congrFun (Mat.mul_one (permMat K g)) i) j
    rw [Mat.mul_apply] at h2
    rw [h2] at h1; grind
  apply Perm.ext; intro j
  apply Classical.byContradiction; intro hj
  have hj : g j ≠ j := hj
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 5, k ≠ j ∧ k ≠ g j :=
    (show ∀ a b : Fin 5, ∃ k : Fin 5, k ≠ a ∧ k ≠ b by decide) j (g j)
  have e1 := hcol (g j) j
  have e2 := hcol (g j) k
  have : ¬ g j = g k := fun e => hk1 (g.injective e).symm
  simp only [permMat, Mat.one_apply, ite_true, hj, Ne.symm hk2, this, ite_false] at e1 e2
  exact Field.zero_ne_one (α := K) (by grind)

/-- The representation separates all 120 permutations. -/
theorem Frame.injective (h : Frame L B w) {a b : Perm 5} (e : h.rep a = h.rep b) : a = b :=
  h.rep.injective_of_kernel h.kernel e

/-- Its determinant is the sign: even permutations keep orientation and odd ones reverse it. -/
theorem Frame.det_rep [IsCharP K 0] (h : Frame L B w) (g : Perm 5) : det (h.rep g) = sgn K g := by
  rcases s5_dim_four_dichotomy (by grind) (by grind) h.rep with e | e
  · have := congrArg (fun p : Perm 5 => p 0) (h.kernel _ (e fiveCycle fiveCycle_even))
    exact absurd this (by decide)
  · exact e g

theorem signedRep_injective {a b : Perm 5} (e : signedRep K a = signedRep K b) : a = b := by
  refine (signedRep K).injective_of_kernel (fun g hg => ?_) e
  apply Perm.ext; intro j
  apply Classical.byContradiction; intro hj
  have hj : g j ≠ j := hj
  have h1 : scale (sgn K g) (permMat K g) (g j) j = (1 : Mat K 5 5) (g j) j := congrFun (congrFun hg _) _
  simp only [scale_apply, permMat, Mat.one_apply, ite_true, hj, ite_false] at h1
  have h2 := sgn_sq (K := K) g
  exact Field.zero_ne_one (α := K) (by grind)

/-- The diagonal matrices `diag(1, 1, sgn, sgn)`: determinant one, and two different images. The
hypotheses of the obstruction can be met, and its bound of two images is reached. -/
def diagRep (K : Type) [Field K] : Rep K 5 4 where
  toFun g := fun i j => if i = j then (if i.val < 2 then 1 else sgn K g) else 0
  map_one := by
    have : sgn K (1 : Perm 5) = 1 := by simp only [sgn, show Even 1 from by decide, ite_true]
    apply Mat.ext; intro i j; rw [this, Mat.one_apply]; split <;> (try split) <;> rfl
  map_mul g h := by
    have hm := sgn_mul (K := K) g h
    apply Mat.ext; intro i j
    match i with
    | 0 | 1 | 2 | 3 => match j with
      | 0 | 1 | 2 | 3 => simp [Mat.mul_apply, sum] <;> grind

theorem diagRep_facts [IsCharP K 0] :
    (∀ g, (diagRep K g)ᵀ * diagRep K g = 1 ∧ det (diagRep K g) = 1) ∧
      diagRep K (nbr 0) ≠ diagRep K 1 := by
  refine ⟨fun g => ⟨?_, ?_⟩, fun e => ?_⟩
  · have := sgn_sq (K := K) g
    apply Mat.ext; intro i j
    match i with
    | 0 | 1 | 2 | 3 => match j with
      | 0 | 1 | 2 | 3 => simp [diagRep, Mat.mul_apply, tr_apply, Mat.one_apply, sum] <;> grind
  · have := sgn_sq (K := K) g
    rw [det_four]; simp [diagRep]; grind
  · have h := congrFun (congrFun e 2) 2
    simp [diagRep, sgn, show ¬ Even (nbr 0) from by decide, show Even 1 from by decide] at h
    grind

end Field

/-! ### The integer basis `e_j - e_4` -/

section Integer

variable (K : Type) [Field K]

/-- Columns `e_j - e_4`. -/
def intB : Mat K 5 4 := fun i j => if i = j.castSucc then 1 else if i = 4 then -1 else 0
/-- The first four coordinates. -/
def intL : Mat K 4 5 := fun i j => if i.castSucc = j then 1 else 0

theorem intFrame : Frame (intL K) (intB K) (fun i => if i = 4 then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Mat.ext; intro i j
    match i with
    | 0 | 1 | 2 | 3 => match j with
      | 0 | 1 | 2 | 3 => simp [intL, intB, Mat.mul_apply, Mat.one_apply, sum] <;> grind
  · intro i j
    match i with
    | 0 | 1 | 2 | 3 | 4 => match j with
      | 0 | 1 | 2 | 3 | 4 => simp [intL, intB, Mat.mul_apply, Mat.one_apply, sum] <;> grind
  · intro j
    match j with
    | 0 | 1 | 2 | 3 => simp [intB, sum]; grind

/-- The standard representation in the basis `e_j - e_4`. All entries are `0`, `1` or `-1`. -/
def stdRep : Rep K 5 4 := (intFrame K).rep

/-- Its Gram matrix is `I + J`, with `J` the matrix of ones. -/
theorem intB_gram : (intB K)ᵀ * intB K = fun i j => if i = j then 2 else 1 := by
  apply Mat.ext; intro i j
  match i with
  | 0 | 1 | 2 | 3 => match j with
    | 0 | 1 | 2 | 3 => simp [intB, Mat.mul_apply, tr_apply, sum] <;> grind

/-- `S₅` acts faithfully on four coordinates, preserves the form `I + J`, and has determinant equal to
the sign. In particular `A₅` embeds in the rotation group of that form over the rationals. -/
theorem stdRep_facts [IsCharP K 0] :
    (∀ g, (stdRep K g)ᵀ * ((fun i j => if i = j then 2 else 1 : Mat K 4 4) * stdRep K g) =
      fun i j => if i = j then 2 else 1) ∧
    (∀ g, det (stdRep K g) = sgn K g) ∧ (∀ a b, stdRep K a = stdRep K b → a = b) := by
  refine ⟨fun g => ?_, (intFrame K).det_rep, fun _ _ => (intFrame K).injective⟩
  have := (intFrame K).gram g
  rw [intB_gram] at this; exact this

end Integer

/-! ### An orthonormal basis when `5` is a square -/

section Orthonormal

variable {K : Type} [Field K] [IsCharP K 0]

/-- Four orthonormal vectors of coordinate sum zero, for `s² = 5`. -/
def orthoB (s : K) : Mat K 5 4 := fun i j =>
  if i = 4 then s / 5 else if i = j.castSucc then 1 - (5 + s) / 20 else -(5 + s) / 20

theorem orthoFrame {s : K} (hs : s * s = 5) : Frame (orthoB s)ᵀ (orthoB s) (fun _ => 1 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Mat.ext; intro i j
    match i with
    | 0 | 1 | 2 | 3 => match j with
      | 0 | 1 | 2 | 3 => simp [orthoB, Mat.mul_apply, tr_apply, Mat.one_apply, sum] <;> grind
  · intro i j
    match i with
    | 0 | 1 | 2 | 3 | 4 => match j with
      | 0 | 1 | 2 | 3 | 4 => simp [orthoB, Mat.mul_apply, tr_apply, Mat.one_apply, sum] <;> grind
  · intro j
    match j with
    | 0 | 1 | 2 | 3 => simp [orthoB, sum]; grind

/-- If `5` is a square, `S₅` acts faithfully by orthogonal four by four matrices whose determinant is
the sign. The even permutations give an embedding of `A₅` in the rotation group. -/
theorem s5_in_o4 {s : K} (hs : s * s = 5) : ∃ φ : Rep K 5 4,
    (∀ g, (φ g)ᵀ * φ g = 1) ∧ (∀ g, det (φ g) = sgn K g) ∧ ∀ a b, φ a = φ b → a = b := by
  refine ⟨(orthoFrame hs).rep, fun g => ?_, (orthoFrame hs).det_rep, fun _ _ => (orthoFrame hs).injective⟩
  have := (orthoFrame hs).gram g
  rw [(orthoFrame hs).left, Mat.one_mul] at this; exact this

end Orthonormal

end ExactObstructions.Chirality

import ExactObstructions.ExactMatrix.Sum

/-!
Matrices of any finite size with entries in a commutative ring.
-/

namespace ExactObstructions.ExactMatrix

open Lean.Grind

/-- Vectors with `n` entries. -/
abbrev Vec (K : Type) (n : Nat) := Fin n → K

/-- Matrices with `m` rows and `n` columns. -/
abbrev Mat (K : Type) (m n : Nat) := Fin m → Fin n → K

variable {K : Type} [CommRing K] {m n k l : Nat}

/-- Product of two vectors entry by entry, summed. -/
def dot (u v : Vec K n) : K := sum fun i => u i * v i

namespace Mat

instance : Zero (Mat K m n) := ⟨fun _ _ => 0⟩
instance : One (Mat K n n) := ⟨fun i j => if i = j then 1 else 0⟩
instance : Add (Mat K m n) := ⟨fun A B i j => A i j + B i j⟩
instance : Sub (Mat K m n) := ⟨fun A B i j => A i j - B i j⟩
instance : Neg (Mat K m n) := ⟨fun A i j => -A i j⟩
instance : HMul (Mat K m k) (Mat K k n) (Mat K m n) := ⟨fun A B i j => sum fun p => A i p * B p j⟩

/-- Transpose. -/
def tr (A : Mat K m n) : Mat K n m := fun i j => A j i
@[inherit_doc] scoped postfix:max "ᵀ" => tr

/-- Multiply every entry by a number. -/
def scale (c : K) (A : Mat K m n) : Mat K m n := fun i j => c * A i j

/-- The matrix with entries `u i * v j`. -/
def outer (u : Vec K m) (v : Vec K n) : Mat K m n := fun i j => u i * v j

/-- Matrix times column vector. -/
def app (A : Mat K m n) (v : Vec K n) : Vec K m := fun i => sum fun j => A i j * v j

/-- The quadratic form `aᵀ A a`. -/
def quad (A : Mat K n n) (a : Vec K n) : K := dot a (A.app a)

/-- Sum of the diagonal entries. -/
def trace (A : Mat K n n) : K := sum fun i => A i i

omit [CommRing K] in
theorem ext {A B : Mat K m n} (h : ∀ i j, A i j = B i j) : A = B := funext fun i => funext (h i)

@[simp] theorem zero_apply (i : Fin m) (j : Fin n) : (0 : Mat K m n) i j = 0 := rfl
theorem one_apply (i j : Fin n) : (1 : Mat K n n) i j = if i = j then 1 else 0 := rfl
@[simp] theorem add_apply (A B : Mat K m n) (i j) : (A + B) i j = A i j + B i j := rfl
@[simp] theorem sub_apply (A B : Mat K m n) (i j) : (A - B) i j = A i j - B i j := rfl
@[simp] theorem neg_apply (A : Mat K m n) (i j) : (-A) i j = -A i j := rfl
@[simp] theorem scale_apply (c : K) (A : Mat K m n) (i j) : scale c A i j = c * A i j := rfl
@[simp] theorem outer_apply (u : Vec K m) (v : Vec K n) (i j) : outer u v i j = u i * v j := rfl
omit [CommRing K] in
@[simp] theorem tr_apply (A : Mat K m n) (i j) : Aᵀ i j = A j i := rfl
theorem mul_apply (A : Mat K m k) (B : Mat K k n) (i j) :
    (A * B) i j = sum fun p => A i p * B p j := rfl

theorem mul_assoc (A : Mat K m k) (B : Mat K k l) (C : Mat K l n) : A * B * C = A * (B * C) := by
  apply ext; intro i j
  simp only [mul_apply]
  calc sum (fun p => sum (fun q => A i q * B q p) * C p j)
      = sum (fun p => sum fun q => A i q * B q p * C p j) :=
        sum_congr fun p => (sum_mul_right _ _).symm
    _ = sum (fun q => sum fun p => A i q * B q p * C p j) := sum_comm _
    _ = _ := sum_congr fun q => by rw [← sum_mul_left]; exact sum_congr fun p => by grind

theorem mul_add (A : Mat K m k) (B C : Mat K k n) : A * (B + C) = A * B + A * C := by
  apply ext; intro i j
  simp only [mul_apply, add_apply]; rw [← sum_add]; exact sum_congr fun p => by grind

theorem add_mul (A B : Mat K m k) (C : Mat K k n) : (A + B) * C = A * C + B * C := by
  apply ext; intro i j
  simp only [mul_apply, add_apply]; rw [← sum_add]; exact sum_congr fun p => by grind

theorem mul_sub (A : Mat K m k) (B C : Mat K k n) : A * (B - C) = A * B - A * C := by
  apply ext; intro i j
  simp only [mul_apply, sub_apply]; rw [← sum_sub]; exact sum_congr fun p => by grind

theorem sub_mul (A B : Mat K m k) (C : Mat K k n) : (A - B) * C = A * C - B * C := by
  apply ext; intro i j
  simp only [mul_apply, sub_apply]; rw [← sum_sub]; exact sum_congr fun p => by grind

theorem mul_scale (c : K) (A : Mat K m k) (B : Mat K k n) : A * scale c B = scale c (A * B) := by
  apply ext; intro i j
  simp only [mul_apply, scale_apply]; rw [← sum_mul_left]; exact sum_congr fun p => by grind

theorem scale_mul (c : K) (A : Mat K m k) (B : Mat K k n) : scale c A * B = scale c (A * B) := by
  apply ext; intro i j
  simp only [mul_apply, scale_apply]; rw [← sum_mul_left]; exact sum_congr fun p => by grind

@[simp] theorem mul_one (A : Mat K m n) : A * (1 : Mat K n n) = A := by
  apply ext; intro i j
  simp only [mul_apply, one_apply]
  rw [← sum_pick j fun p => A i p]
  exact sum_congr fun p => by split <;> grind

@[simp] theorem one_mul (A : Mat K m n) : (1 : Mat K m m) * A = A := by
  apply ext; intro i j
  simp only [mul_apply, one_apply]
  rw [← sum_pick i fun p => A p j]
  exact sum_congr fun p => by split <;> grind

@[simp] theorem mul_zero (A : Mat K m k) : A * (0 : Mat K k n) = 0 := by
  apply ext; intro i j; exact sum_eq_zero fun p => by simp only [zero_apply]; grind

@[simp] theorem zero_mul (A : Mat K k n) : (0 : Mat K m k) * A = 0 := by
  apply ext; intro i j; exact sum_eq_zero fun p => by simp only [zero_apply]; grind

omit [CommRing K] in
@[simp] theorem tr_tr (A : Mat K m n) : Aᵀᵀ = A := rfl

@[simp] theorem tr_one : (1 : Mat K n n)ᵀ = 1 := by
  apply ext; intro i j
  simp only [tr_apply, one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem tr_mul (A : Mat K m k) (B : Mat K k n) : (A * B)ᵀ = Bᵀ * Aᵀ := by
  apply ext; intro i j
  simp only [tr_apply, mul_apply]; exact sum_congr fun p => by grind

theorem trace_mul_comm (A : Mat K m n) (B : Mat K n m) : trace (A * B) = trace (B * A) := by
  simp only [trace, mul_apply]; rw [sum_comm]
  exact sum_congr fun _ => sum_congr fun _ => by grind

end Mat

open Mat

theorem dot_comm (u v : Vec K n) : dot u v = dot v u := sum_congr fun _ => by grind

theorem app_mul (A : Mat K m k) (B : Mat K k n) (v : Vec K n) : (A * B).app v = A.app (B.app v) := by
  funext i
  simp only [app, mul_apply]
  rw [sum_congr (g := fun j => sum fun p => A i p * B p j * v j) fun j => (sum_mul_right _ _).symm,
    sum_comm]
  exact sum_congr fun p => by rw [← sum_mul_left]; exact sum_congr fun j => by grind

/-- Moving a matrix across the product transposes it. -/
theorem dot_app (A : Mat K m n) (u : Vec K m) (v : Vec K n) : dot u (A.app v) = dot (Aᵀ.app u) v := by
  simp only [dot, app, tr_apply]
  rw [sum_congr (g := fun i => sum fun j => u i * (A i j * v j)) fun i => (sum_mul_left _ _).symm,
    sum_comm]
  exact sum_congr fun j => by rw [← sum_mul_right]; exact sum_congr fun i => by grind

theorem app_sub_mat (A B : Mat K m n) (v : Vec K n) (i) :
    (A - B).app v i = A.app v i - B.app v i := by
  simp only [app, sub_apply]; rw [← sum_sub]; exact sum_congr fun _ => by grind

theorem app_add_mat (A B : Mat K m n) (v : Vec K n) (i) :
    (A + B).app v i = A.app v i + B.app v i := by
  simp only [app, add_apply]; rw [← sum_add]; exact sum_congr fun _ => by grind

theorem app_scale_mat (c : K) (A : Mat K m n) (v : Vec K n) (i) :
    (scale c A).app v i = c * A.app v i := by
  simp only [app, scale_apply]; rw [← sum_mul_left]; exact sum_congr fun _ => by grind

theorem app_outer (u : Vec K m) (w v : Vec K n) (i) : (outer u w).app v i = u i * dot w v := by
  simp only [app, outer_apply, dot]; rw [← sum_mul_left]; exact sum_congr fun _ => by grind

theorem mul_outer (A : Mat K m k) (u : Vec K k) (v : Vec K n) : A * outer u v = outer (A.app u) v := by
  apply Mat.ext; intro i j
  simp only [mul_apply, outer_apply, app]; rw [← sum_mul_right]; exact sum_congr fun _ => by grind

theorem outer_mul (u : Vec K m) (v : Vec K k) (B : Mat K k n) : outer u v * B = outer u (Bᵀ.app v) := by
  apply Mat.ext; intro i j
  simp only [mul_apply, outer_apply, app, tr_apply]; rw [← sum_mul_left]
  exact sum_congr fun _ => by grind

theorem dot_sub (u v w : Vec K n) : dot u (fun i => v i - w i) = dot u v - dot u w := by
  simp only [dot]; rw [← sum_sub]; exact sum_congr fun _ => by grind

theorem dot_add (u v w : Vec K n) : dot u (fun i => v i + w i) = dot u v + dot u w := by
  simp only [dot]; rw [← sum_add]; exact sum_congr fun _ => by grind

theorem dot_smul (c : K) (u v : Vec K n) : dot u (fun i => c * v i) = c * dot u v := by
  simp only [dot]; rw [← sum_mul_left]; exact sum_congr fun _ => by grind

/-- `W` is a two-sided inverse of `A`. -/
structure IsInv (A W : Mat K n n) : Prop where
  right : A * W = 1
  left : W * A = 1

theorem IsInv.unique {A W W' : Mat K n n} (h : IsInv A W) (h' : IsInv A W') : W = W' := by
  rw [← Mat.mul_one W, ← h'.right, ← Mat.mul_assoc, h.left, Mat.one_mul]

theorem IsInv.symm {A W : Mat K n n} (h : IsInv A W) : IsInv W A := ⟨h.left, h.right⟩

theorem IsInv.mul {A W B V : Mat K n n} (h : IsInv A W) (h' : IsInv B V) : IsInv (A * B) (V * W) := by
  constructor
  · rw [Mat.mul_assoc, ← Mat.mul_assoc B, h'.right, Mat.one_mul, h.right]
  · rw [Mat.mul_assoc, ← Mat.mul_assoc W, h.left, Mat.one_mul, h'.left]

theorem IsInv.tr {A W : Mat K n n} (h : IsInv A W) : IsInv Aᵀ Wᵀ :=
  ⟨by rw [← tr_mul, h.left, tr_one], by rw [← tr_mul, h.right, tr_one]⟩

/-- The inverse of a symmetric matrix is symmetric. -/
theorem IsInv.symmetric {A W : Mat K n n} (h : IsInv A W) (hA : Aᵀ = A) : Wᵀ = W := by
  have := h.tr; rw [hA] at this; exact this.unique h

end ExactObstructions.ExactMatrix

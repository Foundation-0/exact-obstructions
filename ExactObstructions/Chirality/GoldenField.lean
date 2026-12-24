import ExactObstructions.Chirality.Embeddings

/-!
The field of numbers `a + b √5` with rational `a` and `b`. Here `5` is a square, so the rotations of
`A₅` in four dimensions exist, and the obstruction for `S₅` applies to the same field.
-/

namespace ExactObstructions.Chirality

open Lean.Grind ExactMatrix ExactMatrix.Mat

theorem no_square_five : ∀ (m n : Nat), m * m = 5 * (n * n) → n = 0 := by
  intro m n
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    intro h
    by_cases hn : n = 0
    · exact hn
    have h5 : m % 5 = 0 := by
      have h1 : m * m % 5 = 0 := by omega
      rw [Nat.mul_mod] at h1
      have : m % 5 < 5 := Nat.mod_lt _ (by decide)
      generalize m % 5 = r at h1 this
      match r, this with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ | 4, _ => simp at h1
    obtain ⟨k, rfl⟩ : ∃ k, m = 5 * k := ⟨m / 5, by omega⟩
    have h2 : n * n = 5 * (k * k) := by grind
    have hlt : n < 5 * k := by
      apply Nat.lt_of_not_le; intro hle
      have := Nat.mul_le_mul hle hle
      have : 0 < n * n := Nat.mul_pos (by omega) (by omega)
      omega
    have hk := ih n hlt k h2
    subst hk
    exact absurd (Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hn)) (by omega)

theorem rat_no_square_five (r : Rat) : r * r ≠ 5 := by
  intro h
  have hd : (r.den : Rat) ≠ 0 := by have := r.den_nz; exact_mod_cast this
  have hr : r * r.den = r.num := by
    have h1 := Rat.num_divInt_den r
    rw [Rat.divInt_eq_div] at h1
    have h2 : ((r.den : Int) : Rat) = (r.den : Rat) := rfl
    rw [h2] at h1; grind
  have h1 : (r.num : Rat) * r.num = 5 * (r.den * r.den) := by grind
  have h2 : r.num * r.num = 5 * ((r.den : Int) * r.den) := by exact_mod_cast h1
  have h3 := congrArg Int.natAbs h2
  simp only [Int.natAbs_mul] at h3
  exact r.den_nz (no_square_five _ _ h3)

/-- The number `re + im √5`. -/
structure Golden where
  re : Rat
  im : Rat

namespace Golden

theorem ext {x y : Golden} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only at h1 h2; rw [h1, h2]

instance : NatCast Golden := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast Golden := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat Golden n := ⟨⟨n, 0⟩⟩
instance : Add Golden := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg Golden := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub Golden := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul Golden := ⟨fun x y => ⟨x.re * y.re + 5 * (x.im * y.im), x.re * y.im + x.im * y.re⟩⟩
instance : Inv Golden := ⟨fun x =>
  ⟨x.re / (x.re * x.re - 5 * (x.im * x.im)), -x.im / (x.re * x.re - 5 * (x.im * x.im))⟩⟩
instance : Div Golden := ⟨fun x y => x * y⁻¹⟩
instance : SMul Nat Golden := ⟨fun n x => (n : Golden) * x⟩
instance : SMul Int Golden := ⟨fun n x => (n : Golden) * x⟩
/-- Repeated multiplication. -/
def pow (x : Golden) : Nat → Golden
  | 0 => 1
  | n + 1 => pow x n * x
instance : HPow Golden Nat Golden := ⟨pow⟩
instance : HPow Golden Int Golden := ⟨fun x n => match n with
  | .ofNat n => pow x n
  | .negSucc n => (pow x (n + 1))⁻¹⟩

theorem norm_ne_zero {x : Golden} (h : x ≠ 0) : x.re * x.re - 5 * (x.im * x.im) ≠ 0 := by
  intro e
  by_cases hi : x.im = 0
  · have : x.re * x.re = 0 := by rw [hi] at e; grind
    have : x.re = 0 := by rcases Rat.mul_eq_zero.mp this with h | h <;> exact h
    exact h (ext this hi)
  · exact rat_no_square_five (x.re / x.im) (by grind)

theorem mul_comm' (x y : Golden) : x * y = y * x := by
  apply ext
  · show x.re * y.re + 5 * (x.im * y.im) = y.re * x.re + 5 * (y.im * x.im); grind
  · show x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re; grind

theorem mul_one' (x : Golden) : x * 1 = x := by
  apply ext
  · show x.re * 1 + 5 * (x.im * 0) = x.re; grind
  · show x.re * 0 + x.im * 1 = x.im; grind

theorem left_distrib' (x y z : Golden) : x * (y + z) = x * y + x * z := by
  apply ext
  · show x.re * (y.re + z.re) + 5 * (x.im * (y.im + z.im)) =
      x.re * y.re + 5 * (x.im * y.im) + (x.re * z.re + 5 * (x.im * z.im)); grind
  · show x.re * (y.im + z.im) + x.im * (y.re + z.re) =
      x.re * y.im + x.im * y.re + (x.re * z.im + x.im * z.re); grind

theorem zero_mul' (x : Golden) : 0 * x = 0 := by
  apply ext
  · show 0 * x.re + 5 * (0 * x.im) = 0; grind
  · show 0 * x.im + 0 * x.re = 0; grind

instance : CommRing Golden where
  add_assoc _ _ _ := ext (Rat.add_assoc _ _ _) (Rat.add_assoc _ _ _)
  add_comm _ _ := ext (Rat.add_comm _ _) (Rat.add_comm _ _)
  add_zero _ := ext (Rat.add_zero _) (Rat.add_zero _)
  neg_add_cancel _ := ext (Rat.neg_add_cancel _) (Rat.neg_add_cancel _)
  mul_assoc x y z := by
    apply ext
    · show (x.re * y.re + 5 * (x.im * y.im)) * z.re + 5 * ((x.re * y.im + x.im * y.re) * z.im) =
        x.re * (y.re * z.re + 5 * (y.im * z.im)) + 5 * (x.im * (y.re * z.im + y.im * z.re)); grind
    · show (x.re * y.re + 5 * (x.im * y.im)) * z.im + (x.re * y.im + x.im * y.re) * z.re =
        x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re + 5 * (y.im * z.im)); grind
  mul_comm := mul_comm'
  mul_one := mul_one'
  left_distrib := left_distrib'
  zero_mul := zero_mul'
  one_mul x := by rw [mul_comm', mul_one']
  mul_zero x := by rw [mul_comm', zero_mul']
  right_distrib x y z := by rw [mul_comm', left_distrib', mul_comm' z, mul_comm' z]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply ext
    · show ((n + 1 : Nat) : Rat) = (n : Rat) + 1; simp
    · show (0 : Rat) = 0 + 0; grind
  sub_eq_add_neg _ _ := ext (Rat.sub_eq_add_neg _ _) (Rat.sub_eq_add_neg _ _)
  neg_zsmul n x := by
    apply ext
    · show ((-n : Int) : Rat) * x.re + 5 * (0 * x.im) = -((n : Rat) * x.re + 5 * (0 * x.im))
      rw [Rat.intCast_neg]; grind
    · show ((-n : Int) : Rat) * x.im + 0 * x.re = -((n : Rat) * x.im + 0 * x.re)
      rw [Rat.intCast_neg]; grind
  intCast_neg n := by
    apply ext
    · show ((-n : Int) : Rat) = -(n : Rat); exact Rat.intCast_neg _
    · show (0 : Rat) = -0; grind

theorem mul_inv' {x : Golden} (h : x ≠ 0) : x * x⁻¹ = 1 := by
  have hn := norm_ne_zero h
  apply ext
  · show x.re * (x.re / (x.re * x.re - 5 * (x.im * x.im))) +
      5 * (x.im * (-x.im / (x.re * x.re - 5 * (x.im * x.im)))) = 1
    grind
  · show x.re * (-x.im / (x.re * x.re - 5 * (x.im * x.im))) +
      x.im * (x.re / (x.re * x.re - 5 * (x.im * x.im))) = 0
    grind

theorem inv_zero' : (0 : Golden)⁻¹ = 0 := by apply ext <;> decide +kernel

theorem inv_inv' (x : Golden) : x⁻¹⁻¹ = x := by
  by_cases h : x = 0
  · rw [h, inv_zero', inv_zero']
  · have h1 := mul_inv' h
    have h2 : x⁻¹ ≠ 0 := by
      intro e; rw [e] at h1
      have : (1 : Golden) = 0 := by grind
      exact absurd (congrArg re this) (by decide)
    have h3 := mul_inv' h2
    grind

instance : Field Golden where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one h := absurd (congrArg re h) (by decide)
  inv_zero := inv_zero'
  mul_inv_cancel := mul_inv'
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x n := by
    match n with
    | .ofNat 0 => exact (show (1 : Golden) = 1⁻¹ by apply ext <;> decide +kernel)
    | .ofNat (n + 1) => rfl
    | .negSucc n => exact (inv_inv' _).symm

instance : IsCharP Golden 0 := IsCharP.mk' _ _ (ofNat_eq_zero_iff := fun n => by
  constructor
  · intro h
    have h1 : (n : Rat) = 0 := congrArg re h
    have h2 : n = 0 := by exact_mod_cast h1
    simp [h2]
  · intro h
    have h1 : n = 0 := by simpa using h
    subst h1; rfl)

/-- The square root of five. -/
def root5 : Golden := ⟨0, 1⟩
theorem root5_sq : root5 * root5 = 5 := by apply ext <;> decide +kernel

end Golden

/-- **The contrast over one field.** Over the numbers `a + b √5`:

1. `S₅` acts faithfully by orthogonal four by four matrices, and the even permutations are rotations;
2. every action of `S₅` by rotations in dimension four is trivial on the even permutations;
3. `S₅` acts faithfully by rotations in dimension five. -/
theorem four_versus_five :
    (∃ φ : Rep Golden 5 4, (∀ g, (φ g)ᵀ * φ g = 1) ∧ (∀ g, Even g → det (φ g) = 1) ∧
      ∀ a b, φ a = φ b → a = b) ∧
    (∀ φ : Rep Golden 5 4, (∀ g, (φ g)ᵀ * φ g = 1 ∧ det (φ g) = 1) → ∀ g, Even g → φ g = 1) ∧
    (∃ φ : Rep Golden 5 5, (∀ g, (φ g)ᵀ * φ g = 1 ∧ det (φ g) = 1) ∧ ∀ a b, φ a = φ b → a = b) := by
  refine ⟨?_, fun φ h => (s5_not_embeds_so4 (by grind) (by grind) φ h).1,
    signedRep Golden, signedRep_rotation, fun _ _ => signedRep_injective⟩
  obtain ⟨φ, h1, h2, h3⟩ := s5_in_o4 Golden.root5_sq
  exact ⟨φ, h1, fun g hg => by rw [h2, sgn, ite_eq_left hg], h3⟩

end ExactObstructions.Chirality

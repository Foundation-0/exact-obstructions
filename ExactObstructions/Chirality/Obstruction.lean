import ExactObstructions.Chirality.Frobenius
import ExactObstructions.Chirality.Perm

/-!
Every four dimensional matrix representation of `S₅` over a field where 2 and 5 are nonzero either sends
all even permutations to the identity, or has determinant equal to the sign.
-/

namespace ExactObstructions.Chirality

open Lean.Grind ExactMatrix ExactMatrix.Mat

section Ring

variable {K : Type} [CommRing K] {d : Nat} (φ : Rep K 5 d)

theorem nbr_sq (i) : φ (nbr i) * φ (nbr i) = 1 := by
  rw [← φ.map_mul, show nbr i * nbr i = 1 from Perm.ext (nbrFun_twice i), φ.map_one]

/-- If all neighbour exchanges have the same image, the image of `g` depends only on its parity. -/
theorem image_of_parity {T : Mat K d d} (hT : T * T = 1) (h : ∀ i, φ (nbr i) = T) (g : Perm 5) :
    φ g = if Even g then 1 else T := by
  obtain ⟨w, hw, hp⟩ := exists_word g
  have : ∀ w, φ (word w) = if w.length % 2 = 0 then 1 else T := by
    intro w
    induction w with
    | nil => exact φ.map_one
    | cons i w ih =>
      simp only [word, List.length_cons]
      rw [φ.map_mul, h, ih]
      by_cases hl : w.length % 2 = 0
      · simp only [hl, show ¬ (w.length + 1) % 2 = 0 by omega, ite_true, ite_false, Mat.mul_one]
      · simp only [hl, show (w.length + 1) % 2 = 0 by omega, ite_true, ite_false, hT]
  rw [← hw, this, hp]; simp only [Even, hw]

/-- If the five-cycle acts trivially, so does every even permutation. Any dimension. -/
theorem kills_even_of_fiveCycle (h : φ fiveCycle = 1) (g : Perm 5) (hg : Even g) : φ g = 1 := by
  have c0 : nbr 0 * nbr 1 = fiveCycle * (fiveCycle * (fiveCycle * (fiveCycle *
      (nbr 1 * (fiveCycle * nbr 1))))) := Perm.ext (by decide)
  have c1 : fiveCycle * nbr 0 = nbr 1 * fiveCycle := Perm.ext (by decide)
  have c2 : fiveCycle * nbr 1 = nbr 2 * fiveCycle := Perm.ext (by decide)
  have c3 : fiveCycle * nbr 2 = nbr 3 * fiveCycle := Perm.ext (by decide)
  have e1 := congrArg φ.toFun c1
  have e2 := congrArg φ.toFun c2
  have e3 := congrArg φ.toFun c3
  simp only [φ.map_mul, h, Mat.one_mul, Mat.mul_one] at e1 e2 e3
  have : ∀ i, φ (nbr i) = φ (nbr 0) := by
    intro i
    match i with
    | 0 => rfl
    | 1 => exact e1.symm
    | 2 => exact e2.symm.trans e1.symm
    | 3 => exact e3.symm.trans (e2.symm.trans e1.symm)
  rw [image_of_parity φ (nbr_sq φ 0) this, ite_eq_left hg]

/-- The determinant of a representation is a power of its value on one transposition. -/
theorem det_of_parity (g : Perm 5) : det (φ g) = if Even g then 1 else det (φ (nbr 0)) := by
  -- the determinant is itself a representation by one by one matrices
  let δ : Rep K 5 1 := ⟨fun g _ _ => det (φ g), by
    funext i j; rw [φ.map_one, det_one, one_apply, ite_eq_left (by omega)], fun g h => by
    funext i j; rw [φ.map_mul, det_mul, Mat.mul_apply]; simp only [sum]; grind⟩
  have hinv : det (φ fiveCycle) * det (φ fiveCycle.inv) = 1 := (φ.isInv fiveCycle).det_mul_det
  have comm (i j : Fin 4) (h : fiveCycle * nbr i = nbr j * fiveCycle) : δ (nbr j) = δ (nbr i) := by
    have := congrArg (fun x => det (φ x)) h
    simp only [φ.map_mul, det_mul] at this
    funext a b; show det (φ (nbr j)) = det (φ (nbr i)); grind
  have e1 := comm 0 1 (Perm.ext (by decide))
  have e2 := comm 1 2 (Perm.ext (by decide))
  have e3 := comm 2 3 (Perm.ext (by decide))
  have : ∀ i, δ (nbr i) = δ (nbr 0) := by
    intro i
    match i with
    | 0 => rfl
    | 1 => exact e1
    | 2 => exact e2.trans e1
    | 3 => exact e3.trans (e2.trans e1)
  have := congrFun (congrFun (image_of_parity δ (nbr_sq δ 0) this g) 0) 0
  show δ g 0 0 = _
  rw [this]; split <;> rfl

end Ring

variable {K : Type} [Field K] (two : (2 : K) ≠ 0) (five : (5 : K) ≠ 0)
include two five

/-- **Dichotomy.** A representation of `S₅` by four by four matrices over a field where
2 and 5 are nonzero is trivial on `A₅`, or its determinant is the sign of the permutation. -/
theorem s5_dim_four_dichotomy (φ : Rep K 5 4) :
    (∀ g, Even g → φ g = 1) ∨ (∀ g, det (φ g) = sgn K g) := by
  by_cases h : φ fiveCycle = 1
  · exact .inl (kills_even_of_fiveCycle φ h)
  · right
    have hC : fiveCycle * (fiveCycle * (fiveCycle * (fiveCycle * fiveCycle))) = 1 :=
      Perm.ext (by decide)
    have hF : fourCycle * (fourCycle * (fourCycle * fourCycle)) = 1 := Perm.ext (by decide)
    have hFC : fourCycle * fiveCycle = fiveCycle * (fiveCycle * fourCycle) := Perm.ext (by decide)
    have hC := congrArg φ.toFun hC
    have hF := congrArg φ.toFun hF
    have hFC := congrArg φ.toFun hFC
    simp only [φ.map_mul, φ.map_one] at hC hF hFC
    have hdet := frobenius_det two five hC hF hFC h
    rw [det_of_parity φ, ite_eq_right fourCycle_odd] at hdet
    intro g
    rw [det_of_parity φ, hdet]; rfl

/-- **Obstruction.** Every representation of `S₅` by four by four matrices of determinant one sends
every even permutation to the identity. No invariant form and no choice of basis is assumed. -/
theorem s5_hom_sl4_kills_a5 (φ : Rep K 5 4) (hdet : ∀ g, det (φ g) = 1) :
    ∀ g, Even g → φ g = 1 := by
  rcases s5_dim_four_dichotomy two five φ with h | h
  · exact h
  · have h1 := h fourCycle
    rw [hdet, sgn, ite_eq_right fourCycle_odd] at h1
    exact absurd h1 (by grind)

/-- It is enough that one odd permutation has a determinant different from `-1`. -/
theorem s5_kills_a5_of_one_odd (φ : Rep K 5 4) (g₀ : Perm 5) (hg₀ : ¬ Even g₀)
    (hdet : det (φ g₀) ≠ -1) : ∀ g, Even g → φ g = 1 := by
  rcases s5_dim_four_dichotomy two five φ with h | h
  · exact h
  · exact absurd (by rw [h g₀, sgn, ite_eq_right hg₀]) hdet

/-- At most two matrices occur in the image: one for even and one for odd permutations. -/
theorem s5_hom_sl4_image (φ : Rep K 5 4) (hdet : ∀ g, det (φ g) = 1) (g : Perm 5) :
    φ g = if Even g then 1 else φ (nbr 0) := by
  refine image_of_parity φ (nbr_sq φ 0) (fun i => ?_) g
  have he : ∀ i, Even (nbr 0 * nbr i) := by decide
  have := s5_hom_sl4_kills_a5 two five φ hdet _ (he i)
  rw [φ.map_mul] at this
  rw [← Mat.one_mul (φ (nbr i)), ← nbr_sq φ 0, Mat.mul_assoc, this, Mat.mul_one]

/-- No such representation is one-to-one. -/
theorem s5_not_embeds_sl4 (φ : Rep K 5 4) (hdet : ∀ g, det (φ g) = 1) :
    ¬ ∀ a b, φ a = φ b → a = b := by
  intro h
  have h1 := s5_hom_sl4_kills_a5 two five φ hdet fiveCycle fiveCycle_even
  have := congrArg (fun p : Perm 5 => p 0) (h fiveCycle 1 (h1.trans φ.map_one.symm))
  exact absurd this (by decide)

/-- The same for rotations: orthogonal matrices with determinant one. -/
theorem s5_not_embeds_so4 (φ : Rep K 5 4) (hrot : ∀ g, (φ g)ᵀ * φ g = 1 ∧ det (φ g) = 1) :
    (∀ g, Even g → φ g = 1) ∧ ¬ ∀ a b, φ a = φ b → a = b :=
  ⟨s5_hom_sl4_kills_a5 two five φ fun g => (hrot g).2, s5_not_embeds_sl4 two five φ fun g => (hrot g).2⟩

/-- Any number of four dimensional blocks of determinant one: all of them forget `A₅` at once. -/
theorem s5_blocks_kill_a5 {ι : Type} (φ : ι → Rep K 5 4) (hdet : ∀ b g, det (φ b g) = 1)
    (g : Perm 5) (hg : Even g) : ∀ b, φ b g = 1 :=
  fun b => s5_hom_sl4_kills_a5 two five (φ b) (hdet b) g hg

end ExactObstructions.Chirality

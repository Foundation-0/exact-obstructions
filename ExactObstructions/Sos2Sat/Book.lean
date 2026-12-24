import ExactObstructions.Sos2Sat.Bounds

/-!
The constant `8` cannot be lowered: a book of `T` triangles.

`B_T` has vertices `0, 1` (the spine) and `2, ..., T + 1` (the pages). The spine edge `01` has sign
`-1`, and every page `w` is joined to both spine vertices by edges of sign `+1`. Each page closes a
triangle with an odd number of negative edges, so some edge is always frustrated, and `x = 1`
frustrates only the spine: `k*(B_T) = 1`.

The certificate is `Z_T = Σ_w (e₀ + e₁ - 2 e_w)(e₀ + e₁ - 2 e_w)ᵀ = B_Tᵀ B_T`, one square per page.
It gives `⟨Z_T, I + H⟩ = -4T` and `‖Z_off‖² = 2T(T + 8)`, so the ratio of the Frobenius bound is
`8T / (T + 8)`, which tends to `8`. The bound with the largest entry is exact for every `T ≥ 2`.
-/

namespace ExactObstructions.Sos2Sat

open ExactMatrix ExactMatrix.Mat SchurEig

variable (T : Nat)

/-- The signed graph `B_T`. -/
def bookH : Mat Rat (T + 2) (T + 2) := fun i j =>
  if i.val + j.val = 1 then -1
  else if (i.val ≤ 1 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val ≤ 1) then 1 else 0

/-- Row `t` is the vector `e₀ + e₁ - 2 e_{t+2}`. -/
def bookB : Mat Rat T (T + 2) := fun t i =>
  if i.val ≤ 1 then 1 else if i.val = t.val + 2 then -2 else 0

/-- The certificate `Z_T = B_Tᵀ B_T`. -/
def bookZ : Mat Rat (T + 2) (T + 2) := (bookB T)ᵀ * bookB T

/-- All ones. -/
def ones : Vec Rat (T + 2) := fun _ => 1

variable {T}

theorem pick_page (j : Fin (T + 2)) (hj : 2 ≤ j.val) (c : Rat) :
    sum (fun t : Fin T => if j.val = t.val + 2 then c else 0) = c := by
  have hlt : j.val - 2 < T := by have := j.isLt; omega
  rw [sum_congr (g := fun t => if t = ⟨j.val - 2, hlt⟩ then c else 0) fun t => by
    by_cases h : j.val = t.val + 2
    · have : t = ⟨j.val - 2, hlt⟩ := Fin.ext (by simp only; omega)
      simp only [eq_true h, eq_true this, ↓reduceIte]
    · have : t ≠ ⟨j.val - 2, hlt⟩ := fun e => h (by rw [e]; simp only; omega)
      simp only [eq_false h, eq_false this, ↓reduceIte]]
  exact sum_pick _ _

theorem bookZ_apply (i j : Fin (T + 2)) : bookZ T i j =
    if i.val ≤ 1 ∧ j.val ≤ 1 then (T : Rat)
    else if i.val ≤ 1 ∨ j.val ≤ 1 then -2
    else if i = j then 4 else 0 := by
  simp only [bookZ, mul_apply, tr_apply, bookB]
  by_cases hi : i.val ≤ 1 <;> by_cases hj : j.val ≤ 1
  · simp only [hi, hj, ite_true, and_self]
    rw [sum_congr (g := fun _ => (1 : Rat)) fun _ => by grind, sum_const_rat]; grind
  · simp only [hi, hj, ite_true, ite_false, and_false, true_or]
    rw [sum_congr (g := fun t => if j.val = t.val + 2 then -2 else 0) fun t => by split <;> grind]
    exact pick_page j (by omega) _
  · simp only [hi, hj, ite_true, ite_false, false_and, or_true]
    rw [sum_congr (g := fun t => if i.val = t.val + 2 then -2 else 0) fun t => by split <;> grind]
    exact pick_page i (by omega) _
  · simp only [hi, hj, ite_false, and_false, or_self]
    rw [sum_congr (g := fun t => if i.val = t.val + 2 then (if j.val = i.val then 4 else 0) else 0)
      fun t => by
        by_cases h1 : i.val = t.val + 2 <;> by_cases h2 : j.val = t.val + 2 <;>
          simp only [h1, h2, ite_true, ite_false] <;> first | grind | (exfalso; omega)]
    rw [pick_page i (by omega)]
    by_cases h : i = j
    · simp [h]
    · have : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
      simp [h, this]

/-- Sums over the vertices of `B_T`, split into spine and pages, for a table that is constant on
spine-page pairs and diagonal on page-page pairs. -/
theorem dsum_book (f : Fin (T + 2) → Fin (T + 2) → Rat) {a b c d e : Rat}
    (h0w : ∀ w : Fin T, f 0 w.succ.succ = a) (h1w : ∀ w : Fin T, f 1 w.succ.succ = b)
    (hw0 : ∀ w : Fin T, f w.succ.succ 0 = c) (hw1 : ∀ w : Fin T, f w.succ.succ 1 = d)
    (hww : ∀ w w' : Fin T, f w.succ.succ w'.succ.succ = if w = w' then e else 0) :
    dsum f = f 0 0 + f 0 1 + f 1 0 + f 1 1 + (T : Rat) * (a + b + c + d + e) := by
  have e3 : (sum fun w : Fin T => sum fun j => f w.succ.succ j) = sum fun _ : Fin T => (c + d) + e :=
    sum_congr fun w => by
      rw [sum_two, hw0, hw1, sum_congr (hww w), sum_congr (g := fun w' => if w' = w then e else 0)
        fun w' => by
          by_cases h : w = w'
          · subst h; simp
          · have h' : w' ≠ w := Ne.symm h
            simp [h, h'], sum_pick]
  simp only [dsum]
  rw [sum_two, sum_two (f 0), sum_two (f 1), e3, sum_congr h0w, sum_congr h1w, sum_const_rat,
    sum_const_rat, sum_const_rat]
  grind

@[simp] theorem val_page (w : Fin T) : (w.succ.succ : Fin (T + 2)).val = w.val + 2 := by simp

@[simp] theorem page_ne_zero (w : Fin T) : (w.succ.succ : Fin (T + 2)) ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem zero_ne_page (w : Fin T) : (0 : Fin (T + 2)) ≠ w.succ.succ := (page_ne_zero w).symm
@[simp] theorem page_ne_one (w : Fin T) : (w.succ.succ : Fin (T + 2)) ≠ 1 := fun e => by
  have := congrArg Fin.val e; simp at this
@[simp] theorem one_ne_page (w : Fin T) : (1 : Fin (T + 2)) ≠ w.succ.succ := (page_ne_one w).symm
@[simp] theorem zero_ne_one' : (0 : Fin (T + 2)) ≠ 1 := fun e => by
  have := congrArg Fin.val e; simp at this
@[simp] theorem zero_lt_one' : (0 : Fin (T + 2)) < 1 := by simp [Fin.lt_def]
theorem pages_add_ne (w w' : Fin T) : ¬ (w.val + 1 + 1 + (w'.val + 1 + 1) = 1) := by omega
@[simp] theorem neg_one_ne_zero' : (-1 : Rat) ≠ 0 := by decide +kernel
@[simp] theorem one_ne_neg_one' : (1 : Rat) ≠ -1 := by decide +kernel

theorem book_signed : Signed (bookH T) where
  symm i j := by simp only [bookH]; grind
  diag i := by simp only [bookH]; split <;> (try split) <;> first | rfl | omega
  sign i j := by simp only [bookH]; split
                 · exact Or.inr (Or.inr rfl)
                 · split
                   · exact Or.inr (Or.inl rfl)
                   · exact Or.inl rfl

theorem book_supported : Supported (bookH T) (bookZ T) := by
  intro i j hij h0
  have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
  simp only [bookH] at h0
  rw [bookZ_apply]
  by_cases c1 : i.val + j.val = 1
  · simp only [c1, ↓reduceIte] at h0; exact absurd h0 (by decide +kernel)
  · by_cases c2 : (i.val ≤ 1 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val ≤ 1)
    · simp only [c1, c2, ↓reduceIte] at h0; exact absurd h0 (by decide +kernel)
    · have hi : ¬ (i.val ≤ 1 ∧ j.val ≤ 1) := by omega
      have hj : ¬ (i.val ≤ 1 ∨ j.val ≤ 1) := by omega
      simp only [hi, hj, hij, ↓reduceIte]

theorem book_symm : (bookZ T)ᵀ = bookZ T := by
  apply Mat.ext; intro i j; simp only [tr_apply, bookZ_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte]
    by_cases hi : i.val ≤ 1 <;> by_cases hj : j.val ≤ 1 <;> simp [hi, hj]

theorem book_psd : PSD (bookZ T) := psd_mul_tr (bookB T)ᵀ

theorem book_pairing : pairing (bookZ T) (bookH T) = -4 * T := by
  unfold pairing
  rw [dsum_book (a := -2) (b := -2) (c := -2) (d := -2) (e := 4)]
  · simp [bookZ_apply, bookH, one_apply]; grind
  all_goals intros
  all_goals simp [bookZ_apply, bookH, one_apply, Fin.succ_inj, pages_add_ne]
  all_goals first | grind | (split <;> grind) | (intro h; simp [h])

theorem book_offNormSq : offNormSq (bookZ T) = 2 * T * (T + 8) := by
  unfold offNormSq
  rw [dsum_book (a := 4) (b := 4) (c := 4) (d := 4) (e := 0)]
  · simp [bookZ_apply]; grind
  all_goals intros
  all_goals simp [bookZ_apply, Fin.succ_inj]
  all_goals first | grind | (split <;> grind) | (intro h; simp [h])

theorem ones_spin : Spin (ones T) := fun _ => Or.inl rfl

theorem book_frust_ones : frust (bookH T) (ones T) = 1 := by
  show dsum _ = _
  rw [dsum_book (a := 0) (b := 0) (c := 0) (d := 0) (e := 0)]
  · simp [frustAt, bookH, ones]; grind
  all_goals intros
  all_goals simp [frustAt, bookH, ones, Fin.lt_def]
  all_goals first | grind | omega

/-- `k*(B_T) = 1` for every `T ≥ 1`. The lower bound comes from the certificate itself. -/
theorem book_least (hT : 1 ≤ T) : IsMinFrust (bookH T) 1 := by
  refine least_one_of_unsat book_signed book_supported book_psd ?_ ones_spin book_frust_ones
  rw [book_pairing]
  have : (1 : Rat) ≤ T := by
    have h1 : ((1 : Nat) : Rat) ≤ T := Rat.natCast_le_natCast.mpr hT
    exact h1
  grind

/-- The ratio of the Frobenius bound on `B_T` is exactly `8T / (T + 8)`. -/
theorem book_ratio (hT : 1 ≤ T) :
    (-pairing (bookZ T) (bookH T)) * (-pairing (bookZ T) (bookH T)) /
      (1 * offNormSq (bookZ T)) = 8 * T / (T + 8) := by
  rw [book_pairing, book_offNormSq]
  have : (1 : Rat) ≤ T := by
    have h1 : ((1 : Nat) : Rat) ≤ T := Rat.natCast_le_natCast.mpr hT
    exact h1
  have h8 : (T : Rat) + 8 ≠ 0 := by grind
  have hT0 : (T : Rat) ≠ 0 := by grind
  have e1 : 1 * (2 * (T : Rat) * (T + 8)) ≠ 0 := by
    intro e; rcases Rat.mul_eq_zero.mp e with h | h
    · grind
    · rcases Rat.mul_eq_zero.mp h with h' | h' <;> grind
  rw [Rat.div_def, Rat.div_def]
  have i1 := Rat.mul_inv_cancel _ e1
  have i2 := Rat.mul_inv_cancel _ h8
  generalize (1 * (2 * (T : Rat) * (T + 8)))⁻¹ = u at i1
  generalize ((T : Rat) + 8)⁻¹ = v at i2
  have : u * (2 * T) = v := by
    have : (1 * (2 * (T : Rat) * (T + 8))) * (u * (2 * T) - v) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with h | h
    · exact absurd h e1
    · grind
  grind

/-- The bound with the largest entry is an equality on `B_T` for every `T ≥ 2`: the largest entry
off the diagonal is `M = T`, and `4 k* M = 4T = -⟨Z_T, I + H⟩`. -/
theorem book_linf_exact (hT : 2 ≤ T) :
    IsOffMax (bookZ T) T ∧ 4 * 1 * (T : Rat) = -pairing (bookZ T) (bookH T) := by
  have h2 : (2 : Rat) ≤ T := by
    have h1 : ((2 : Nat) : Rat) ≤ T := Rat.natCast_le_natCast.mpr hT
    exact h1
  refine ⟨⟨fun i j hij => ?_, 0, 1, by simp [Fin.ext_iff], Or.inl ?_⟩, by rw [book_pairing]; grind⟩
  · rw [bookZ_apply]
    split
    · grind
    · split
      · grind
      · grind
  · rw [bookZ_apply]; simp

/-- Every constant `C < 8` fails on some book: there is `T ≥ 2` with
`(-⟨Z_T, I + H⟩)² > C k*(B_T) ‖Z_off‖²`. So `8` is the least constant for which the Frobenius bound
holds on all finite signed graphs, and it is never attained. -/
theorem eight_is_sharp (C : Rat) (hC : C < 8) :
    ∃ T : Nat, 2 ≤ T ∧ IsMinFrust (bookH T) 1 ∧
      C * (1 * offNormSq (bookZ T)) <
        (-pairing (bookZ T) (bookH T)) * (-pairing (bookZ T) (bookH T)) ∧
      C < 8 * T / (T + 8) := by
  have hpos : 0 < 8 - C := by grind
  let y := 8 * C / (8 - C)
  let N := (y.floor + 1).toNat + 2
  have hy : y < ((y.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one y
  have hz : ((y.floor + 1 : Int) : Rat) ≤ ((y.floor + 1).toNat : Rat) := by
    have h1 : ((y.floor + 1 : Int) : Rat) ≤ (((y.floor + 1).toNat : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)
    rwa [Rat.intCast_natCast] at h1
  have hN : (N : Rat) = ((y.floor + 1).toNat : Rat) + 2 := by
    simp only [N, Rat.natCast_add]; rfl
  have hyN : y < N := by rw [hN]; grind
  have hkey : 8 * C < (N : Rat) * (8 - C) := (div_lt_iff hpos).mp hyN
  have hT : 2 ≤ N := by simp only [N]; omega
  have hNpos : (2 : Rat) ≤ N := by
    have := Rat.natCast_nonneg (a := (y.floor + 1).toNat); rw [hN]; grind
  have hratio := book_ratio (T := N) (by omega)
  have hlt : C < 8 * N / (N + 8) := by
    rw [lt_div_iff (by grind)]; grind
  refine ⟨N, hT, book_least (by omega), ?_, hlt⟩
  have hoff : 0 < 1 * offNormSq (bookZ N) := by
    rw [book_offNormSq]
    have := Rat.mul_pos (show 0 < 2 * (N : Rat) by grind) (show 0 < (N : Rat) + 8 by grind); grind
  rw [← hratio, lt_div_iff hoff] at hlt
  exact hlt

end ExactObstructions.Sos2Sat

import ExactObstructions.ExactMatrix

/-!
Permutations of `0, ..., n-1`, their sign, and the fact that every permutation of five letters is a
product of exchanges of neighbours whose number has the parity of the inversion count.
-/

namespace ExactObstructions.Chirality

open Lean.Grind ExactMatrix ExactMatrix.Mat

/-- A permutation of `n` letters, given with its inverse. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace Perm

variable {n : Nat}

instance : CoeFun (Perm n) fun _ => Fin n → Fin n := ⟨toFun⟩

theorem ext {g h : Perm n} (e : ∀ i, g i = h i) : g = h := by
  obtain ⟨f, f', l, r⟩ := g
  obtain ⟨k, k', l', r'⟩ := h
  have e1 : f = k := funext e
  subst e1
  have : f' = k' := funext fun i => by rw [← r' i, l, l']
  subst this; rfl

theorem injective (g : Perm n) {i j} (h : g i = g j) : i = j := by
  rw [← g.left_inv i, ← g.left_inv j, h]

instance : One (Perm n) := ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
/-- `(g * h) i = g (h i)`. -/
instance : Mul (Perm n) := ⟨fun g h => ⟨fun i => g (h i), fun i => h.invFun (g.invFun i),
  fun i => by rw [g.left_inv, h.left_inv], fun i => by rw [h.right_inv, g.right_inv]⟩⟩

@[simp] theorem one_apply (i : Fin n) : (1 : Perm n) i = i := rfl
@[simp] theorem mul_apply (g h : Perm n) (i : Fin n) : (g * h) i = g (h i) := rfl
theorem mul_assoc (g h k : Perm n) : g * h * k = g * (h * k) := rfl

/-- The inverse permutation. -/
def inv (g : Perm n) : Perm n := ⟨g.invFun, g, g.right_inv, g.left_inv⟩
theorem mul_inv (g : Perm n) : g * g.inv = 1 := ext g.right_inv
theorem inv_mul (g : Perm n) : g.inv * g = 1 := ext g.left_inv

end Perm

/-- Number of pairs `i < j` with `f j < f i`. -/
def inversions (f : Fin 5 → Fin 5) : Nat :=
  ((List.finRange 5).flatMap fun i => (List.finRange 5).filter fun j => i < j && f j < f i).length

/-- Even permutations of five letters. They form the group `A₅`. -/
def Even (g : Perm 5) : Prop := inversions g % 2 = 0

instance (g : Perm 5) : Decidable (Even g) := inferInstanceAs (Decidable (_ = _))

/-- The sign, `1` for even permutations and `-1` for the others. -/
def sgn (K : Type) [CommRing K] (g : Perm 5) : K := if Even g then 1 else -1

/-- Exchange of `i` and `i + 1`. -/
def nbrFun (i : Fin 4) : Fin 5 → Fin 5 := fun x =>
  if x = i.castSucc then i.succ else if x = i.succ then i.castSucc else x

theorem nbrFun_twice : ∀ i x, nbrFun i (nbrFun i x) = x := by decide

/-- The transposition that exchanges the neighbours `i` and `i + 1`. -/
def nbr (i : Fin 4) : Perm 5 := ⟨nbrFun i, nbrFun i, nbrFun_twice i, nbrFun_twice i⟩

/-- The product of a list of neighbour exchanges. -/
def word : List (Fin 4) → Perm 5
  | [] => 1
  | i :: w => nbr i * word w

/-- A sorting word for `f`: repeatedly undo a descent. -/
def sortWord : Nat → (Fin 5 → Fin 5) → List (Fin 4)
  | 0, _ => []
  | t + 1, f => match (List.finRange 4).find? fun i => f i.succ < f i.castSucc with
    | none => []
    | some i => sortWord t (fun x => f (nbrFun i x)) ++ [i]

/-- The function with the five listed values. -/
def ofValues (a b c d e : Fin 5) : Fin 5 → Fin 5 := fun i =>
  match i with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem ofValues_eq (f : Fin 5 → Fin 5) : ofValues (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

/-- The sorting word of `f` multiplies back to `f` and has the parity of the inversion count. -/
def wordOk (f : Fin 5 → Fin 5) : Bool :=
  (List.finRange 5).all (fun i => word (sortWord 10 f) i == f i) &&
    (sortWord 10 f).length % 2 == inversions f % 2

/-- No two of the five values agree. -/
def distinct (f : Fin 5 → Fin 5) : Bool :=
  (List.finRange 5).all fun i => (List.finRange 5).all fun j => i == j || f i != f j

/-- All 120 cases, evaluated by the kernel. -/
theorem wordOk_all : ∀ a b c d e : Fin 5,
    distinct (ofValues a b c d e) = true → wordOk (ofValues a b c d e) = true := by
  decide +kernel

theorem exists_word (g : Perm 5) : ∃ w, word w = g ∧ w.length % 2 = inversions g % 2 := by
  have hd : distinct g = true := by
    simp only [distinct, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    intro i _ j _
    by_cases h : i = j
    · exact .inl h
    · exact .inr fun e => h (g.injective e)
  have := wordOk_all (g 0) (g 1) (g 2) (g 3) (g 4)
  rw [ofValues_eq] at this
  have := this hd
  simp only [wordOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
  exact ⟨_, Perm.ext fun i => this.1 i (List.mem_finRange i), this.2⟩

/-- The five-cycle `x ↦ x + 1`. -/
def fiveCycle : Perm 5 := ⟨fun x => x + 1, fun x => x + 4, by decide, by decide⟩

/-- The four-cycle `x ↦ 2 x`. -/
def fourCycle : Perm 5 := ⟨fun x => 2 * x, fun x => 3 * x, by decide, by decide⟩

theorem fiveCycle_even : Even fiveCycle := by decide
theorem fourCycle_odd : ¬ Even fourCycle := by decide

/-- A map from permutations to square matrices that respects products. -/
structure Rep (K : Type) [CommRing K] (n d : Nat) where
  toFun : Perm n → Mat K d d
  map_one : toFun 1 = 1
  map_mul : ∀ g h, toFun (g * h) = toFun g * toFun h

namespace Rep

variable {K : Type} [CommRing K] {n d : Nat}

instance : CoeFun (Rep K n d) fun _ => Perm n → Mat K d d := ⟨toFun⟩

theorem isInv (φ : Rep K n d) (g : Perm n) : IsInv (φ g) (φ g.inv) :=
  ⟨by rw [← φ.map_mul, g.mul_inv, φ.map_one], by rw [← φ.map_mul, g.inv_mul, φ.map_one]⟩

/-- A map that sends only the identity to the identity separates all permutations. -/
theorem injective_of_kernel (φ : Rep K n d) (h : ∀ g, φ g = 1 → g = 1) {a b : Perm n}
    (e : φ a = φ b) : a = b := by
  have : φ (a * b.inv) = 1 := by rw [φ.map_mul, e, (φ.isInv b).right]
  have := congrArg (· * b) (h _ this)
  simp only [Perm.mul_assoc, Perm.inv_mul] at this
  exact Perm.ext fun i => congrArg (fun p : Perm n => p i) this

end Rep

end ExactObstructions.Chirality

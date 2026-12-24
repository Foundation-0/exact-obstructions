import ExactObstructions.Sos2Sat.Instances

namespace ExactObstructions.Sos2Sat.Holder

open ExactMatrix ExactMatrix.Mat SchurEig

abbrev Table (n : Nat) := Mat Rat n n

theorem mono {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) : sum f ≤ sum g := by
  have t := sum_nonneg (fun i => g i - f i) fun i => by have := h i; grind
  rw [sum_sub] at t
  grind

variable {n k : Nat}

def l1 (A : Table n) := dsum fun i j => (A i j).abs
def dot (A B : Table n) := dsum fun i j => A i j * B i j
def bounded (A : Table n) (r : Rat) := ∀ i j, -r ≤ A i j ∧ A i j ≤ r

theorem entry_bound {x b : Rat} (h : -b ≤ x ∧ x ≤ b) (y : Rat) : x * y ≤ b * y.abs := by
  by_cases hy : 0 ≤ y
  · rw [Rat.abs_of_nonneg hy]
    have := Rat.mul_nonneg (show 0 ≤ b - x by grind) hy
    grind
  · rw [Rat.abs_of_nonpos (by grind)]
    have := Rat.mul_nonneg (show 0 ≤ b + x by grind) (show 0 ≤ -y by grind)
    grind

theorem holder_one {A : Table n} {b : Rat} (hb : bounded A b) (D : Table n) :
    dot A D ≤ b * l1 D := by
  unfold dot l1
  rw [← dsum_mul_left]
  exact dsum_le fun i j => entry_bound (hb i j) _

/-- Any separating functional works. The defect is measured before the repair D. -/
theorem repair {A D : Table n} {gap b r : Rat} (hg : 0 ≤ gap) (h : gap ≤ dot A D)
    (hb : bounded A b) (hr : bounded D r) :
    gap ≤ b * l1 D ∧ gap ≤ r * l1 A ∧ gap * gap ≤ dot A A * dot D D := by
  have he : dot A D = dot D A := by unfold dot; congr 1; funext i j; grind
  have hc : dot A D * dot A D ≤ dot A A * dot D D := cauchy_schwarz_dsum A D
  have hs := Rat.mul_nonneg (show 0 ≤ dot A D - gap by grind) (show 0 ≤ dot A D + gap by grind)
  have := holder_one hb D
  have := holder_one hr A
  grind

/-- Uniform weights give the Reynolds average of a finite orbit. -/
def average (w : Fin k → Rat) (A : Fin k → Table n) : Table n :=
  fun i j => sum fun g => w g * A g i j

theorem mean_le {w f : Fin k → Rat} {b : Rat} (hw : ∀ g, 0 ≤ w g) (hu : sum w = 1)
    (h : ∀ g, f g ≤ b) : (sum fun g => w g * f g) ≤ b := by
  have h1 := mono (f := fun g => w g * f g) (g := fun g => w g * b) fun g => by
    have := Rat.mul_nonneg (hw g) (show 0 ≤ b - f g by have := h g; grind)
    grind
  rw [sum_mul_right, hu] at h1
  grind

theorem exchange (w : Fin k → Rat) (A : Fin k → Table n) :
    dsum (average w A) = sum fun g => w g * dsum (A g) := by
  unfold dsum average
  simp only [← sum_mul_left]
  rw [sum_comm (fun g i => sum fun j => w g * A g i j)]
  exact sum_congr fun i => sum_comm _

/-- A common separation bound survives averaging, including equality by applying
the same result to the negative direction. -/
theorem average_pairing {w : Fin k → Rat} (hw : ∀ g, 0 ≤ w g) (hu : sum w = 1)
    {A : Fin k → Table n} {D : Table n} {gap : Rat} (h : ∀ g, gap ≤ dot (A g) D) :
    gap ≤ dot (average w A) D := by
  have e : dot (average w A) D = sum fun g => w g * dot (A g) D := by
    unfold dot
    rw [← exchange w (fun g i j => A g i j * D i j)]
    congr 1
    funext i j
    unfold average
    rw [← sum_mul_right]
    exact sum_congr fun g => by grind
  rw [e]
  have h1 := mono (f := fun g => w g * gap) (g := fun g => w g * dot (A g) D) fun g => by
    have := Rat.mul_nonneg (hw g) (show 0 ≤ dot (A g) D - gap by have := h g; grind)
    grind
  rw [sum_mul_right, hu] at h1
  grind

/-- Jensen's inequality for the three denominators. Signed permutations of one
table have common bounds b, s and q. -/
theorem reynolds {w : Fin k → Rat} (hw : ∀ g, 0 ≤ w g) (hu : sum w = 1)
    {A : Fin k → Table n} {b s q : Rat} (hb : ∀ g, bounded (A g) b)
    (hs : ∀ g, l1 (A g) ≤ s) (hq : ∀ g, dot (A g) (A g) ≤ q) :
    bounded (average w A) b ∧ l1 (average w A) ≤ s ∧
      dot (average w A) (average w A) ≤ q := by
  refine ⟨fun i j => ⟨?_, mean_le hw hu fun g => (hb g i j).2⟩, ?_, ?_⟩
  · have h := mean_le (f := fun g => (-1) * A g i j) (b := b) hw hu fun g => by
      have := hb g i j; grind
    have e : (sum fun g => w g * (-1 * A g i j)) = -1 * average w A i j := by
      unfold average; rw [← sum_mul_left]; exact sum_congr fun g => by grind
    grind
  · have h := mean_le hw hu hs
    unfold l1 at *
    rw [← exchange w (fun g i j => (A g i j).abs)] at h
    refine Rat.le_trans (dsum_le fun i j => ?_) h
    by_cases hx : 0 ≤ average w A i j
    · rw [Rat.abs_of_nonneg hx]
      exact mono fun g => by
        have := Rat.mul_nonneg (hw g) (show 0 ≤ (A g i j).abs - A g i j by
          by_cases ha : 0 ≤ A g i j
          · rw [Rat.abs_of_nonneg ha]; grind
          · rw [Rat.abs_of_nonpos (by grind)]; grind)
        grind
    · rw [Rat.abs_of_nonpos (by grind), show -average w A i j = -1 * average w A i j by grind]
      unfold average
      rw [← sum_mul_left]
      exact mono fun g => by
        have := Rat.mul_nonneg (hw g) (show 0 ≤ (A g i j).abs + A g i j by
          by_cases ha : 0 ≤ A g i j
          · rw [Rat.abs_of_nonneg ha]; grind
          · rw [Rat.abs_of_nonpos (by grind)]; grind)
        grind
  · have h := mean_le hw hu hq
    unfold dot at *
    rw [← exchange w (fun g i j => A g i j * A g i j)] at h
    refine Rat.le_trans (dsum_le fun i j => ?_) h
    let x := average w A i j
    have t := mono (f := fun g => (2 * x) * (w g * A g i j) + (-(x*x)) * w g)
        (g := fun g => w g * (A g i j * A g i j)) fun g => by
      have := Rat.mul_nonneg (hw g) (sq_nonneg (A g i j - x))
      grind
    rw [sum_add, sum_mul_left, sum_mul_left, hu] at t
    change 2 * x * x + -(x*x) * 1 ≤ average w (fun g i j => A g i j * A g i j) i j at t
    grind

/-- A positive semidefinite dual pairs nonnegatively with every weighted Gram
matrix. Either side may play the role of the sum of squares. -/
theorem gram_pair {Z : Table n} (hp : PSD Z) {w : Vec Rat k} (hw : ∀ a, 0 ≤ w a)
    (B : Mat Rat k n) : 0 ≤ dot Z (wgram w B) := by
  have e : dot Z (wgram w B) = sum fun a => w a * quad Z (B a) := by
    unfold dot dsum
    simp only [quad_eq_dsum, dsum, wgram, mul_apply, tr_apply, rowScale, ← sum_mul_left]
    rw [sum_comm (fun a i => sum fun j => w a * (Z i j * (B a i * B a j)))]
    refine sum_congr fun i => ?_
    rw [sum_comm]
    exact sum_congr fun a => sum_congr fun j => by grind
  rw [e]
  exact sum_nonneg _ fun a => Rat.mul_nonneg (hw a) (hp _)

/-- The free cells of a correlation repair. Fixed cells can carry arbitrary
dual weights. Hidden cells have weight zero. -/
def restrictTo (E : Fin n → Fin n → Bool) (M : Table n) : Table n :=
  fun i j => if E i j then M i j else 0

theorem elliptope {X M : Table n} (hp : PSD X) {w : Vec Rat k} (hw : ∀ a, 0 ≤ w a)
    (B : Mat Rat k n) (E : Fin n → Fin n → Bool)
    (hfix : ∀ i j, E i j = false → X i j = M i j ∨ wgram w B i j = 0)
    (hn : dot (wgram w B) M ≤ 0) {b r : Rat} (hb : bounded (restrictTo E (wgram w B)) b)
    (hr : bounded (restrictTo E (X - M)) r) :
    let D := restrictTo E (X - M)
    let A := restrictTo E (wgram w B)
    let g := -dot (wgram w B) M
    g ≤ b * l1 D ∧ g ≤ r * l1 A ∧ g * g ≤ dot A A * dot D D := by
  refine repair (by grind) ?_ hb hr
  have ht := gram_pair hp hw B
  have e : dot X (wgram w B) = dot (wgram w B) M +
      dot (restrictTo E (wgram w B)) (restrictTo E (X - M)) := by
    unfold dot
    rw [← dsum_add]
    refine dsum_congr fun i j => ?_
    unfold restrictTo
    rw [sub_apply]
    cases he : E i j with
    | true => simp only [ite_true]; grind
    | false => have := hfix i j he; simp only [Bool.false_eq_true, ite_false]; grind
  grind

end ExactObstructions.Sos2Sat.Holder

namespace ExactObstructions.Sos2Sat

open ExactMatrix ExactMatrix.Mat SchurEig

/-- Columns are unit vectors. The first, second and last span three dimensions. -/
def pentagon : Mat Rat 3 5 := ofRows 3 5
  [[1, 4/5, 7/25, -44/125, -4/5], [0, 3/5, 24/25, 117/125, 36/65], [0, 0, 0, 0, 3/13]]

def gram5 := wgram (fun _ => 1) pentagon

/-- The elliptope objective on one cycle, in units of frustrated edges. -/
def cycleCost (X : Mat Rat 5 5) : Rat :=
  (5 - X 0 1 - X 1 2 - X 2 3 - X 3 4 + X 0 4) / 2

theorem spin_cost (x : Vec Rat 5) (hx : Spin x) :
    cycleCost (outer x x) = frust c5H x := by
  have h : ∀ a b c d e : Bool,
      let v := fun i : Fin 5 => if [a,b,c,d,e].getD i.val false then (1 : Rat) else -1
      cycleCost (outer v v) = frust c5H v := by decide +kernel
  let s := fun i => decide (x i = 1)
  have he : x = fun i : Fin 5 => if [s 0,s 1,s 2,s 3,s 4].getD i.val false then (1 : Rat) else -1 := by
    funext i
    have := hx i
    match i with
    | 0 | 1 | 2 | 3 | 4 => simp [s] <;> grind
  exact he.symm ▸ h (s 0) (s 1) (s 2) (s 3) (s 4)

/-- A factor with three rows proves the upper rank bound. A nonzero principal
minor of order three proves the lower bound. -/
theorem c5_rank_three :
    PSD gram5 ∧ gram5ᵀ = gram5 ∧ (∀ i, gram5 i i = 1) ∧
    (let f := fun i : Fin 3 => if i = 2 then (4 : Fin 5) else i.castSucc.castSucc
     det (fun i j => gram5 (f i) (f j)) = 81/4225) ∧
    cycleCost gram5 = 1/2 ∧ Holder.dot c5Z gram5 = 23/81 ∧ IsMinFrust c5H 1 := by
  refine ⟨wgram_psd (fun _ => by decide +kernel) _, wgram_symm _ _, ?_, ?_, ?_, ?_,
    c5_unsat.2.2.2.2.2⟩ <;> decide +kernel

variable {m : Nat}

/-- The full matrix on m disjoint copies, indexed by (copy, vertex). -/
abbrev Blocks (m : Nat) := Fin m → Fin m → Mat Rat 5 5

def blockGram (m : Nat) : Blocks m := fun a b i j => if a = b then gram5 i j else 0

def blockPair (Z X : Blocks m) := dsum fun a b => Holder.dot (Z a b) (X a b)

def blockPSD (Z : Blocks m) : Prop := ∀ x : Fin m → Vec Rat 5,
  0 ≤ dsum fun a b => Holder.dot (Z a b) (outer (x a) (x b))

def unitBlocks (X : Blocks m) : Prop := ∀ a i, X a a i i = 1

def cost (X : Blocks m) := sum fun a => cycleCost (X a a)

theorem block_pairing (Z : Blocks m) :
    blockPair Z (blockGram m) = sum fun a => Holder.dot (Z a a) gram5 := by
  refine sum_congr fun a => ?_
  rw [← sum_pick a (fun b => Holder.dot (Z a b) gram5)]
  refine sum_congr fun b => ?_
  by_cases h : b = a
  · subst b; simp [Holder.dot, blockGram]
  · simp only [h, ite_false, blockGram, Ne.symm h, Holder.dot, dsum]
    exact sum_eq_zero fun _ => sum_eq_zero fun _ => by grind

theorem block_feasible (m : Nat) :
    unitBlocks (blockGram m) ∧ (∀ a b i j, blockGram m a b i j = blockGram m b a j i) ∧
    blockPSD (blockGram m) ∧ cost (blockGram m) = (m : Rat)/2 := by
  obtain ⟨hp, hs, hd, _, hc, _⟩ := c5_rank_three
  refine ⟨fun a i => by simp [blockGram, hd], fun a b i j => ?_, fun x => ?_, ?_⟩
  · have h : gram5 j i = gram5 i j := congrFun (congrFun hs i) j
    unfold blockGram; grind
  · have e : (dsum fun a b => Holder.dot (blockGram m a b) (outer (x a) (x b))) =
        sum fun a => quad gram5 (x a) := by
      refine sum_congr fun a => ?_
      rw [← sum_pick a (fun b => quad gram5 (x b))]
      refine sum_congr fun b => ?_
      by_cases h : b = a
      · subst b; simp only [Holder.dot, blockGram, ite_true, quad_eq_dsum]; rfl
      · simp only [h, ite_false, blockGram, Ne.symm h, Holder.dot, dsum]
        exact sum_eq_zero fun _ => sum_eq_zero fun _ => by grind
    rw [e]
    exact sum_nonneg _ fun a => hp _
  · have he (a : Fin m) : blockGram m a a = gram5 := by funext i j; simp [blockGram]
    simp only [cost, he, hc, sum_const_rat]; grind

/-- Off-block entries of the dual are unrestricted. Test each principal block
on a vector supported on that copy. -/
theorem block_duality {Z : Blocks m} (hz : blockPSD Z) : 0 ≤ blockPair Z (blockGram m) := by
  rw [block_pairing]
  refine sum_nonneg _ fun a => Holder.gram_pair (Z := Z a a) ?_ (fun _ => by decide +kernel) pentagon
  intro x
  let v : Fin m → Vec Rat 5 := fun b i => if b = a then x i else 0
  have e : (dsum fun b c => Holder.dot (Z b c) (outer (v b) (v c))) = quad (Z a a) x := by
    rw [← sum_pick a (fun b => quad (Z b b) x)]
    refine sum_congr fun b => ?_
    by_cases h : b = a
    · subst b; rw [ite_eq_left (rfl : a = a), ← sum_pick a (fun c => quad (Z a c) x)]
      refine sum_congr fun c => ?_
      by_cases he : c = a
      · subst c; simp only [ite_true, quad_eq_dsum, Holder.dot, outer, v]
      · simp only [he, ite_false, Holder.dot, outer, v, dsum]
        exact sum_eq_zero fun _ => sum_eq_zero fun _ => by grind
    · simp only [h, ite_false, Holder.dot, outer, v, dsum]
      exact sum_eq_zero fun _ => sum_eq_zero fun _ => sum_eq_zero fun _ => by grind
  exact e ▸ hz v

/-- Every lower bound valid on the elliptope is at most m/2. In particular
this holds for every certificate whose slack is a PSD pairing on unit diagonals. -/
theorem c5_gap (m : Nat) :
    (∃ x : Fin m → Vec Rat 5, (∀ a, Spin (x a)) ∧ (sum fun a => frust c5H (x a)) = m) ∧
    (∀ x : Fin m → Vec Rat 5, (∀ a, Spin (x a)) → (m : Rat) ≤ sum fun a => frust c5H (x a)) ∧
    (∀ L : Rat, (∀ X : Blocks m, unitBlocks X → (∀ a b i j, X a b i j = X b a j i) →
      blockPSD X → L ≤ cost X) → (m : Rat)/2 ≤ m - L) ∧
    (∀ (Z : Blocks m) (L : Rat), blockPSD Z →
      (∀ X : Blocks m, unitBlocks X → cost X - L = blockPair Z X) → (m : Rat)/2 ≤ m - L) := by
  have hi := c5_unsat.2.2.2.2.2
  obtain ⟨y, hy, he⟩ := hi.attained
  obtain ⟨hu, hs, hp, hc⟩ := block_feasible m
  refine ⟨⟨fun _ => y, fun _ => hy, by simp only [he, sum_const_rat]; grind⟩, fun x hx => ?_,
    fun L h => ?_, fun Z L hz h => ?_⟩
  · have := Holder.mono fun a => hi.least (x a) (hx a)
    rw [sum_const_rat] at this; grind
  · have := h _ hu hs hp; grind
  · have := h _ hu
    have := block_duality hz
    grind

end ExactObstructions.Sos2Sat

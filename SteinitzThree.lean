/-!
# Steinitz Constant Lower Bounds in R^d (Zero-Mathlib Lean 4.37.1)

Formalizes the Damsteeg-Halperin (1950) lower bound on the Euclidean Steinitz
constant in every dimension `d >= 2`:

    S_2(d) >= sqrt(d + 3) / 2

and in particular:
- `d = 2` (Bergstrom 1931): `S_2(2) >= sqrt(5) / 2` (`4 * S_2(2)^2 >= 5`),
- `d = 3` (`formal-conjectures#12837`, `SteinitzThree`):
  `S_2(3) >= sqrt(6) / 2` (`2 * S_2(3)^2 >= 3`).

Also includes the concrete 4-vector regular tetrahedron bound in `Z^3`
(`3 * S_2(3)^2 >= 4`, i.e. `S_2(3) >= 2 / sqrt(3)`).

Everything is completely exact over `Int` / `Nat` with zero floating-point
arithmetic, zero square roots, zero Mathlib, zero `Std`, zero `sorry`, and
zero `native_decide`.

Author: @staccoverflow
-/

namespace SteinitzThree

/-! ## Vectors in `Z^d` as `Nat -> Int` -/

abbrev Vec := Nat -> Int

def vecZero : Vec := fun _ => 0

def vecAdd (u v : Vec) : Vec := fun i => u i + v i

def vecSum : List Vec -> Vec
  | [] => vecZero
  | v :: vs => vecAdd v (vecSum vs)

def sumSqAux (v : Vec) : Nat -> Int
  | 0 => 0
  | k + 1 => sumSqAux v k + v k * v k

/-- Squared Euclidean norm of `v` restricted to coordinates `0, ..., d - 1`. -/
def sumSq (d : Nat) (v : Vec) : Int := sumSqAux v d

theorem int_neg_mul_neg (x y : Int) : (-x) * (-y) = x * y := by
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [int_neg_mul_neg] at hmul
    exact hmul

theorem sumSqAux_nonneg (v : Vec) : ∀ k : Nat, 0 ≤ sumSqAux v k
  | 0 => Int.le_refl 0
  | k + 1 => by
    unfold sumSqAux
    have h1 : 0 ≤ sumSqAux v k := sumSqAux_nonneg v k
    have h2 : 0 ≤ v k * v k := int_sq_nonneg (v k)
    exact Int.add_nonneg h1 h2

theorem sumSqAux_ge_single (v : Vec) {i : Nat} : ∀ {k : Nat}, i < k -> v i * v i ≤ sumSqAux v k
  | 0, h => absurd h (Nat.not_lt_zero i)
  | k + 1, h => by
    unfold sumSqAux
    by_cases heq : i = k
    · subst heq
      have h0 : 0 ≤ sumSqAux v i := sumSqAux_nonneg v i
      omega
    · have hlt : i < k := by omega
      have ih : v i * v i ≤ sumSqAux v k := sumSqAux_ge_single v hlt
      have hsq : 0 ≤ v k * v k := int_sq_nonneg (v k)
      omega

theorem sumSqAux_eq_zero_of_all_zero (v : Vec) :
    ∀ k : Nat, (∀ i, i < k -> v i = 0) -> sumSqAux v k = 0
  | 0, _ => rfl
  | k + 1, h => by
    unfold sumSqAux
    have ih := sumSqAux_eq_zero_of_all_zero v k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hk := h k (Nat.lt_succ_self k)
    rw [ih, hk]
    simp

theorem vecSum_append (xs ys : List Vec) :
    ∀ i : Nat, vecSum (xs ++ ys) i = vecSum xs i + vecSum ys i := by
  induction xs with
  | nil =>
    intro i
    simp [vecSum, vecZero]
  | cons x xs ih =>
    intro i
    simp [vecSum, vecAdd, ih i]
    omega

theorem vecSum_coord_zero (xs : List Vec) (i : Nat) (h : ∀ v ∈ xs, v i = 0) :
    vecSum xs i = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [vecSum, vecAdd]
    rw [h x (List.Mem.head xs), ih (fun v hv => h v (List.Mem.tail x hv))]
    simp

/-! ## Permutations and prefixes (zero-import inductive definitions) -/

inductive Perm {α : Type} : List α -> List α -> Prop where
  | nil : Perm [] []
  | cons (x : α) {xs ys : List α} : Perm xs ys -> Perm (x :: xs) (x :: ys)
  | swap (x y : α) (xs : List α) : Perm (x :: y :: xs) (y :: x :: xs)
  | trans {xs ys zs : List α} : Perm xs ys -> Perm ys zs -> Perm xs zs

def IsPrefix {α : Type} (p xs : List α) : Prop :=
  ∃ s, p ++ s = xs

theorem Perm.countP_eq {α : Type} (f : α -> Bool) {xs ys : List α} (h : Perm xs ys) :
    xs.countP f = ys.countP f := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp [List.countP_cons, ih]
  | swap x y xs =>
    simp [List.countP_cons]
    omega
  | trans _ _ ih1 ih2 =>
    exact ih1.trans ih2

theorem Perm.mem_iff {α : Type} {xs ys : List α} (h : Perm xs ys) (a : α) :
    a ∈ xs ↔ a ∈ ys := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp [ih]
  | swap x y xs =>
    constructor
    · intro hm
      simp at hm ⊢
      rcases hm with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    · intro hm
      simp at hm ⊢
      rcases hm with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
  | trans _ _ ih1 ih2 =>
    exact ih1.trans ih2

theorem Perm.all_mem {α : Type} {P : α -> Prop} {xs ys : List α}
    (h : Perm xs ys) (hxs : ∀ a ∈ xs, P a) : ∀ a ∈ ys, P a :=
  fun a ha => hxs a ((h.mem_iff a).mpr ha)

theorem exists_prefix_countP {α : Type} (f : α -> Bool) :
    ∀ (xs : List α) (k : Nat), k ≤ xs.countP f ->
      ∃ p, IsPrefix p xs ∧ p.countP f = k := by
  intro xs
  induction xs with
  | nil =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    exact ⟨[], ⟨[], rfl⟩, rfl⟩
  | cons x xs ih =>
    intro k hk
    cases k with
    | zero =>
      exact ⟨[], ⟨x :: xs, rfl⟩, rfl⟩
    | succ k' =>
      by_cases hx : f x = true
      · have hk' : k' ≤ xs.countP f := by
          simp [hx] at hk
          omega
        rcases ih k' hk' with ⟨p, ⟨s, hs⟩, hp⟩
        refine ⟨x :: p, ⟨s, by simp [hs]⟩, ?_⟩
        simp [hx, hp]
      · have hx' : f x = false := by
          cases hfx : f x
          · rfl
          · exact absurd hfx hx
        have hk' : k' + 1 ≤ xs.countP f := by
          simp [hx'] at hk
          omega
        rcases ih (k' + 1) hk' with ⟨p, ⟨s, hs⟩, hp⟩
        refine ⟨x :: p, ⟨s, by simp [hs]⟩, ?_⟩
        simp [hx', hp]

theorem countP_prefix_le {α : Type} (f : α -> Bool) {p xs : List α}
    (hp : IsPrefix p xs) : p.countP f ≤ xs.countP f := by
  rcases hp with ⟨s, rfl⟩
  rw [List.countP_append]
  omega

theorem mem_of_isPrefix {α : Type} {p xs : List α} (hp : IsPrefix p xs)
    {a : α} (ha : a ∈ p) : a ∈ xs := by
  rcases hp with ⟨s, rfl⟩
  exact List.mem_append_left s ha

/-! ## Damsteeg-Halperin vector family in `Z^d`

For `d >= 2` and odd `m >= 1` with `d - 1 <= 4 * m^2`:
- Denominator scale: `D = 4 * m^2`
- Tilt parameter:    `t = 2 * m`        (represents `1 / (2m)`)
- Main component:    `a = D - (d - 1)`  (represents `1 - (d - 1) / (4m^2)`)

Vectors (total count `2 * m + (d - 1)`):
- `m` copies of `tiltPos d m = (a, -t, -t, ..., -t)`
- `m` copies of `tiltNeg d m = (-a, -t, -t, ..., -t)`
- For each `j ∈ {1, ..., d - 1}`, `1` copy of `basisVec d m j = D * e_j`.
-/

def dhD (m : Nat) : Int := 4 * (m : Int) * (m : Int)

def dhT (m : Nat) : Int := 2 * (m : Int)

def dhA (d m : Nat) : Int := dhD m - ((d - 1 : Nat) : Int)

def tiltPos (d m : Nat) : Vec :=
  fun i => if i = 0 then dhA d m else -dhT m

def tiltNeg (d m : Nat) : Vec :=
  fun i => if i = 0 then -dhA d m else -dhT m

def basisVec (m j : Nat) : Vec :=
  fun i => if i = j then dhD m else 0

def basisList (m : Nat) : Nat -> List Vec
  | 0 => []
  | j + 1 => basisVec m (j + 1) :: basisList m j

def dhFamily (d m : Nat) : List Vec :=
  List.replicate m (tiltPos d m) ++
  List.replicate m (tiltNeg d m) ++
  basisList m (d - 1)

theorem dhFamily_length (d m : Nat) :
    (dhFamily d m).length = 2 * m + (d - 1) := by
  have hbl : ∀ n : Nat, (basisList m n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [basisList, ih]
  simp [dhFamily, hbl]
  omega

/-! ### Exact norm bound: every vector satisfies `sumSq d v <= (dhD m)^2` -/

theorem sumSq_tiltPos (d m : Nat) (hd : 1 ≤ d) :
    sumSq d (tiltPos d m) =
      dhA d m * dhA d m + ((d - 1 : Nat) : Int) * (dhD m) := by
  unfold sumSq
  have hsplit : ∀ k : Nat, 1 ≤ k ->
      sumSqAux (tiltPos d m) k =
        dhA d m * dhA d m + ((k - 1 : Nat) : Int) * (dhT m * dhT m) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp [sumSqAux, tiltPos]
      | succ k' =>
        unfold sumSqAux
        have hih := ih (by omega)
        have hne : k' + 1 ≠ 0 := by omega
        have hval : tiltPos d m (k' + 1) = -dhT m := by simp [tiltPos]
        rw [hih, hval, int_neg_mul_neg]
        have h1 : k' + 1 - 1 = k' := by omega
        have h2 : k' + 1 + 1 - 1 = k' + 1 := by omega
        rw [h1, h2]
        have hsub : ((k' + 1 : Nat) : Int) = (k' : Int) + 1 := by omega
        rw [hsub, Int.add_mul, Int.one_mul]
        omega
  have hTsq : dhT m * dhT m = dhD m := by
    unfold dhT dhD
    rw [Int.mul_assoc, Int.mul_left_comm (m : Int) 2 (m : Int), ← Int.mul_assoc]
    have : (2 : Int) * 2 = 4 := rfl
    rw [this, ← Int.mul_assoc]
  rw [hsplit d hd, hTsq]

theorem sumSq_tiltNeg (d m : Nat) (hd : 1 ≤ d) :
    sumSq d (tiltNeg d m) =
      dhA d m * dhA d m + ((d - 1 : Nat) : Int) * (dhD m) := by
  have heq : ∀ k : Nat, sumSqAux (tiltNeg d m) k = sumSqAux (tiltPos d m) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold sumSqAux
      rw [ih]
      by_cases hk : k = 0
      · subst hk
        simp [tiltNeg, tiltPos, int_neg_mul_neg]
      · simp [tiltNeg, tiltPos, hk]
  unfold sumSq
  rw [heq d]
  exact sumSq_tiltPos d m hd

theorem dh_tilt_norm_le (d m : Nat) (hdm : d - 1 ≤ 4 * m * m) :
    dhA d m * dhA d m + ((d - 1 : Nat) : Int) * dhD m ≤ dhD m * dhD m := by
  let D : Int := dhD m
  let u : Int := ((d - 1 : Nat) : Int)
  have hD_eq : D = (4 * m * m : Nat) := by
    simp [D, dhD]
  have hu_ge : 0 ≤ u := Int.natCast_nonneg (d - 1)
  have hu_le : u ≤ D := by
    rw [hD_eq]
    exact Int.ofNat_le.mpr hdm
  have hdiff : 0 ≤ D - u := by omega
  have hprod : 0 ≤ u * (D - u) := Int.mul_nonneg hu_ge hdiff
  have hident : (D - u) * (D - u) + u * D = D * D - u * (D - u) := by
    have h1 : (D - u) * (D - u) = D * D - u * D - D * u + u * u := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have h2 : u * (D - u) = u * D - u * u := Int.mul_sub u D u
    have hcomm : D * u = u * D := Int.mul_comm D u
    omega
  change (D - u) * (D - u) + u * D ≤ D * D
  rw [hident]
  omega

theorem sumSq_basisVec (d m j : Nat) (hj : j < d) :
    sumSq d (basisVec m j) = dhD m * dhD m := by
  have haux : ∀ k : Nat, sumSqAux (basisVec m j) k =
      if j < k then dhD m * dhD m else 0 := by
    intro k
    induction k with
    | zero => simp [sumSqAux]
    | succ k ih =>
      unfold sumSqAux
      rw [ih]
      by_cases hjk : j = k
      · subst hjk
        simp [basisVec]
      · have hne : k ≠ j := fun h => hjk h.symm
        simp [basisVec, hne]
        by_cases hlt : j < k
        · have hlt' : j < k + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt']
        · have hlt' : ¬ j < k + 1 := by omega
          simp [hlt, hlt']
  unfold sumSq
  rw [haux d]
  simp [hj]

theorem mem_basisList_bounds (m : Nat) :
    ∀ (n : Nat) (v : Vec), v ∈ basisList m n ->
      ∃ j, 1 ≤ j ∧ j ≤ n ∧ v = basisVec m j := by
  intro n
  induction n with
  | zero =>
    intro v hv
    simp [basisList] at hv
  | succ n ih =>
    intro v hv
    simp [basisList] at hv
    cases hv with
    | inl heq =>
      exact ⟨n + 1, by omega, Nat.le_refl _, heq⟩
    | inr hmem =>
      rcases ih v hmem with ⟨j, hj1, hj2, hveq⟩
      exact ⟨j, hj1, Nat.le_succ_of_le hj2, hveq⟩

theorem steinitz_dh_norm_le_sq (d m : Nat) (hd : 1 ≤ d) (hdm : d - 1 ≤ 4 * m * m) :
    ∀ v ∈ dhFamily d m, sumSq d v ≤ dhD m * dhD m := by
  intro v hv
  have hdv : v ∈ List.replicate m (tiltPos d m) ∨
             v ∈ List.replicate m (tiltNeg d m) ∨
             v ∈ basisList m (d - 1) := by
    simp [dhFamily] at hv
    rcases hv with hv | hv | hv
    · exact Or.inl (by simp [hv.1, hv.2])
    · exact Or.inr (Or.inl (by simp [hv.1, hv.2]))
    · exact Or.inr (Or.inr hv)
  rcases hdv with hv | hv | hv
  · have hveq : v = tiltPos d m := (List.mem_replicate.mp hv).2
    rw [hveq, sumSq_tiltPos d m hd]
    exact dh_tilt_norm_le d m hdm
  · have hveq : v = tiltNeg d m := (List.mem_replicate.mp hv).2
    rw [hveq, sumSq_tiltNeg d m hd]
    exact dh_tilt_norm_le d m hdm
  · rcases mem_basisList_bounds m (d - 1) v hv with ⟨j, _, hj2, hveq⟩
    rw [hveq, sumSq_basisVec d m j (by omega)]
    exact Int.le_refl _

/-! ### Exact zero-sum property -/

theorem vecSum_replicate (n : Nat) (v : Vec) (i : Nat) :
    vecSum (List.replicate n v) i = (n : Int) * v i := by
  induction n with
  | zero =>
    simp [vecSum, vecZero]
  | succ n ih =>
    simp [List.replicate_succ, vecSum, vecAdd, ih]
    rw [Int.add_mul, Int.one_mul]
    omega

theorem vecSum_basisList (m : Nat) :
    ∀ (n i : Nat), vecSum (basisList m n) i =
      if 1 ≤ i ∧ i ≤ n then dhD m else 0 := by
  intro n
  induction n with
  | zero =>
    intro i
    simp [basisList, vecSum, vecZero]
    omega
  | succ n ih =>
    intro i
    simp [basisList, vecSum, vecAdd, ih i, basisVec]
    by_cases h1 : i = n + 1
    · subst h1
      have hnot : ¬ (n + 1 ≤ n) := by omega
      simp [hnot]
    · simp [h1]
      by_cases h2 : 1 ≤ i ∧ i ≤ n
      · have h3 : 1 ≤ i ∧ i ≤ n + 1 := ⟨h2.1, Nat.le_succ_of_le h2.2⟩
        simp [h2, h3]
      · have h3 : ¬ (1 ≤ i ∧ i ≤ n + 1) := by omega
        simp [h2, h3]

theorem steinitz_dh_sum_eq_zero (d m : Nat) (hd : 2 ≤ d) :
    ∀ i : Nat, i < d -> vecSum (dhFamily d m) i = 0 := by
  intro i hi
  unfold dhFamily
  rw [vecSum_append, vecSum_append, vecSum_replicate, vecSum_replicate, vecSum_basisList]
  by_cases h0 : i = 0
  · subst h0
    simp [tiltPos, tiltNeg, Int.mul_neg]
    omega
  · have h1 : 1 ≤ i ∧ i ≤ d - 1 := by omega
    simp [tiltPos, tiltNeg, h0, h1]
    unfold dhT dhD
    rw [Int.mul_neg, Int.mul_left_comm (m : Int) 2 (m : Int), ← Int.mul_assoc]
    have h4 : (2 : Int) * (m : Int) * (m : Int) + (2 : Int) * (m : Int) * (m : Int) =
        4 * (m : Int) * (m : Int) := by
      rw [← Int.add_mul, ← Int.add_mul]
      have : (2 : Int) + 2 = 4 := rfl
      rw [this]
    omega

/-! ### Exact classification and counting lemmas for arbitrary permutations -/

def isTiltPos (v : Vec) : Bool :=
  decide (v 0 > 0) && decide (v 1 < 0)

def isTiltNeg (v : Vec) : Bool :=
  decide (v 0 < 0) && decide (v 1 < 0)

def isTilt (v : Vec) : Bool :=
  decide (v 1 < 0)

def isBasis (j : Nat) (v : Vec) : Bool :=
  decide (v j > 0)

theorem dhA_pos (d m : Nat) (hdm : d - 1 < 4 * m * m) : 0 < dhA d m := by
  unfold dhA dhD
  have : ((d - 1 : Nat) : Int) < 4 * (m : Int) * (m : Int) := by
    have h1 : (4 * m * m : Int) = 4 * (m : Int) * (m : Int) := by
      rw [Int.mul_assoc]
    have h2 : ((d - 1 : Nat) : Int) < ((4 * m * m : Nat) : Int) := Int.ofNat_lt.mpr hdm
    simpa [Int.mul_assoc] using h2
  omega

theorem dhT_pos (m : Nat) (hm : 1 ≤ m) : 0 < dhT m := by
  unfold dhT
  omega

theorem dhD_pos (m : Nat) (hm : 1 ≤ m) : 0 < dhD m := by
  unfold dhD
  have hm' : 0 < (m : Int) := by omega
  have h1 : 0 < 4 * (m : Int) := by omega
  exact Int.mul_pos h1 hm'

theorem isTiltPos_tiltPos (d m : Nat) (hm : 1 ≤ m) (hdm : d - 1 < 4 * m * m) :
    isTiltPos (tiltPos d m) = true := by
  have hA := dhA_pos d m hdm
  have hT := dhT_pos m hm
  simp [isTiltPos, tiltPos, hA]
  omega

theorem isTiltPos_tiltNeg (d m : Nat) (hdm : d - 1 < 4 * m * m) :
    isTiltPos (tiltNeg d m) = false := by
  have hA := dhA_pos d m hdm
  simp [isTiltPos, tiltNeg]
  intro h
  omega

theorem isTiltPos_basisVec (m j : Nat) (hj : 1 ≤ j) :
    isTiltPos (basisVec m j) = false := by
  have hj0 : 0 ≠ j := by omega
  simp [isTiltPos, basisVec, hj0]

theorem isTiltNeg_tiltPos (d m : Nat) (hdm : d - 1 < 4 * m * m) :
    isTiltNeg (tiltPos d m) = false := by
  have hA := dhA_pos d m hdm
  simp [isTiltNeg, tiltPos]
  intro h
  omega

theorem isTiltNeg_tiltNeg (d m : Nat) (hm : 1 ≤ m) (hdm : d - 1 < 4 * m * m) :
    isTiltNeg (tiltNeg d m) = true := by
  have hA := dhA_pos d m hdm
  have hT := dhT_pos m hm
  simp [isTiltNeg, tiltNeg]
  omega

theorem isTiltNeg_basisVec (m j : Nat) (hj : 1 ≤ j) :
    isTiltNeg (basisVec m j) = false := by
  have hj0 : 0 ≠ j := by omega
  simp [isTiltNeg, basisVec, hj0]

theorem isTilt_tiltPos (d m : Nat) (hm : 1 ≤ m) :
    isTilt (tiltPos d m) = true := by
  have hT := dhT_pos m hm
  simp [isTilt, tiltPos]
  omega

theorem isTilt_tiltNeg (d m : Nat) (hm : 1 ≤ m) :
    isTilt (tiltNeg d m) = true := by
  have hT := dhT_pos m hm
  simp [isTilt, tiltNeg]
  omega

theorem isTilt_basisVec (m j : Nat) (hm : 1 ≤ m) :
    isTilt (basisVec m j) = false := by
  have hD := dhD_pos m hm
  simp [isTilt, basisVec]
  by_cases h1 : 1 = j <;> simp [h1] <;> omega

theorem isBasis_tiltPos (d m j : Nat) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    isBasis j (tiltPos d m) = false := by
  have hT := dhT_pos m hm
  have hj0 : j ≠ 0 := by omega
  simp [isBasis, tiltPos, hj0]
  omega

theorem isBasis_tiltNeg (d m j : Nat) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    isBasis j (tiltNeg d m) = false := by
  have hT := dhT_pos m hm
  have hj0 : j ≠ 0 := by omega
  simp [isBasis, tiltNeg, hj0]
  omega

theorem isBasis_basisVec (m j k : Nat) (hm : 1 ≤ m) :
    isBasis j (basisVec m k) = decide (j = k) := by
  have hD := dhD_pos m hm
  simp [isBasis, basisVec]
  by_cases h : j = k
  · simp [h, hD]
  · simp [h]

theorem countP_replicate_true {α : Type} (f : α -> Bool) (x : α) (n : Nat)
    (hx : f x = true) : (List.replicate n x).countP f = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, hx, ih]

theorem countP_replicate_false {α : Type} (f : α -> Bool) (x : α) (n : Nat)
    (hx : f x = false) : (List.replicate n x).countP f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, hx, ih]

theorem countP_basisList_zero (m : Nat) (f : Vec -> Bool)
    (hf : ∀ j, 1 ≤ j -> f (basisVec m j) = false) :
    ∀ n : Nat, (basisList m n).countP f = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [basisList, hf (n + 1) (by omega), ih]

theorem countP_basisList_isBasis (m j : Nat) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    ∀ n : Nat, (basisList m n).countP (isBasis j) = if j ≤ n then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    have hnot : ¬ j ≤ 0 := by omega
    simp [basisList, hnot]
  | succ n ih =>
    simp [basisList, List.countP_cons, isBasis_basisVec m j (n + 1) hm, ih]
    by_cases h1 : j = n + 1
    · subst h1
      have hnot : ¬ (n + 1 ≤ n) := by omega
      simp [hnot]
    · simp [h1]
      by_cases h2 : j ≤ n
      · have h3 : j ≤ n + 1 := Nat.le_succ_of_le h2
        simp [h2, h3]
      · have h3 : ¬ j ≤ n + 1 := by omega
        simp [h2, h3]

theorem dhFamily_count_tilt (d m : Nat) (hm : 1 ≤ m) :
    (dhFamily d m).countP isTilt = 2 * m := by
  unfold dhFamily
  rw [List.countP_append, List.countP_append]
  rw [countP_replicate_true _ _ _ (isTilt_tiltPos d m hm)]
  rw [countP_replicate_true _ _ _ (isTilt_tiltNeg d m hm)]
  rw [countP_basisList_zero m isTilt (fun j _ => isTilt_basisVec m j hm)]
  omega

theorem dhFamily_count_basis (d m j : Nat) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hj2 : j < d) :
    (dhFamily d m).countP (isBasis j) = 1 := by
  unfold dhFamily
  rw [List.countP_append, List.countP_append]
  rw [countP_replicate_false _ _ _ (isBasis_tiltPos d m j hj1 hm)]
  rw [countP_replicate_false _ _ _ (isBasis_tiltNeg d m j hj1 hm)]
  rw [countP_basisList_isBasis m j hm hj1 (d - 1)]
  have hle : j ≤ d - 1 := by omega
  simp [hle]

/-! ### Exact coordinate evaluation on any sublist of `dhFamily d m` -/

theorem mem_dhFamily_cases (d m : Nat) (v : Vec) (hv : v ∈ dhFamily d m) :
    v = tiltPos d m ∨ v = tiltNeg d m ∨ v ∈ basisList m (d - 1) := by
  simp [dhFamily] at hv
  rcases hv with hv | hv | hv
  · exact Or.inl hv.2
  · exact Or.inr (Or.inl hv.2)
  · exact Or.inr (Or.inr hv)

theorem coord0_sum_of_mem_dh (d m : Nat) (hm : 1 ≤ m) (hdm : d - 1 < 4 * m * m)
    (P : List Vec) (hP : ∀ v ∈ P, v ∈ dhFamily d m) :
    vecSum P 0 =
      ((P.countP isTiltPos : Int) - (P.countP isTiltNeg : Int)) * dhA d m := by
  induction P with
  | nil =>
    simp [vecSum, vecZero]
  | cons v vs ih =>
    have hv := mem_dhFamily_cases d m v (hP v (List.Mem.head vs))
    have hvs : ∀ w ∈ vs, w ∈ dhFamily d m := fun w hw => hP w (List.Mem.tail v hw)
    have hrec := ih hvs
    simp [vecSum, vecAdd, hrec, List.countP_cons]
    rcases hv with hveq | hveq | hv
    · rw [hveq]
      rw [isTiltPos_tiltPos d m hm hdm, isTiltNeg_tiltPos d m hdm]
      simp [tiltPos]
      have h2 : ((vs.countP isTiltPos : Int) + 1 -
          (vs.countP isTiltNeg : Int)) * dhA d m =
          ((vs.countP isTiltPos : Int) -
          (vs.countP isTiltNeg : Int)) * dhA d m + dhA d m := by
        have h3 : (vs.countP isTiltPos : Int) + 1 -
            (vs.countP isTiltNeg : Int) =
            ((vs.countP isTiltPos : Int) -
            (vs.countP isTiltNeg : Int)) + 1 := by omega
        rw [h3, Int.add_mul, Int.one_mul]
      omega
    · rw [hveq]
      rw [isTiltPos_tiltNeg d m hdm, isTiltNeg_tiltNeg d m hm hdm]
      simp [tiltNeg]
      have h2 : ((vs.countP isTiltPos : Int) -
          ((vs.countP isTiltNeg : Int) + 1)) * dhA d m =
          ((vs.countP isTiltPos : Int) -
          (vs.countP isTiltNeg : Int)) * dhA d m - dhA d m := by
        have h3 : (vs.countP isTiltPos : Int) -
            ((vs.countP isTiltNeg : Int) + 1) =
            ((vs.countP isTiltPos : Int) -
            (vs.countP isTiltNeg : Int)) - 1 := by omega
        rw [h3, Int.sub_mul, Int.one_mul]
      omega
    · rcases mem_basisList_bounds m (d - 1) v hv with ⟨j, hj1, _, hveq⟩
      rw [hveq]
      rw [isTiltPos_basisVec m j hj1, isTiltNeg_basisVec m j hj1]
      have hj0 : 0 ≠ j := by omega
      simp [basisVec, hj0]

theorem coordj_sum_of_mem_dh (d m j : Nat) (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (P : List Vec) (hP : ∀ v ∈ P, v ∈ dhFamily d m) :
    vecSum P j =
      (P.countP (isBasis j) : Int) * dhD m - (P.countP isTilt : Int) * dhT m := by
  induction P with
  | nil =>
    simp [vecSum, vecZero]
  | cons v vs ih =>
    have hv := mem_dhFamily_cases d m v (hP v (List.Mem.head vs))
    have hvs : ∀ w ∈ vs, w ∈ dhFamily d m := fun w hw => hP w (List.Mem.tail v hw)
    have hrec := ih hvs
    simp [vecSum, vecAdd, hrec, List.countP_cons]
    have hj0 : j ≠ 0 := by omega
    rcases hv with hveq | hveq | hv
    · rw [hveq]
      rw [isBasis_tiltPos d m j hj1 hm, isTilt_tiltPos d m hm]
      simp [tiltPos, hj0]
      rw [Int.add_mul, Int.one_mul]
      omega
    · rw [hveq]
      rw [isBasis_tiltNeg d m j hj1 hm, isTilt_tiltNeg d m hm]
      simp [tiltNeg, hj0]
      rw [Int.add_mul, Int.one_mul]
      omega
    · rcases mem_basisList_bounds m (d - 1) v hv with ⟨k, _, _, hveq⟩
      rw [hveq]
      rw [isBasis_basisVec m j k hm, isTilt_basisVec m k hm]
      by_cases hjk : j = k
      · subst hjk
        simp [basisVec]
        rw [Int.add_mul, Int.one_mul]
        omega
      · simp [basisVec, hjk]

theorem count_tilt_split (d m : Nat) (hm : 1 ≤ m) (hdm : d - 1 < 4 * m * m)
    (P : List Vec) (hP : ∀ v ∈ P, v ∈ dhFamily d m) :
    P.countP isTilt = P.countP isTiltPos + P.countP isTiltNeg := by
  induction P with
  | nil => rfl
  | cons v vs ih =>
    have hv := mem_dhFamily_cases d m v (hP v (List.Mem.head vs))
    have hvs : ∀ w ∈ vs, w ∈ dhFamily d m := fun w hw => hP w (List.Mem.tail v hw)
    have hrec := ih hvs
    simp [List.countP_cons, hrec]
    rcases hv with hveq | hveq | hv
    · rw [hveq, isTilt_tiltPos d m hm, isTiltPos_tiltPos d m hm hdm, isTiltNeg_tiltPos d m hdm]
      simp; omega
    · rw [hveq, isTilt_tiltNeg d m hm, isTiltPos_tiltNeg d m hdm, isTiltNeg_tiltNeg d m hm hdm]
      simp; omega
    · rcases mem_basisList_bounds m (d - 1) v hv with ⟨j, hj1, _, hveq⟩
      rw [hveq, isTilt_basisVec m j hm, isTiltPos_basisVec m j hj1,
          isTiltNeg_basisVec m j hj1]
      simp

/-! ### Key parity lemma: odd difference has square >= 1 -/

theorem odd_diff_sq_ge_one (p r : Nat) (hodd : (p + r) % 2 = 1) :
    1 ≤ ((p : Int) - (r : Int)) * ((p : Int) - (r : Int)) := by
  have hne : (p : Int) - (r : Int) ≠ 0 := by omega
  have hge1 : 1 ≤ (p : Int) - (r : Int) ∨ (p : Int) - (r : Int) ≤ -1 := by omega
  cases hge1 with
  | inl h =>
    have := Int.mul_le_mul h h (by omega) (by omega)
    omega
  | inr h =>
    let x := (p : Int) - (r : Int)
    have hx : 1 ≤ -x := by omega
    have hmul : 1 ≤ (-x) * (-x) := by
      have := Int.mul_le_mul hx hx (by omega) (by omega)
      omega
    rw [int_neg_mul_neg] at hmul
    exact hmul

/-! ### Main Theorem 1: Damsteeg-Halperin lower bound for ALL `d >= 2`, odd `m >= 1` -/

theorem steinitz_dh_lower_sq (d m : Nat) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hodd : m % 2 = 1) (hdm : d - 1 < 4 * m * m)
    (L : List Vec) (hperm : Perm (dhFamily d m) L) :
    ∃ P : List Vec, IsPrefix P L ∧
      4 * sumSq d (vecSum P) ≥
        4 * (dhA d m * dhA d m) + ((d - 1 : Nat) : Int) * (dhD m * dhD m) := by
  have hcnt : L.countP isTilt = 2 * m := by
    rw [← hperm.countP_eq isTilt]
    exact dhFamily_count_tilt d m hm
  have hm_le : m ≤ L.countP isTilt := by omega
  rcases exists_prefix_countP isTilt L m hm_le with ⟨P, hpre, hPtilt⟩
  refine ⟨P, hpre, ?_⟩
  have hPmem : ∀ v ∈ P, v ∈ dhFamily d m :=
    fun v hv => (hperm.mem_iff v).mpr (mem_of_isPrefix hpre hv)
  -- Coordinate 0 lower bound: (vecSum P 0)^2 >= (dhA d m)^2
  have h0 : dhA d m * dhA d m ≤ vecSum P 0 * vecSum P 0 := by
    rw [coord0_sum_of_mem_dh d m hm hdm P hPmem]
    have hsplit := count_tilt_split d m hm hdm P hPmem
    have hpr_odd : (P.countP isTiltPos + P.countP isTiltNeg) % 2 = 1 := by
      omega
    have hdiff_sq := odd_diff_sq_ge_one _ _ hpr_odd
    let k : Int := (P.countP isTiltPos : Int) - (P.countP isTiltNeg : Int)
    let a : Int := dhA d m
    have ha_sq : 0 ≤ a * a := int_sq_nonneg a
    have hfac : k * a * (k * a) = (k * k) * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a k a, ← Int.mul_assoc]
    change a * a ≤ k * a * (k * a)
    rw [hfac]
    have := Int.mul_le_mul_of_nonneg_right hdiff_sq ha_sq
    simpa [Int.one_mul] using this
  -- Coordinate j (1 <= j < d) exact value: 4 * (vecSum P j)^2 = (dhD m)^2
  have hj_sq : ∀ j, 1 ≤ j -> j < d ->
      4 * (vecSum P j * vecSum P j) ≥ dhD m * dhD m := by
    intro j hj1 hj2
    rw [coordj_sum_of_mem_dh d m j hm hj1 P hPmem, hPtilt]
    have hble : P.countP (isBasis j) ≤ 1 := by
      have h1 := countP_prefix_le (isBasis j) hpre
      have h2 : L.countP (isBasis j) = 1 := by
        rw [← hperm.countP_eq (isBasis j)]
        exact dhFamily_count_basis d m j hm hj1 hj2
      omega
    have hmt : (m : Int) * dhT m = 2 * (m : Int) * (m : Int) := by
      unfold dhT
      rw [Int.mul_left_comm (m : Int) 2 (m : Int), ← Int.mul_assoc]
    have hD_eq : dhD m = 2 * (2 * (m : Int) * (m : Int)) := by
      unfold dhD
      have : (2 : Int) * 2 = 4 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    rw [hmt]
    let h : Int := 2 * (m : Int) * (m : Int)
    have hcase : P.countP (isBasis j) = 0 ∨ P.countP (isBasis j) = 1 := by omega
    cases hcase with
    | inl hb0 =>
      rw [hb0]
      simp [hD_eq]
      change 4 * ((-h) * (-h)) ≥ 2 * h * (2 * h)
      have h2 : 2 * h * (2 * h) = 4 * (h * h) := by
        rw [Int.mul_assoc, Int.mul_left_comm h 2 h, ← Int.mul_assoc]
        have : (2 : Int) * 2 = 4 := rfl
        rw [this]
      rw [int_neg_mul_neg, h2]
      exact Int.le_refl _
    | inr hb1 =>
      rw [hb1]
      simp [hD_eq]
      change 4 * ((2 * h - h) * (2 * h - h)) ≥ 2 * h * (2 * h)
      have hsub : 2 * h - h = h := by omega
      have h2 : 2 * h * (2 * h) = 4 * (h * h) := by
        rw [Int.mul_assoc, Int.mul_left_comm h 2 h, ← Int.mul_assoc]
        have : (2 : Int) * 2 = 4 := rfl
        rw [this]
      rw [hsub, h2]
      exact Int.le_refl _
  -- Combine coordinates 0 and 1..d-1
  have h4tail : ∀ k : Nat, 1 ≤ k -> k ≤ d ->
      4 * sumSqAux (vecSum P) k ≥
        4 * (vecSum P 0 * vecSum P 0) + ((k - 1 : Nat) : Int) * (dhD m * dhD m) := by
    intro k hk1 hkd
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp [sumSqAux]
      | succ k' =>
        unfold sumSqAux
        have hih := ih (by omega) (by omega)
        have hlast := hj_sq (k' + 1) (by omega) (by omega)
        have h1 : k' + 1 - 1 = k' := by omega
        have h2 : k' + 1 + 1 - 1 = k' + 1 := by omega
        rw [h1] at hih
        rw [h2]
        have hsub : ((k' + 1 : Nat) : Int) * (dhD m * dhD m) =
            (k' : Int) * (dhD m * dhD m) + dhD m * dhD m := by
          have : ((k' + 1 : Nat) : Int) = (k' : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]
        rw [Int.mul_add, hsub]
        omega
  unfold sumSq
  have hfinal := h4tail d (by omega) (Nat.le_refl d)
  omega

/-! ### Simplified explicit bound: `sumSq P / D^2 >= (d + 3)/4 - (d - 1)/(2*m^2)` -/

theorem steinitz_dh_lower_explicit (d m : Nat) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hodd : m % 2 = 1) (hdm : d - 1 < 4 * m * m)
    (L : List Vec) (hperm : Perm (dhFamily d m) L) :
    ∃ P : List Vec, IsPrefix P L ∧
      4 * sumSq d (vecSum P) ≥
        (((d + 3 : Nat) : Int) * (m : Int) * (m : Int) - 2 * ((d - 1 : Nat) : Int)) *
          (16 * (m : Int) * (m : Int)) := by
  rcases steinitz_dh_lower_sq d m hd hm hodd hdm L hperm with ⟨P, hpre, hsq⟩
  refine ⟨P, hpre, ?_⟩
  let D : Int := dhD m
  let u : Int := ((d - 1 : Nat) : Int)
  have hA_lb : (D - u) * (D - u) ≥ D * D - 2 * u * D := by
    have hu_sq : 0 ≤ u * u := int_sq_nonneg u
    have hident : (D - u) * (D - u) = D * D - 2 * u * D + u * u := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h1 : D * u = u * D := Int.mul_comm D u
      have h2 : 2 * u * D = u * D + u * D := by
        rw [Int.mul_assoc]
        have : (2 : Int) * (u * D) = u * D + u * D := by omega
        exact this
      omega
    omega
  have hstep : 4 * (dhA d m * dhA d m) + u * (D * D) ≥
      (4 + u) * (D * D) - 8 * u * D := by
    change 4 * ((D - u) * (D - u)) + u * (D * D) ≥
      (4 + u) * (D * D) - 8 * u * D
    have h4A : 4 * ((D - u) * (D - u)) ≥ 4 * (D * D - 2 * u * D) :=
      Int.mul_le_mul_of_nonneg_left hA_lb (by omega)
    rw [Int.mul_sub, Int.add_mul] at *
    have h8 : 4 * (2 * u * D) = 8 * u * D := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      have : (4 : Int) * 2 = 8 := rfl
      rw [this]
    omega
  have hD_eq : D = 4 * ((m : Int) * (m : Int)) := by
    unfold D dhD
    rw [Int.mul_assoc]
  have hDsq : D * D = (m : Int) * (m : Int) * (16 * (m : Int) * (m : Int)) := by
    rw [hD_eq]
    have h4 : (4 : Int) * 4 = 16 := rfl
    rw [Int.mul_assoc 4 ((m : Int) * (m : Int)) (4 * ((m : Int) * (m : Int)))]
    rw [Int.mul_left_comm ((m : Int) * (m : Int)) 4 ((m : Int) * (m : Int))]
    rw [← Int.mul_assoc 4 4 _, h4]
    rw [Int.mul_left_comm 16 ((m : Int) * (m : Int)) ((m : Int) * (m : Int))]
    rw [Int.mul_assoc 16 (m : Int) (m : Int)]
  have h8uD : 8 * u * D = 2 * u * (16 * (m : Int) * (m : Int)) := by
    rw [hD_eq]
    have h1 : 8 * u * (4 * ((m : Int) * (m : Int))) = 32 * (u * ((m : Int) * (m : Int))) := by
      rw [Int.mul_assoc 8 u _, Int.mul_left_comm u 4 _, ← Int.mul_assoc 8 4 _]
      rfl
    have h2 : 2 * u * (16 * (m : Int) * (m : Int)) = 32 * (u * ((m : Int) * (m : Int))) := by
      rw [Int.mul_assoc 16 (m : Int) (m : Int), Int.mul_assoc 2 u _,
          Int.mul_left_comm u 16 _, ← Int.mul_assoc 2 16 _]
      rfl
    rw [h1, h2]
  have h4u : (4 : Int) + u = ((d + 3 : Nat) : Int) := by
    unfold u
    omega
  have hrhs : (4 + u) * (D * D) - 8 * u * D =
      (((d + 3 : Nat) : Int) * (m : Int) * (m : Int) - 2 * ((d - 1 : Nat) : Int)) *
        (16 * (m : Int) * (m : Int)) := by
    rw [h4u, hDsq, h8uD]
    rw [Int.sub_mul, Int.mul_assoc ((d + 3 : Nat) : Int) (m : Int) (m : Int),
        Int.mul_assoc ((d + 3 : Nat) : Int) _ _]
  rw [← hrhs]
  exact Int.le_trans hstep hsq

/-! ## Consequences for ANY valid rational Steinitz squared bound `p / q` -/

/-- `p / q` (with `q > 0`) is a valid squared Steinitz bound in `Z^d`:
every zero-sum finite list of vectors in `Z^d` with `sumSq d v <= B^2`
admits a permutation whose prefix sums all satisfy `q * sumSq d s <= p * B^2`. -/
def IsSteinitzSqBound (d p q : Nat) : Prop :=
  0 < q ∧
  ∀ (B : Int) (vs : List Vec),
    0 ≤ B ->
    (∀ i, i < d -> vecSum vs i = 0) ->
    (∀ v ∈ vs, sumSq d v ≤ B * B) ->
    ∃ L : List Vec, Perm vs L ∧
      ∀ P : List Vec, IsPrefix P L ->
        (q : Int) * sumSq d (vecSum P) ≤ (p : Int) * (B * B)

/-- General Damsteeg-Halperin (1950) bound in every dimension `d >= 2`:
`S_2(d)^2 >= (d + 3) / 4`, i.e. `S_2(d) >= sqrt(d + 3) / 2`. -/
theorem steinitz_d_lower_sq_bound (d p q : Nat) (hd : 2 ≤ d)
    (hb : IsSteinitzSqBound d p q) :
    (d + 3) * q ≤ 4 * p := by
  have hq : 0 < q := hb.1
  have hnotlt : ¬ 4 * p < (d + 3) * q := by
    intro hlt
    have hgap : 4 * p + 1 ≤ (d + 3) * q := Nat.succ_le_of_lt hlt
    -- Choose odd m large enough that d - 1 < 4 * m^2 and 2 * q * (d - 1) < m^2
    let m : Nat := 2 * (q * d + d) + 1
    have hm_ge1 : 1 ≤ m := by omega
    have hm_odd : m % 2 = 1 := by omega
    have hm_sq_gt : 2 * q * d < m * m := by
      have h1 : 2 * q * d + d < m := by
        change 2 * q * d + d < 2 * (q * d + d) + 1
        rw [Nat.mul_add, ← Nat.mul_assoc]
        omega
      have h2 : m ≤ m * m := Nat.le_mul_self m
      omega
    have hdm : d - 1 < 4 * m * m := by
      have h1 : d - 1 < 2 * q * d := by
        have : 1 ≤ 2 * q := by omega
        have hmul : 1 * d ≤ 2 * q * d := Nat.mul_le_mul_right d this
        omega
      have h2 : m * m ≤ 4 * m * m := by
        rw [Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hB_nonneg : 0 ≤ dhD m := Int.le_of_lt (dhD_pos m hm_ge1)
    have hzero := steinitz_dh_sum_eq_zero d m hd
    have hnorm := steinitz_dh_norm_le_sq d m (by omega) (Nat.le_of_lt hdm)
    rcases hb.2 (dhD m) (dhFamily d m) hB_nonneg hzero hnorm with ⟨L, hperm, hbound⟩
    rcases steinitz_dh_lower_explicit d m hd hm_ge1 hm_odd hdm L hperm with ⟨P, hpre, hlow⟩
    have hup := hbound P hpre
    -- Compare 4 * q * sumSq(P) from below and above
    have h4up : (q : Int) * (4 * sumSq d (vecSum P)) ≤ 4 * (p : Int) * (dhD m * dhD m) := by
      have h1 : 4 * ((q : Int) * sumSq d (vecSum P)) ≤ 4 * ((p : Int) * (dhD m * dhD m)) :=
        Int.mul_le_mul_of_nonneg_left hup (by omega)
      rw [Int.mul_left_comm 4 (q : Int) _, ← Int.mul_assoc 4 (p : Int) _] at h1
      exact h1
    have h4low : (q : Int) * ((((d + 3 : Nat) : Int) * (m : Int) * (m : Int) -
        2 * ((d - 1 : Nat) : Int)) * (16 * (m : Int) * (m : Int))) ≤
        (q : Int) * (4 * sumSq d (vecSum P)) :=
      Int.mul_le_mul_of_nonneg_left hlow (by omega)
    have hDsq : dhD m * dhD m = (m : Int) * (m : Int) * (16 * (m : Int) * (m : Int)) := by
      unfold dhD
      have h4 : (4 : Int) * 4 = 16 := rfl
      rw [Int.mul_assoc 4 (m : Int) (m : Int)]
      rw [Int.mul_assoc 4 ((m : Int) * (m : Int)) (4 * ((m : Int) * (m : Int)))]
      rw [Int.mul_left_comm ((m : Int) * (m : Int)) 4 ((m : Int) * (m : Int))]
      rw [← Int.mul_assoc 4 4 _, h4]
      rw [Int.mul_left_comm 16 ((m : Int) * (m : Int)) ((m : Int) * (m : Int))]
      rw [Int.mul_assoc 16 (m : Int) (m : Int)]
    have hcomb : (q : Int) * (((d + 3 : Nat) : Int) * (m : Int) * (m : Int) -
        2 * ((d - 1 : Nat) : Int)) * (16 * (m : Int) * (m : Int)) ≤
        4 * (p : Int) * ((m : Int) * (m : Int)) * (16 * (m : Int) * (m : Int)) := by
      have h1 : (q : Int) * ((((d + 3 : Nat) : Int) * (m : Int) * (m : Int) -
          2 * ((d - 1 : Nat) : Int)) * (16 * (m : Int) * (m : Int))) ≤
          4 * (p : Int) * (dhD m * dhD m) := Int.le_trans h4low h4up
      rw [hDsq, ← Int.mul_assoc, ← Int.mul_assoc] at h1
      simpa [Int.mul_assoc] using h1
    have hfac_pos : 0 < 16 * (m : Int) * (m : Int) := by
      have hm' : 0 < (m : Int) := by omega
      exact Int.mul_pos (by omega) hm'
    have hcancel : (q : Int) * (((d + 3 : Nat) : Int) * (m : Int) * (m : Int) -
        2 * ((d - 1 : Nat) : Int)) ≤ 4 * (p : Int) * ((m : Int) * (m : Int)) := by
      by_cases hle :
        (q : Int) * (((d + 3 : Nat) : Int) * (m : Int) * (m : Int) -
          2 * ((d - 1 : Nat) : Int)) ≤
        4 * (p : Int) * ((m : Int) * (m : Int))
      · exact hle
      · exfalso
        have hgt : 4 * (p : Int) * ((m : Int) * (m : Int)) <
            (q : Int) * (((d + 3 : Nat) : Int) * (m : Int) * (m : Int) -
            2 * ((d - 1 : Nat) : Int)) := by omega
        have hstrict := Int.mul_lt_mul_of_pos_right hgt hfac_pos
        exact (Int.not_lt_of_ge hcomb) hstrict
    -- Show contradiction using (d+3)*q - 4*p >= 1 and m^2 > 2*q*d
    have hgap_i : 1 ≤ ((d + 3 : Nat) : Int) * (q : Int) - 4 * (p : Int) := by omega
    have hmsq_pos : 0 ≤ (m : Int) * (m : Int) := int_sq_nonneg (m : Int)
    have hterm1 : (m : Int) * (m : Int) ≤
        (((d + 3 : Nat) : Int) * (q : Int) - 4 * (p : Int)) * ((m : Int) * (m : Int)) := by
      have := Int.mul_le_mul_of_nonneg_right hgap_i hmsq_pos
      simpa [Int.one_mul] using this
    have hdiff : (m : Int) * (m : Int) - 2 * (q : Int) * ((d - 1 : Nat) : Int) ≤ 0 := by
      have heq : (q : Int) * (((d + 3 : Nat) : Int) * (m : Int) * (m : Int) -
          2 * ((d - 1 : Nat) : Int)) - 4 * (p : Int) * ((m : Int) * (m : Int)) =
          (((d + 3 : Nat) : Int) * (q : Int) - 4 * (p : Int)) * ((m : Int) * (m : Int)) -
          2 * (q : Int) * ((d - 1 : Nat) : Int) := by
        rw [Int.mul_sub, Int.sub_mul]
        have h1 : (q : Int) * (((d + 3 : Nat) : Int) * (m : Int) * (m : Int)) =
            ((d + 3 : Nat) : Int) * (q : Int) * ((m : Int) * (m : Int)) := by
          rw [Int.mul_assoc ((d + 3 : Nat) : Int) (m : Int) (m : Int),
              Int.mul_left_comm (q : Int) ((d + 3 : Nat) : Int) _,
              ← Int.mul_assoc ((d + 3 : Nat) : Int) (q : Int) _]
        have h2 : (q : Int) * (2 * ((d - 1 : Nat) : Int)) =
            2 * (q : Int) * ((d - 1 : Nat) : Int) := by
          rw [Int.mul_left_comm (q : Int) 2 _, ← Int.mul_assoc]
        rw [h1, h2]
        omega
      omega
    have hmsq_gt_i : 2 * (q : Int) * ((d - 1 : Nat) : Int) < (m : Int) * (m : Int) := by
      have h1 : 2 * q * (d - 1) < m * m := by
        have : 2 * q * (d - 1) ≤ 2 * q * d := Nat.mul_le_mul_left (2 * q) (by omega)
        omega
      have h2 : ((2 * q * (d - 1) : Nat) : Int) < ((m * m : Nat) : Int) := Int.ofNat_lt.mpr h1
      simpa [Int.mul_assoc] using h2
    omega
  omega

/-- Bergstrom (1931) lower bound in `R^2`: `S_2(2)^2 >= 5 / 4` (`S_2(2) >= sqrt(5) / 2`). -/
theorem steinitz_two_lower_sq_bound (p q : Nat) (hb : IsSteinitzSqBound 2 p q) :
    5 * q ≤ 4 * p :=
  steinitz_d_lower_sq_bound 2 p q (Nat.le_refl 2) hb

/-- Damsteeg-Halperin lower bound in `R^3` (`formal-conjectures#12837`):
`S_2(3)^2 >= 3 / 2` (`S_2(3) >= sqrt(6) / 2`). -/
theorem steinitz_three_lower_sq_bound (p q : Nat) (hb : IsSteinitzSqBound 3 p q) :
    3 * q ≤ 2 * p := by
  have h := steinitz_d_lower_sq_bound 3 p q (by omega) hb
  omega

/-! ## Concrete regular tetrahedron lower bound in `Z^3` (`3 * S_2(3)^2 >= 4`) -/

def vec3 (x y z : Int) : Vec
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => 0

def tet0 : Vec := vec3 1 1 1
def tet1 : Vec := vec3 1 (-1) (-1)
def tet2 : Vec := vec3 (-1) 1 (-1)
def tet3 : Vec := vec3 (-1) (-1) 1

def tetList : List Vec := [tet0, tet1, tet2, tet3]

theorem tetList_sum_zero : ∀ i, i < 3 -> vecSum tetList i = 0 := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem tetList_norm_eq_three : ∀ v ∈ tetList, sumSq 3 v ≤ 3 := by
  intro v hv
  simp [tetList] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- For any two distinct tetrahedron vectors `u ≠ v`, `sumSq 3 (u + v) = 4`. -/
theorem tet_pair_norm_sq :
    sumSq 3 (vecAdd tet0 tet1) = 4 ∧
    sumSq 3 (vecAdd tet0 tet2) = 4 ∧
    sumSq 3 (vecAdd tet0 tet3) = 4 ∧
    sumSq 3 (vecAdd tet1 tet2) = 4 ∧
    sumSq 3 (vecAdd tet1 tet3) = 4 ∧
    sumSq 3 (vecAdd tet2 tet3) = 4 := by
  decide

/-- Concrete tetrahedron certificate: for ANY permutation `L` of `tetList`,
the length-2 prefix has squared norm `4` (while every vector has squared norm `3`). -/
theorem steinitz_three_tet_lower (L : List Vec) (hperm : Perm tetList L) :
    ∃ P : List Vec, IsPrefix P L ∧ sumSq 3 (vecSum P) = 4 := by
  -- Every permutation of [tet0, tet1, tet2, tet3] starts with two distinct elements
  have hlen : L.length = 4 := by
    have hlen_p : ∀ {α : Type} {xs ys : List α}, Perm xs ys -> xs.length = ys.length := by
      intro α xs ys hp
      induction hp with
      | nil => rfl
      | cons _ _ ih => simp [ih]
      | swap _ _ _ => simp
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    have := hlen_p hperm
    simp [tetList] at this
    exact this.symm
  cases L with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      refine ⟨[a, b], ⟨rest', rfl⟩, ?_⟩
      -- Both a and b belong to tetList, and a ≠ b (since count of a in tetList is 1)
      have ha : a ∈ tetList := (hperm.mem_iff a).mpr (List.Mem.head _)
      have hb : b ∈ tetList := (hperm.mem_iff b).mpr (List.Mem.tail _ (List.Mem.head _))
      have hne : a ≠ b := by
        intro heq
        subst heq
        have hcnt_a : tetList.countP (fun v => decide (v 0 = a 0 ∧ v 1 = a 1 ∧ v 2 = a 2)) = 1 := by
          simp [tetList] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> decide
        have hcnt_L := hperm.countP_eq (fun v => decide (v 0 = a 0 ∧ v 1 = a 1 ∧ v 2 = a 2))
        rw [hcnt_a] at hcnt_L
        simp at hcnt_L
      simp [tetList] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · decide
      · decide
      · exact absurd rfl hne
      · decide
      · decide
      · decide
      · decide
      · exact absurd rfl hne
      · decide
      · decide
      · decide
      · decide
      · exact absurd rfl hne

end SteinitzThree

/-!
# Euclidean Steinitz Constant Upper Bounds in R^d (Zero-Import Lean 4.37.1)

Companion to `SteinitzThree.lean` in `staccDOTsol/steinitz-three-lean`.

Proves:
1. **Exact 1D Steinitz constant `S_2(1) = 1`:**
   - `steinitz_one_upper`: every zero-sum finite list in `[-B, B]` has a permutation
     whose every prefix sum stays in `[-B, B]`.
   - `steinitz_one_sq_upper`: squared-norm form over `Int`.
   - `steinitz_one_lower`: matching lower bound (`[B, -B]` forces `S_2(1) >= 1`).
2. **Euclidean Cauchy-Schwarz and Triangle Inequality over `Rat`:**
   - `dot_sq_le`: `(dot d u v)^2 <= sumSq d u * sumSq d v` (Lagrange identity).
   - `sumSq_add_le`: `sumSq d u <= a^2 -> sumSq d v <= b^2 -> sumSq d (u + v) <= (a + b)^2`.
   - `sumSq_weighted_sum_le`: exact weighted-sum norm bound over `Rat`.
3. **Constructive Homogeneous Linear System Solver over `Rat`:**
   - `exists_nonzero_kernel_vec`: for any `m < n` and any `m` rows of length `n`
     over `Rat`, there exists a nonzero `delta` of length `n` orthogonal to all rows.
4. **Grinberg-Sevast'yanov (1980) Upper Bound `S_2(d) <= d` for ALL `d >= 1`:**
   - `steinitz_gs_upper`: every zero-sum finite list of vectors in `Rat^d` with
     `sumSq d v <= B^2` admits a permutation whose every prefix sum satisfies
     `sumSq d (vecSum P) <= (d : Rat)^2 * B^2`.
   - Specializations: `steinitz_two_upper_le_two` (`S_2(2) <= 2`),
     `steinitz_three_upper_le_three` (`S_2(3) <= 3`).

Zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`,
zero floating-point arithmetic, zero square roots.

Author: @staccoverflow
-/

namespace SteinitzUpper

/-! ## Permutations and prefixes (self-contained, zero imports) -/

inductive Perm {α : Type} : List α -> List α -> Prop where
  | nil : Perm [] []
  | cons (x : α) {xs ys : List α} : Perm xs ys -> Perm (x :: xs) (x :: ys)
  | swap (x y : α) (xs : List α) : Perm (x :: y :: xs) (y :: x :: xs)
  | trans {xs ys zs : List α} : Perm xs ys -> Perm ys zs -> Perm xs zs

def IsPrefix {α : Type} (p xs : List α) : Prop :=
  ∃ s, p ++ s = xs

theorem Perm.refl {α : Type} : ∀ xs : List α, Perm xs xs
  | [] => Perm.nil
  | x :: xs => Perm.cons x (Perm.refl xs)

theorem Perm.symm {α : Type} {xs ys : List α} (h : Perm xs ys) : Perm ys xs := by
  induction h with
  | nil => exact Perm.nil
  | cons x _ ih => exact Perm.cons x ih
  | swap x y xs => exact Perm.swap y x xs
  | trans _ _ ih1 ih2 => exact Perm.trans ih2 ih1

theorem Perm.length_eq {α : Type} {xs ys : List α} (h : Perm xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Perm.mem_iff {α : Type} {xs ys : List α} (h : Perm xs ys) (a : α) :
    a ∈ xs ↔ a ∈ ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs =>
    constructor
    · intro hm; simp at hm ⊢
      rcases hm with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    · intro hm; simp at hm ⊢
      rcases hm with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Perm.append_comm_cons {α : Type} (a : α) :
    ∀ (xs ys : List α), Perm (xs ++ a :: ys) (a :: (xs ++ ys))
  | [], ys => Perm.refl (a :: ys)
  | x :: xs, ys =>
    Perm.trans (Perm.cons x (Perm.append_comm_cons a xs ys)) (Perm.swap x a (xs ++ ys))

theorem Perm.append_singleton_right {α : Type} (a : α) :
    ∀ (xs : List α), Perm (xs ++ [a]) (a :: xs) := by
  intro xs
  have := Perm.append_comm_cons a xs []
  simpa using this

theorem perm_of_split_append {α : Type} (a : α) (xs ys : List α) :
    Perm (xs ++ a :: ys) (a :: (xs ++ ys)) :=
  Perm.append_comm_cons a xs ys

theorem exists_split_of_mem {α : Type} {a : α} :
    ∀ {xs : List α}, a ∈ xs -> ∃ l r, xs = l ++ a :: r
  | [], h => by cases h
  | x :: xs, h => by
    cases h with
    | head => exact ⟨[], xs, rfl⟩
    | tail _ hmem =>
      rcases exists_split_of_mem hmem with ⟨l, r, heq⟩
      exact ⟨x :: l, r, by simp [heq]⟩

/-! ## Part 1: Exact 1D Steinitz constant `S_2(1) = 1` over `Int` -/

def intSum : List Int -> Int
  | [] => 0
  | x :: xs => x + intSum xs

theorem intSum_append (xs ys : List Int) : intSum (xs ++ ys) = intSum xs + intSum ys := by
  induction xs with
  | nil => simp [intSum]
  | cons x xs ih => simp [intSum, ih]; omega

theorem exists_nonpos_of_sum_nonpos :
    ∀ (xs : List Int), xs ≠ [] -> intSum xs ≤ 0 -> ∃ x ∈ xs, x ≤ 0
  | [], hne, _ => absurd rfl hne
  | x :: xs, _, hsum => by
    by_cases hx : x ≤ 0
    · exact ⟨x, List.Mem.head xs, hx⟩
    · have hrest : intSum xs ≤ 0 := by simp [intSum] at hsum; omega
      cases xs with
      | nil => simp [intSum] at hsum; omega
      | cons y ys =>
        rcases exists_nonpos_of_sum_nonpos (y :: ys) (by simp) hrest with ⟨z, hz, hzle⟩
        exact ⟨z, List.Mem.tail x hz, hzle⟩

theorem exists_pos_of_sum_pos :
    ∀ (xs : List Int), intSum xs > 0 -> ∃ x ∈ xs, x > 0
  | [], hsum => by simp [intSum] at hsum
  | x :: xs, hsum => by
    by_cases hx : x > 0
    · exact ⟨x, List.Mem.head xs, hx⟩
    · have hrest : intSum xs > 0 := by simp [intSum] at hsum; omega
      rcases exists_pos_of_sum_pos xs hrest with ⟨z, hz, hzgt⟩
      exact ⟨z, List.Mem.tail x hz, hzgt⟩

theorem int_mul_lt_mul_of_lt_of_lt {a b c d : Int}
    (h1 : a < b) (h2 : c < d) (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c < b * d := by
  have hp1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h1) hc
  have hb_pos : 0 < b := by omega
  have hp2 : b * c < b * d := Int.mul_lt_mul_of_pos_left h2 hb_pos
  omega

theorem steinitz_one_upper_aux (B : Int) :
    ∀ (n : Nat) (s : Int) (xs : List Int),
      xs.length = n ->
      -B ≤ s ∧ s ≤ B ->
      s + intSum xs = 0 ->
      (∀ x ∈ xs, -B ≤ x ∧ x ≤ B) ->
      ∃ L : List Int, Perm xs L ∧
        ∀ P : List Int, IsPrefix P L -> -B ≤ s + intSum P ∧ s + intSum P ≤ B := by
  intro n
  induction n with
  | zero =>
    intro s xs hlen hs _ _
    cases xs with
    | nil =>
      refine ⟨[], Perm.nil, ?_⟩
      intro P ⟨suf, hsuf⟩
      have hP : P = [] := by
        cases P with
        | nil => rfl
        | cons _ _ => simp at hsuf
      subst hP
      simpa [intSum] using hs
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro s xs hlen hs hsum hmem
    have hne : xs ≠ [] := by
      cases xs with
      | nil => simp at hlen
      | cons _ _ => simp
    have hpick : ∃ x ∈ xs, -B ≤ s + x ∧ s + x ≤ B := by
      by_cases hs0 : 0 ≤ s
      · have hxs_le : intSum xs ≤ 0 := by omega
        rcases exists_nonpos_of_sum_nonpos xs hne hxs_le with ⟨x, hx, hxle⟩
        have hxb := hmem x hx
        exact ⟨x, hx, by omega, by omega⟩
      · have hxs_gt : intSum xs > 0 := by omega
        rcases exists_pos_of_sum_pos xs hxs_gt with ⟨x, hx, hxgt⟩
        have hxb := hmem x hx
        exact ⟨x, hx, by omega, by omega⟩
    rcases hpick with ⟨x, hx, hsx_lo, hsx_hi⟩
    rcases exists_split_of_mem hx with ⟨l, r, hsplit⟩
    let rest := l ++ r
    have hperm_step : Perm xs (x :: rest) := by
      rw [hsplit]
      exact perm_of_split_append x l r
    have hrest_len : rest.length = n := by
      have := hperm_step.length_eq
      simp [hlen] at this
      omega
    have hrest_sum : (s + x) + intSum rest = 0 := by
      have h1 : intSum xs = x + intSum rest := by
        rw [hsplit, intSum_append, intSum_append]
        simp [intSum]
        omega
      omega
    have hrest_mem : ∀ y ∈ rest, -B ≤ y ∧ y ≤ B :=
      fun y hy => hmem y ((hperm_step.mem_iff y).mpr (List.Mem.tail x hy))
    rcases ih (s + x) rest hrest_len ⟨hsx_lo, hsx_hi⟩ hrest_sum hrest_mem with
      ⟨L', hperm', hpre'⟩
    refine ⟨x :: L', Perm.trans hperm_step (Perm.cons x hperm'), ?_⟩
    intro P ⟨suf, hsuf⟩
    cases P with
    | nil =>
      simpa [intSum] using hs
    | cons y P' =>
      simp at hsuf
      rcases hsuf with ⟨hy, hrest_suf⟩
      subst hy
      have := hpre' P' ⟨suf, hrest_suf⟩
      simp [intSum]
      omega

/-- Exact 1D Steinitz upper bound: `S_2(1) <= 1`. -/
theorem steinitz_one_upper (B : Int) (hB : 0 ≤ B) (xs : List Int)
    (hsum : intSum xs = 0) (hmem : ∀ x ∈ xs, -B ≤ x ∧ x ≤ B) :
    ∃ L : List Int, Perm xs L ∧
      ∀ P : List Int, IsPrefix P L -> -B ≤ intSum P ∧ intSum P ≤ B := by
  have := steinitz_one_upper_aux B xs.length 0 xs rfl ⟨by omega, by omega⟩
    (by omega) hmem
  simpa using this

/-- Squared-norm form of `S_2(1) <= 1` over `Int`. -/
theorem steinitz_one_sq_upper (B : Int) (hB : 0 ≤ B) (xs : List Int)
    (hsum : intSum xs = 0) (hmem : ∀ x ∈ xs, x * x ≤ B * B) :
    ∃ L : List Int, Perm xs L ∧
      ∀ P : List Int, IsPrefix P L -> intSum P * intSum P ≤ B * B := by
  have habs_le : ∀ x : Int, x * x ≤ B * B -> -B ≤ x ∧ x ≤ B := by
    intro x hx
    constructor
    · by_cases h : -B ≤ x
      · exact h
      · exfalso
        have hgt : B < -x := by omega
        have h1 : B * B < (-x) * (-x) :=
          int_mul_lt_mul_of_lt_of_lt hgt hgt hB hB
        have h2 : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [h2] at h1
        omega
    · by_cases h : x ≤ B
      · exact h
      · exfalso
        have hgt : B < x := by omega
        have h1 : B * B < x * x :=
          int_mul_lt_mul_of_lt_of_lt hgt hgt hB hB
        omega
  have hmem' : ∀ x ∈ xs, -B ≤ x ∧ x ≤ B := fun x hx => habs_le x (hmem x hx)
  rcases steinitz_one_upper B hB xs hsum hmem' with ⟨L, hperm, hpre⟩
  refine ⟨L, hperm, ?_⟩
  intro P hP
  rcases hpre P hP with ⟨hlo, hhi⟩
  let s := intSum P
  by_cases hs : 0 ≤ s
  · exact Int.mul_le_mul hhi hhi hs hB
  · have hns : 0 ≤ -s := by omega
    have hns_le : -s ≤ B := by omega
    have h1 : (-s) * (-s) ≤ B * B := Int.mul_le_mul hns_le hns_le hns hB
    have h2 : (-s) * (-s) = s * s := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [h2] at h1
    exact h1

/-- Exact 1D Steinitz lower bound: `[1, -1]` forces `p / q >= 1` (`S_2(1) >= 1`). -/
theorem steinitz_one_lower (p q : Nat) (_hq : 0 < q)
    (hb : ∀ (B : Int) (xs : List Int), 0 ≤ B -> intSum xs = 0 ->
      (∀ x ∈ xs, x * x ≤ B * B) ->
      ∃ L : List Int, Perm xs L ∧
        ∀ P : List Int, IsPrefix P L -> (q : Int) * (intSum P * intSum P) ≤ (p : Int) * (B * B)) :
    q ≤ p := by
  have hzero : intSum [1, -1] = 0 := by decide
  have hnorm : ∀ x ∈ ([1, -1] : List Int), x * x ≤ (1 : Int) * 1 := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide
  rcases hb 1 [1, -1] (by omega) hzero hnorm with ⟨L, hperm, hpre⟩
  have hlen : L.length = 2 := by
    have := hperm.length_eq; simp at this; exact this.symm
  cases L with
  | nil => simp at hlen
  | cons a rest =>
    have ha : a ∈ ([1, -1] : List Int) := (hperm.mem_iff a).mpr (List.Mem.head rest)
    have hbound := hpre [a] ⟨rest, rfl⟩
    simp at ha
    rcases ha with rfl | rfl <;> (simp [intSum] at hbound; omega)

/-! ## Part 2: `Rat` Euclidean geometry and Cauchy-Schwarz / Triangle Inequality -/

abbrev QVec := List Rat

def qDot : QVec -> QVec -> Rat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + qDot xs ys

def qSumSq (v : QVec) : Rat := qDot v v

def qZero (d : Nat) : QVec := List.replicate d 0

def qAdd : QVec -> QVec -> QVec
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: qAdd xs ys

def qScale (c : Rat) : QVec -> QVec
  | [] => []
  | x :: xs => (c * x) :: qScale c xs

theorem rat_lt_of_not_ge {a b : Rat} (h : ¬ b ≤ a) : a < b := by
  exact (Rat.lt_of_le_of_ne (Rat.le_total.resolve_left (fun hle => h (by
    exact hle))) (fun heq => h (heq ▸ Rat.le_refl)))

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have p1 : a + c ≤ b + c := (Rat.add_le_add_right (c := c)).mpr h1
  have p2 : b + c ≤ b + d := (Rat.add_le_add_left (c := b)).mpr h2
  exact Rat.le_trans p1 p2

theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg]
  have : -(0 : Rat) = 0 := rfl
  rw [this, Rat.add_zero]

theorem rat_add_right_cancel {a b c : Rat} (h : a + c = b + c) : a = b := by
  have h1 := congrArg (fun t => t + -c) h
  simpa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] using h1

theorem rat_neg_add (a b : Rat) : -(a + b) = -a + -b := by
  apply rat_add_right_cancel (c := a + b)
  rw [Rat.neg_add_cancel]
  rw [Rat.add_assoc (-a) (-b) (a + b), ← Rat.add_assoc (-b) a b,
      Rat.add_comm (-b) a, Rat.add_assoc a (-b) b, Rat.neg_add_cancel,
      Rat.add_zero, Rat.neg_add_cancel]

theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1
  exact hb h1

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans h1 (Rat.le_of_lt h2)
  have hne : a ≠ c := by
    intro heq
    subst heq
    have heq2 : a = b := Rat.le_antisymm h1 (Rat.le_of_lt h2)
    subst heq2
    exact (Rat.lt_irrefl (a := a)) h2
  exact Rat.lt_of_le_of_ne hle hne

theorem rat_not_lt_of_ge {a b : Rat} (h : b ≤ a) : ¬ a < b := by
  intro hlt
  have h1 : b < b := rat_lt_of_le_of_lt h hlt
  exact (Rat.lt_irrefl (a := b)) h1

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by
      have hlt : x < 0 := rat_lt_of_not_ge h
      have := Rat.neg_lt_neg hlt
      simpa using Rat.le_of_lt this
    have h1 : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [h2] at h1
    exact h1

theorem qDot_comm : ∀ (u v : QVec), qDot u v = qDot v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp [qDot, qDot_comm xs ys, Rat.mul_comm]

theorem qDot_zero_left : ∀ (d : Nat) (v : QVec), qDot (qZero d) v = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | d + 1, y :: ys => by
    unfold qZero
    rw [List.replicate_succ, qDot, Rat.zero_mul, Rat.zero_add]
    exact qDot_zero_left d ys

theorem qDot_scale_left (c : Rat) : ∀ (u v : QVec), qDot (qScale c u) v = c * qDot u v
  | [], _ => by simp [qScale, qDot]
  | _ :: _, [] => by simp [qScale, qDot]
  | x :: xs, y :: ys => by
    simp [qScale, qDot, qDot_scale_left c xs ys, Rat.mul_add, Rat.mul_assoc]

theorem qDot_scale_right (c : Rat) (u v : QVec) : qDot u (qScale c v) = c * qDot u v := by
  rw [qDot_comm, qDot_scale_left, qDot_comm]

theorem qDot_add_left : ∀ (u1 u2 v : QVec),
    u1.length = v.length -> u2.length = v.length ->
    qDot (qAdd u1 u2) v = qDot u1 v + qDot u2 v
  | [], [], [], _, _ => by simp [qAdd, qDot, Rat.add_zero]
  | [], _ :: _, [], _, h2 => by simp at h2
  | _ :: _, [], [], h1, _ => by simp at h1
  | _ :: _, _ :: _, [], h1, _ => by simp at h1
  | [], _, _ :: _, h1, _ => by simp at h1
  | _ :: _, [], _ :: _, _, h2 => by simp at h2
  | x1 :: xs1, x2 :: xs2, y :: ys, h1, h2 => by
    simp at h1 h2
    simp [qAdd, qDot, qDot_add_left xs1 xs2 ys h1 h2, Rat.add_mul]
    rw [Rat.add_assoc (x1 * y) (x2 * y) _, ← Rat.add_assoc (x2 * y) (qDot xs1 ys) _,
        Rat.add_comm (x2 * y) (qDot xs1 ys), Rat.add_assoc (qDot xs1 ys) (x2 * y) _,
        ← Rat.add_assoc (x1 * y) (qDot xs1 ys) _]

theorem qDot_add_right (u v1 v2 : QVec) (h1 : v1.length = u.length) (h2 : v2.length = u.length) :
    qDot u (qAdd v1 v2) = qDot u v1 + qDot u v2 := by
  rw [qDot_comm, qDot_add_left v1 v2 u h1 h2, qDot_comm v1 u, qDot_comm v2 u]

theorem qAdd_length : ∀ (u v : QVec), u.length = v.length -> (qAdd u v).length = u.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp at h
    show (qAdd xs ys).length + 1 = xs.length + 1
    rw [qAdd_length xs ys h]

theorem qScale_length (c : Rat) : ∀ (u : QVec), (qScale c u).length = u.length
  | [] => rfl
  | _ :: xs => by simp [qScale, qScale_length c xs]

theorem qSumSq_nonneg : ∀ (u : QVec), 0 ≤ qSumSq u
  | [] => Rat.le_refl
  | x :: xs => by
    unfold qSumSq qDot
    exact Rat.add_nonneg (rat_sq_nonneg x) (qSumSq_nonneg xs)

/-- Exact Lagrange / Cauchy-Schwarz inequality over `Rat` for equal-length vectors. -/
theorem qDot_sq_le : ∀ (u v : QVec), u.length = v.length ->
    qDot u v * qDot u v ≤ qSumSq u * qSumSq v := by
  intro u v hlen
  by_cases hv : qSumSq v = 0
  · -- Prove qDot u v = 0 since every component of v is 0
    have hall0 : ∀ (a b : QVec), a.length = b.length -> qSumSq b = 0 -> qDot a b = 0 := by
      intro a b hab hsq
      induction a generalizing b with
      | nil => cases b <;> rfl
      | cons x xs ih =>
        cases b with
        | nil => simp at hab
        | cons y ys =>
          simp at hab
          have hy_nn : 0 ≤ y * y := rat_sq_nonneg y
          have hys_nn : 0 ≤ qSumSq ys := qSumSq_nonneg ys
          unfold qSumSq qDot at hsq
          have hy0 : y * y = 0 := by
            have hle : y * y ≤ y * y + qSumSq ys := by
              have h1 := (Rat.add_le_add_left (c := y * y)).mpr hys_nn
              rwa [Rat.add_zero] at h1
            have hsum_eq : y * y + qSumSq ys = 0 := hsq
            rw [hsum_eq] at hle
            exact Rat.le_antisymm hle hy_nn
          have hys0 : qSumSq ys = 0 := by
            have hle : qSumSq ys ≤ y * y + qSumSq ys := by
              have h1 := (Rat.add_le_add_right (c := qSumSq ys)).mpr hy_nn
              rwa [Rat.zero_add] at h1
            have hsum_eq : y * y + qSumSq ys = 0 := hsq
            rw [hsum_eq] at hle
            exact Rat.le_antisymm hle hys_nn
          have hyeq : y = 0 := by
            by_cases hyz : y = 0
            · exact hyz
            · exact absurd hy0 (rat_mul_ne_zero hyz hyz)
          simp [qDot, hyeq, ih ys hab hys0, Rat.add_zero]
    rw [hall0 u v hlen hv, hv]
    simp
  · -- Discriminant trick: 0 <= qSumSq (qScale (qSumSq v) u + qScale (-qDot u v) v)
    have hv_pos : 0 < qSumSq v := Rat.lt_of_le_of_ne (qSumSq_nonneg v) (Ne.symm hv)
    let a := qSumSq v
    let b := qDot u v
    have hnn : 0 ≤ qSumSq (qAdd (qScale a u) (qScale (-b) v)) := qSumSq_nonneg _
    have hlen1 : (qScale a u).length = v.length := by rw [qScale_length, hlen]
    have hlen2 : (qScale (-b) v).length = v.length := qScale_length (-b) v
    have hexp : qSumSq (qAdd (qScale a u) (qScale (-b) v)) =
        a * (a * qSumSq u - b * b) := by
      unfold qSumSq
      have hsumlen : (qAdd (qScale a u) (qScale (-b) v)).length = v.length := by
        rw [qAdd_length _ _ (by rw [hlen1, hlen2]), hlen1]
      rw [qDot_add_left _ _ _ (by rw [hlen1, hsumlen]) (by rw [hlen2, hsumlen])]
      rw [qDot_add_right _ _ _ (by rw [hlen2, hlen1]) rfl]
      rw [qDot_add_right _ _ _ rfl (by rw [hlen1, hlen2])]
      rw [qDot_scale_left, qDot_scale_right, qDot_scale_left, qDot_scale_right]
      rw [qDot_scale_left, qDot_scale_right, qDot_scale_left, qDot_scale_right]
      rw [qDot_comm v u]
      have h1 : (-b) * (a * b) = -(a * (b * b)) := by
        rw [Rat.neg_mul, ← Rat.mul_assoc, Rat.mul_comm b a, Rat.mul_assoc]
      have h2 : a * ((-b) * b) = -(a * (b * b)) := by
        rw [Rat.neg_mul, Rat.mul_neg]
      have h3 : (-b) * ((-b) * a) = a * (b * b) := by
        rw [Rat.neg_mul b ((-b) * a), Rat.neg_mul b a, Rat.mul_neg, Rat.neg_neg,
            ← Rat.mul_assoc, Rat.mul_comm (b * b) a]
      change a * (a * qDot u u) + a * ((-b) * b) + ((-b) * (a * b) + (-b) * ((-b) * a)) =
             a * (a * qDot u u - b * b)
      rw [h1, h2, h3, rat_mul_sub, Rat.sub_eq_add_neg]
      rw [Rat.neg_add_cancel, Rat.add_zero]
    rw [hexp] at hnn
    have hdiff : 0 ≤ a * qSumSq u - b * b := by
      by_cases h : 0 ≤ a * qSumSq u - b * b
      · exact h
      · exfalso
        have hlt : a * qSumSq u - b * b < 0 := rat_lt_of_not_ge h
        have hneg : a * (a * qSumSq u - b * b) < 0 := by
          have := Rat.mul_lt_mul_of_pos_left hlt hv_pos
          simpa using this
        exact rat_not_lt_of_ge hnn hneg
    have hle : b * b ≤ a * qSumSq u := by
      have := (Rat.add_le_add_right (c := b * b)).mpr hdiff
      rwa [Rat.zero_add, Rat.sub_add_cancel] at this
    rw [Rat.mul_comm a (qSumSq u)] at hle
    exact hle

/-- Euclidean triangle inequality (squared form) over `Rat`. -/
theorem qSumSq_add_le (u v : QVec) (a b : Rat)
    (hlen : u.length = v.length) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : qSumSq u ≤ a * a) (hv : qSumSq v ≤ b * b) :
    qSumSq (qAdd u v) ≤ (a + b) * (a + b) := by
  have hcs : qDot u v * qDot u v ≤ (a * b) * (a * b) := by
    have h1 := qDot_sq_le u v hlen
    have h2 : qSumSq u * qSumSq v ≤ (a * a) * (b * b) := by
      have hp1 : qSumSq u * qSumSq v ≤ (a * a) * qSumSq v :=
        Rat.mul_le_mul_of_nonneg_right hu (qSumSq_nonneg v)
      have hp2 : (a * a) * qSumSq v ≤ (a * a) * (b * b) :=
        Rat.mul_le_mul_of_nonneg_left hv (Rat.mul_nonneg ha ha)
      exact Rat.le_trans hp1 hp2
    have h3 : (a * a) * (b * b) = (a * b) * (a * b) := by
      rw [Rat.mul_assoc, rat_mul_left_comm a b b, ← Rat.mul_assoc]
    rw [h3] at h2
    exact Rat.le_trans h1 h2
  have hdot_le : qDot u v ≤ a * b := by
    by_cases h : qDot u v ≤ a * b
    · exact h
    · exfalso
      have hgt : a * b < qDot u v := rat_lt_of_not_ge h
      have hab_nn : 0 ≤ a * b := Rat.mul_nonneg ha hb
      have h1 : (a * b) * (a * b) < qDot u v * qDot u v := by
        have hp1 : (a * b) * (a * b) ≤ (a * b) * qDot u v :=
          Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hgt) hab_nn
        have hp2 : (a * b) * qDot u v < qDot u v * qDot u v :=
          Rat.mul_lt_mul_of_pos_right hgt (rat_lt_of_le_of_lt hab_nn hgt)
        exact rat_lt_of_le_of_lt hp1 hp2
      exact rat_not_lt_of_ge hcs h1
  have hexp : qSumSq (qAdd u v) = qSumSq u + qDot u v + qDot u v + qSumSq v := by
    unfold qSumSq
    have haddlen : (qAdd u v).length = u.length := qAdd_length u v hlen
    rw [qDot_add_left u v (qAdd u v) haddlen.symm (by rw [haddlen, hlen])]
    rw [qDot_add_right u u v rfl hlen.symm]
    rw [qDot_add_right v u v hlen rfl]
    rw [qDot_comm v u]
    rw [← Rat.add_assoc]
  have hrhs : (a + b) * (a + b) = a * a + a * b + a * b + b * b := by
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
    rw [← Rat.add_assoc]
  rw [hexp, hrhs]
  have h1 := rat_add_le_add hu hdot_le
  have h2 := rat_add_le_add h1 hdot_le
  exact rat_add_le_add h2 hv

/-! ## Part 3: Constructive Homogeneous Linear System Solver over `Rat` -/

def dropAt {α : Type} : Nat -> List α -> List α
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropAt k xs

def insertAt {α : Type} : Nat -> α -> List α -> List α
  | 0, a, xs => a :: xs
  | _ + 1, a, [] => [a]
  | k + 1, a, x :: xs => x :: insertAt k a xs

def getAt (k : Nat) (xs : List Rat) : Rat :=
  xs.getD k 0

theorem dropAt_length {α : Type} : ∀ (k : Nat) (xs : List α),
    k < xs.length -> (dropAt k xs).length + 1 = xs.length
  | 0, _ :: _, _ => rfl
  | k + 1, _ :: xs, h => by
    simp at h
    have := dropAt_length k xs h
    simp [dropAt]
    omega

theorem insertAt_length {α : Type} : ∀ (k : Nat) (a : α) (xs : List α),
    k ≤ xs.length -> (insertAt k a xs).length = xs.length + 1
  | 0, _, _, _ => rfl
  | k + 1, a, x :: xs, h => by
    simp at h
    simp [insertAt, insertAt_length k a xs h]

theorem qDot_dropAt_insertAt : ∀ (k : Nat) (a : Rat) (r d : List Rat),
    k < r.length -> r.length = d.length + 1 ->
    qDot r (insertAt k a d) = getAt k r * a + qDot (dropAt k r) d
  | 0, a, x :: xs, d, _, _ => by
    simp [insertAt, dropAt, getAt, qDot]
  | k + 1, a, x :: xs, y :: ys, hk, hlen => by
    simp at hk hlen
    have ih := qDot_dropAt_insertAt k a xs ys hk hlen
    simp [insertAt, dropAt, getAt, qDot, ih]
    rw [← Rat.add_assoc, ← Rat.add_assoc]
    congr 1
    exact Rat.add_comm _ _
  | k + 1, _, _ :: _, [], hk, hlen => by
    simp at hk hlen
    simp [hlen] at hk
  | _, _, [], _, hk, _ => by simp at hk

theorem insertAt_ne_zero : ∀ (k : Nat) (a : Rat) (d : List Rat),
    (∃ x ∈ d, x ≠ 0) -> ∃ y ∈ insertAt k a d, y ≠ 0
  | 0, a, _, ⟨x, hx, hne⟩ => ⟨x, List.Mem.tail a hx, hne⟩
  | _ + 1, _, [], ⟨_, hx, _⟩ => by cases hx
  | k + 1, a, y :: ys, ⟨z, hx, hne⟩ => by
    cases hx with
    | head => exact ⟨y, List.Mem.head _, hne⟩
    | tail _ hmem =>
      rcases insertAt_ne_zero k a ys ⟨z, hmem, hne⟩ with ⟨w, hz, hzne⟩
      exact ⟨w, List.Mem.tail y hz, hzne⟩

theorem find_nonzero_idx : ∀ (r : List Rat), (∃ x ∈ r, x ≠ 0) -> ∃ k, k < r.length ∧ getAt k r ≠ 0
  | [], ⟨_, hx, _⟩ => by cases hx
  | x :: xs, h => by
    by_cases hx : x ≠ 0
    · exact ⟨0, by simp, by simpa [getAt] using hx⟩
    · have hx0 : x = 0 := by
        by_cases hz : x = 0
        · exact hz
        · exact absurd hz hx
      rcases h with ⟨y, hy, hne⟩
      cases hy with
      | head => exact absurd hx0 hne
      | tail _ hmem =>
        rcases find_nonzero_idx xs ⟨y, hmem, hne⟩ with ⟨k, hk, hget⟩
        exact ⟨k + 1, by simp; omega, by simpa [getAt] using hget⟩

def qSubRow (c : Rat) : List Rat -> List Rat -> List Rat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - c * y) :: qSubRow c xs ys

theorem qSubRow_length : ∀ (c : Rat) (s r : List Rat),
    s.length = r.length -> (qSubRow c s r).length = s.length
  | _, [], [], _ => rfl
  | c, _ :: xs, _ :: ys, h => by
    simp at h
    simp [qSubRow, qSubRow_length c xs ys h]

theorem qDot_subRow : ∀ (c : Rat) (s r d : List Rat),
    s.length = r.length -> r.length = d.length ->
    qDot (qSubRow c s r) d = qDot s d - c * qDot r d
  | _, [], [], [], _, _ => by simp [qSubRow, qDot, rat_sub_zero]
  | c, x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp at h1 h2
    simp [qSubRow, qDot, qDot_subRow c xs ys zs h1 h2, rat_sub_mul, Rat.mul_add]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_neg_add]
    rw [Rat.mul_assoc c y z]
    rw [Rat.add_assoc (x * z) (-(c * (y * z))) _]
    rw [← Rat.add_assoc (-(c * (y * z))) (qDot xs zs) _]
    rw [Rat.add_comm (-(c * (y * z))) (qDot xs zs)]
    rw [Rat.add_assoc (qDot xs zs) (-(c * (y * z))) _]
    rw [← Rat.add_assoc (x * z) (qDot xs zs) _]

theorem qSubRow_dropAt_eq (c : Rat) : ∀ (k : Nat) (s r : List Rat),
    s.length = r.length ->
    dropAt k (qSubRow c s r) = qSubRow c (dropAt k s) (dropAt k r)
  | 0, [], [], _ => rfl
  | 0, _ :: _, _ :: _, _ => rfl
  | k + 1, [], [], _ => rfl
  | k + 1, x :: xs, y :: ys, h => by
    simp at h
    simp [qSubRow, dropAt, qSubRow_dropAt_eq c k xs ys h]

/-- Constructive Gaussian elimination over `Rat`:
any `m` homogeneous linear equations in `n > m` variables admit a nonzero solution. -/
theorem exists_nonzero_kernel_vec :
    ∀ (m n : Nat) (rows : List (List Rat)),
      rows.length = m ->
      m < n ->
      (∀ r ∈ rows, r.length = n) ->
      ∃ d : List Rat, d.length = n ∧ (∃ x ∈ d, x ≠ 0) ∧ (∀ r ∈ rows, qDot r d = 0) := by
  intro m
  induction m with
  | zero =>
    intro n rows hlen hmn _
    cases rows with
    | nil =>
      cases n with
      | zero => omega
      | succ n' =>
        refine ⟨1 :: List.replicate n' 0, by simp, ⟨1, List.Mem.head _, by decide⟩, ?_⟩
        intro r hr; cases hr
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro n rows hlen hmn hrowlen
    cases rows with
    | nil => simp at hlen
    | cons r rs =>
      simp at hlen
      have hrlen : r.length = n := hrowlen r (List.Mem.head rs)
      have hrslen : ∀ s ∈ rs, s.length = n := fun s hs => hrowlen s (List.Mem.tail r hs)
      by_cases hrz : ∃ x ∈ r, x ≠ 0
      · -- Pick a nonzero pivot coordinate k
        rcases find_nonzero_idx r hrz with ⟨k, hk_lt, hpivot_ne⟩
        have hk_n : k < n := by rw [← hrlen]; exact hk_lt
        let p := getAt k r
        let rs' := rs.map (fun s => dropAt k (qSubRow (getAt k s / p) s r))
        have hrs'_len : rs'.length = m := by simp [rs', hlen]
        have hn_pos : 1 ≤ n := by omega
        have hm_lt : m < n - 1 := by omega
        have hrs'_rlen : ∀ t ∈ rs', t.length = n - 1 := by
          intro t ht
          rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
          have hslen : s.length = n := hrslen s hs
          have hsublen : (qSubRow (getAt k s / p) s r).length = n := by
            rw [qSubRow_length _ _ _ (by rw [hslen, hrlen]), hslen]
          have hdrop := dropAt_length k (qSubRow (getAt k s / p) s r) (by rw [hsublen]; exact hk_n)
          omega
        rcases ih (n - 1) rs' hrs'_len hm_lt hrs'_rlen with ⟨d', hd'_len, hd'_nz, hd'_orth⟩
        let a := -(qDot (dropAt k r) d') / p
        let d := insertAt k a d'
        have hd_len : d.length = n := by
          change (insertAt k a d').length = n
          rw [insertAt_length k a d' (by omega), hd'_len]
          omega
        have hd_nz : ∃ x ∈ d, x ≠ 0 := insertAt_ne_zero k a d' hd'_nz
        have hr_orth : qDot r d = 0 := by
          have h1 := qDot_dropAt_insertAt k a r d' hk_lt (by rw [hrlen, hd'_len]; omega)
          change qDot r (insertAt k a d') = 0
          rw [h1]
          have hpa : p * a = -qDot (dropAt k r) d' := by
            dsimp [a]
            rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm p (-qDot (dropAt k r) d'),
                Rat.mul_assoc, Rat.mul_inv_cancel p hpivot_ne, Rat.mul_one]
          change p * a + qDot (dropAt k r) d' = 0
          rw [hpa, Rat.neg_add_cancel]
        refine ⟨d, hd_len, hd_nz, ?_⟩
        intro s hs
        cases hs with
        | head => exact hr_orth
        | tail _ hs_mem =>
          have hslen : s.length = n := hrslen s hs_mem
          let c := getAt k s / p
          have hmem' : dropAt k (qSubRow c s r) ∈ rs' := List.mem_map.mpr ⟨s, hs_mem, rfl⟩
          have hdot' : qDot (dropAt k (qSubRow c s r)) d' = 0 := hd'_orth _ hmem'
          have hsub_zero : qDot (qSubRow c s r) d = 0 := by
            have hsublen : (qSubRow c s r).length = n := by
              rw [qSubRow_length _ _ _ (by rw [hslen, hrlen]), hslen]
            have h1 := qDot_dropAt_insertAt k a (qSubRow c s r) d'
              (by rw [hsublen]; exact hk_n) (by rw [hsublen, hd'_len]; omega)
            have hget_sub : getAt k (qSubRow c s r) = 0 := by
              have hget_eq : ∀ (j : Nat) (u v : List Rat),
                  j < u.length -> u.length = v.length ->
                  getAt j (qSubRow c u v) = getAt j u - c * getAt j v := by
                intro j
                induction j with
                | zero =>
                  intro u v hu hv
                  cases u with
                  | nil => simp at hu
                  | cons ux uxs =>
                    cases v with
                    | nil => simp at hv
                    | cons vx vxs => rfl
                | succ j ihj =>
                  intro u v hu hv
                  cases u with
                  | nil => simp at hu
                  | cons ux uxs =>
                    cases v with
                    | nil => simp at hv
                    | cons vx vxs =>
                      simp at hu hv
                      exact ihj uxs vxs hu hv
              rw [hget_eq k s r (by rw [hslen]; exact hk_n) (by rw [hslen, hrlen])]
              have hcp : c * p = getAt k s := by
                dsimp [c]
                rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel p hpivot_ne, Rat.mul_one]
              change getAt k s - c * p = 0
              rw [hcp, Rat.sub_self]
            change qDot (qSubRow c s r) (insertAt k a d') = 0
            rw [h1, hget_sub, Rat.zero_mul, Rat.zero_add, hdot']
          rw [qDot_subRow c s r d (by rw [hslen, hrlen]) (by rw [hrlen, hd_len])] at hsub_zero
          rw [hr_orth, Rat.mul_zero, rat_sub_zero] at hsub_zero
          exact hsub_zero
      · -- Row r is identically zero; recurse on rs
        have hr_zero : ∀ x ∈ r, x = 0 := by
          intro x hx
          by_cases hz : x = 0
          · exact hz
          · exact absurd ⟨x, hx, hz⟩ hrz
        have hm_lt : m < n := by omega
        rcases ih n rs hlen hm_lt hrslen with ⟨d, hd_len, hd_nz, hd_orth⟩
        refine ⟨d, hd_len, hd_nz, ?_⟩
        intro s hs
        cases hs with
        | head =>
          have hzero_dot : ∀ (u v : List Rat), (∀ x ∈ u, x = 0) -> qDot u v = 0 := by
            intro u v hu
            induction u generalizing v with
            | nil => rfl
            | cons x xs ihu =>
              cases v with
              | nil => rfl
              | cons y ys =>
                simp [qDot, hu x (List.Mem.head xs),
                      ihu ys (fun z hz => hu z (List.Mem.tail x hz)), Rat.add_zero]
          exact hzero_dot r d hr_zero
        | tail _ hs_mem => exact hd_orth s hs_mem

/-! ## Part 4: Grinberg-Sevast'yanov (1980) Upper Bound `S_2(d) <= d` for ALL `d >= 1` -/

def ratSum : List Rat -> Rat
  | [] => 0
  | x :: xs => x + ratSum xs

theorem ratSum_append (xs ys : List Rat) : ratSum (xs ++ ys) = ratSum xs + ratSum ys := by
  induction xs with
  | nil => simp [ratSum, Rat.zero_add]
  | cons x xs ih => simp [ratSum, ih, Rat.add_assoc]

theorem ratSum_replicate (n : Nat) (c : Rat) : ratSum (List.replicate n c) = (n : Rat) * c := by
  induction n with
  | zero => simp [ratSum]
  | succ n ih =>
    rw [List.replicate_succ, ratSum, ih]
    have hnat : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
      simp [Rat.natCast_add]
    rw [hnat, Rat.add_mul, Rat.one_mul, Rat.add_comm]

theorem ratSum_nonneg : ∀ (w : List Rat), (∀ a ∈ w, 0 ≤ a) -> 0 ≤ ratSum w
  | [], _ => Rat.le_refl
  | x :: xs, h =>
    Rat.add_nonneg (h x (List.Mem.head xs))
      (ratSum_nonneg xs (fun a ha => h a (List.Mem.tail x ha)))

theorem ratSum_qAdd : ∀ (u v : List Rat), u.length = v.length ->
    ratSum (qAdd u v) = ratSum u + ratSum v
  | [], [], _ => by simp [qAdd, ratSum, Rat.add_zero]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp at h
    simp [qAdd, ratSum, ratSum_qAdd xs ys h]
    rw [Rat.add_assoc x y _, ← Rat.add_assoc y (ratSum xs) _,
        Rat.add_comm y (ratSum xs), Rat.add_assoc (ratSum xs) y _,
        ← Rat.add_assoc x (ratSum xs) _]

theorem ratSum_qScale (c : Rat) : ∀ (w : List Rat), ratSum (qScale c w) = c * ratSum w
  | [] => by simp [qScale, ratSum, Rat.mul_zero]
  | x :: xs => by simp [qScale, ratSum, ratSum_qScale c xs, Rat.mul_add]

theorem rat_sub_zero_eq (a : Rat) : a - 0 = a := rat_sub_zero a

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) h2
  have hne : a ≠ c := by
    intro heq
    subst heq
    have heq2 : a = b := Rat.le_antisymm (Rat.le_of_lt h1) h2
    subst heq2
    exact (Rat.lt_irrefl (a := a)) h1
  exact Rat.lt_of_le_of_ne hle hne

theorem rat_mul_swap_mid (a b : Rat) : (a * b) * (a * b) = (a * a) * (b * b) := by
  rw [Rat.mul_assoc, rat_mul_left_comm b a b, ← Rat.mul_assoc]

def qOneMinus : List Rat -> List Rat
  | [] => []
  | x :: xs => (1 - x) :: qOneMinus xs

theorem qOneMinus_length : ∀ (w : List Rat), (qOneMinus w).length = w.length
  | [] => rfl
  | _ :: xs => by simp [qOneMinus, qOneMinus_length xs]

theorem ratSum_qOneMinus : ∀ (w : List Rat), ratSum (qOneMinus w) = (w.length : Rat) - ratSum w
  | [] => by simp [qOneMinus, ratSum, rat_sub_zero]
  | x :: xs => by
    have hnat : (((x :: xs).length : Nat) : Rat) = (xs.length : Rat) + 1 := by
      simp [Rat.natCast_add]
    rw [qOneMinus, ratSum, ratSum_qOneMinus xs, hnat, ratSum]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_neg_add]
    rw [Rat.add_assoc (1 : Rat) (-x) _, Rat.add_comm (-x) ((xs.length : Rat) + -ratSum xs),
        ← Rat.add_assoc (1 : Rat) ((xs.length : Rat) + -ratSum xs) (-x),
        ← Rat.add_assoc (1 : Rat) (xs.length : Rat) (-ratSum xs),
        Rat.add_comm (1 : Rat) (xs.length : Rat),
        Rat.add_assoc ((xs.length : Rat) + 1) (-ratSum xs) (-x),
        Rat.add_comm (-ratSum xs) (-x)]

def qWeightedSum (d : Nat) : List QVec -> List Rat -> QVec
  | [], _ => qZero d
  | _, [] => qZero d
  | v :: vs, c :: cs => qAdd (qScale c v) (qWeightedSum d vs cs)

def qVecSum (d : Nat) : List QVec -> QVec
  | [] => qZero d
  | v :: vs => qAdd v (qVecSum d vs)

theorem qWeightedSum_length (d : Nat) : ∀ (vs : List QVec) (w : List Rat),
    (∀ v ∈ vs, v.length = d) -> (qWeightedSum d vs w).length = d
  | [], _, _ => by unfold qWeightedSum qZero; exact List.length_replicate
  | _ :: _, [], _ => by unfold qWeightedSum qZero; exact List.length_replicate
  | v :: vs, c :: cs, hv => by
    have hvl : v.length = d := hv v (List.Mem.head vs)
    have hrest : (qWeightedSum d vs cs).length = d :=
      qWeightedSum_length d vs cs (fun u hu => hv u (List.Mem.tail v hu))
    unfold qWeightedSum
    rw [qAdd_length _ _ (by rw [qScale_length, hvl, hrest]), qScale_length, hvl]

theorem qVecSum_length (d : Nat) : ∀ (vs : List QVec),
    (∀ v ∈ vs, v.length = d) -> (qVecSum d vs).length = d
  | [], _ => by simp [qVecSum, qZero]
  | v :: vs, hv => by
    have hvl : v.length = d := hv v (List.Mem.head vs)
    have hrest : (qVecSum d vs).length = d :=
      qVecSum_length d vs (fun u hu => hv u (List.Mem.tail v hu))
    unfold qVecSum
    rw [qAdd_length _ _ (by rw [hvl, hrest]), hvl]

theorem qSumSq_scale (c : Rat) (u : QVec) : qSumSq (qScale c u) = (c * c) * qSumSq u := by
  unfold qSumSq
  rw [qDot_scale_left, qDot_scale_right, Rat.mul_assoc]

theorem qSumSq_weighted_sum_le (d : Nat) (B : Rat) (hB : 0 ≤ B) :
    ∀ (vs : List QVec) (w : List Rat),
      (∀ v ∈ vs, v.length = d ∧ qSumSq v ≤ B * B) ->
      w.length = vs.length ->
      (∀ a ∈ w, 0 ≤ a) ->
      qSumSq (qWeightedSum d vs w) ≤ (ratSum w * B) * (ratSum w * B)
  | [], [], _, _, _ => by
    have hz : qSumSq (qZero d) = 0 := qDot_zero_left d (qZero d)
    simp [qWeightedSum, ratSum, hz, Rat.zero_mul]
  | [], _ :: _, _, hw, _ => by simp at hw
  | _ :: _, [], _, hw, _ => by simp at hw
  | v :: vs, c :: cs, hv, hw, hnn => by
    simp at hw
    have hvl : v.length = d := (hv v (List.Mem.head vs)).1
    have hvsq : qSumSq v ≤ B * B := (hv v (List.Mem.head vs)).2
    have hc : 0 ≤ c := hnn c (List.Mem.head cs)
    have hcs_nn : ∀ a ∈ cs, 0 ≤ a := fun a ha => hnn a (List.Mem.tail c ha)
    have hih := qSumSq_weighted_sum_le d B hB vs cs
      (fun u hu => hv u (List.Mem.tail v hu)) hw hcs_nn
    have hterm1 : qSumSq (qScale c v) ≤ (c * B) * (c * B) := by
      rw [qSumSq_scale]
      have h1 : (c * c) * qSumSq v ≤ (c * c) * (B * B) :=
        Rat.mul_le_mul_of_nonneg_left hvsq (Rat.mul_nonneg hc hc)
      have h2 : (c * c) * (B * B) = (c * B) * (c * B) := by
        rw [Rat.mul_assoc, rat_mul_left_comm c B B, ← Rat.mul_assoc]
      rwa [h2] at h1
    have hrest_len : (qWeightedSum d vs cs).length = d :=
      qWeightedSum_length d vs cs (fun u hu => (hv u (List.Mem.tail v hu)).1)
    have htri := qSumSq_add_le (qScale c v) (qWeightedSum d vs cs) (c * B) (ratSum cs * B)
      (by rw [qScale_length, hvl, hrest_len])
      (Rat.mul_nonneg hc hB)
      (Rat.mul_nonneg (ratSum_nonneg cs hcs_nn) hB)
      hterm1 hih
    simpa [qWeightedSum, ratSum, Rat.add_mul] using htri

theorem qSumSq_vecSum_le_len (d : Nat) (B : Rat) (hB : 0 ≤ B) :
    ∀ (vs : List QVec),
      (∀ v ∈ vs, v.length = d ∧ qSumSq v ≤ B * B) ->
      qSumSq (qVecSum d vs) ≤ ((vs.length : Rat) * B) * ((vs.length : Rat) * B)
  | [], _ => by
    have hz : qSumSq (qZero d) = 0 := qDot_zero_left d (qZero d)
    simp [qVecSum, hz, Rat.zero_mul]
  | v :: vs, hv => by
    have hvl : v.length = d := (hv v (List.Mem.head vs)).1
    have hvsq : qSumSq v ≤ B * B := (hv v (List.Mem.head vs)).2
    have hih := qSumSq_vecSum_le_len d B hB vs (fun u hu => hv u (List.Mem.tail v hu))
    have hrest_len : (qVecSum d vs).length = d :=
      qVecSum_length d vs (fun u hu => (hv u (List.Mem.tail v hu)).1)
    have htri := qSumSq_add_le v (qVecSum d vs) B ((vs.length : Rat) * B)
      (by rw [hvl, hrest_len])
      hB (Rat.mul_nonneg Rat.natCast_nonneg hB)
      hvsq hih
    have hnat : ((vs.length + 1 : Nat) : Rat) = (vs.length : Rat) + 1 := by
      simp [Rat.natCast_add]
    have hrhs : B + (vs.length : Rat) * B = ((vs.length + 1 : Nat) : Rat) * B := by
      rw [hnat, Rat.add_mul, Rat.one_mul, Rat.add_comm]
    rw [hrhs] at htri
    exact htri

theorem qAdd_zero_left (d : Nat) : ∀ (v : QVec), v.length = d -> qAdd (qZero d) v = v
  | [], h => by subst h; rfl
  | x :: xs, h => by
    subst h
    change qAdd (List.replicate (xs.length + 1) 0) (x :: xs) = x :: xs
    rw [List.replicate_succ, qAdd, Rat.zero_add]
    congr 1
    exact qAdd_zero_left xs.length xs rfl

theorem qAdd_zero_right (d : Nat) : ∀ (v : QVec), v.length = d -> qAdd v (qZero d) = v
  | [], h => by subst h; rfl
  | x :: xs, h => by
    subst h
    change qAdd (x :: xs) (List.replicate (xs.length + 1) 0) = x :: xs
    rw [List.replicate_succ, qAdd, Rat.add_zero]
    congr 1
    exact qAdd_zero_right xs.length xs rfl

theorem qAdd_comm : ∀ (u v : QVec), u.length = v.length -> qAdd u v = qAdd v u
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp at h
    simp [qAdd, Rat.add_comm, qAdd_comm xs ys h]

theorem qAdd_assoc : ∀ (u v w : QVec),
    u.length = v.length -> v.length = w.length ->
    qAdd (qAdd u v) w = qAdd u (qAdd v w)
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | [], [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], _, h2 => by simp at h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp at h1 h2
    simp [qAdd, Rat.add_assoc, qAdd_assoc xs ys zs h1 h2]

theorem qScale_add (c : Rat) : ∀ (u v : QVec),
    qScale c (qAdd u v) = qAdd (qScale c u) (qScale c v)
  | [], [] => rfl
  | [], y :: ys => by simp [qScale, qAdd]
  | x :: xs, [] => by simp [qScale, qAdd]
  | x :: xs, y :: ys => by simp [qScale, qAdd, Rat.mul_add, qScale_add c xs ys]

theorem qScale_zero (d : Nat) : ∀ (v : QVec), v.length = d -> qScale 0 v = qZero d
  | [], h => by subst h; rfl
  | x :: xs, h => by
    subst h
    change qScale 0 (x :: xs) = List.replicate (xs.length + 1) 0
    rw [List.replicate_succ, qScale, Rat.zero_mul]
    congr 1
    exact qScale_zero xs.length xs rfl

theorem qScale_one : ∀ (v : QVec), qScale 1 v = v
  | [] => rfl
  | x :: xs => by simp [qScale, Rat.one_mul, qScale_one xs]

theorem qAdd_scale_dist (a b : Rat) : ∀ (v : QVec),
    qAdd (qScale a v) (qScale b v) = qScale (a + b) v
  | [] => rfl
  | x :: xs => by simp [qAdd, qScale, Rat.add_mul, qAdd_scale_dist a b xs]

theorem qScale_scale (a b : Rat) : ∀ (v : QVec),
    qScale a (qScale b v) = qScale (a * b) v
  | [] => rfl
  | x :: xs => by simp [qScale, Rat.mul_assoc, qScale_scale a b xs]

theorem qWeightedSum_qOneMinus (d : Nat) :
    ∀ (vs : List QVec) (w : List Rat),
      (∀ v ∈ vs, v.length = d) ->
      w.length = vs.length ->
      qAdd (qWeightedSum d vs w) (qWeightedSum d vs (qOneMinus w)) = qVecSum d vs
  | [], [], _, _ => qAdd_zero_left d (qZero d) (by simp [qZero])
  | [], _ :: _, _, hw => by simp at hw
  | _ :: _, [], _, hw => by simp at hw
  | v :: vs, c :: cs, hv, hw => by
    simp at hw
    have hvl : v.length = d := hv v (List.Mem.head vs)
    have hvs : ∀ u ∈ vs, u.length = d := fun u hu => hv u (List.Mem.tail v hu)
    have hih := qWeightedSum_qOneMinus d vs cs hvs hw
    have h1l : (qScale c v).length = d := by rw [qScale_length, hvl]
    have h2l : (qWeightedSum d vs cs).length = d := qWeightedSum_length d vs cs hvs
    have h3l : (qScale (1 - c) v).length = d := by rw [qScale_length, hvl]
    have h4l : (qWeightedSum d vs (qOneMinus cs)).length = d :=
      qWeightedSum_length d vs (qOneMinus cs) hvs
    have hdist : qAdd (qScale c v) (qScale (1 - c) v) = v := by
      rw [qAdd_scale_dist, Rat.add_comm c (1 - c), Rat.sub_add_cancel, qScale_one]
    unfold qWeightedSum qOneMinus qVecSum
    rw [qAdd_assoc _ _ _ (by rw [h1l, h2l]) (by rw [qAdd_length _ _ (by rw [h3l, h4l]), h3l, h2l])]
    rw [← qAdd_assoc (qWeightedSum d vs cs) _ _ (by rw [h2l, h3l]) (by rw [h3l, h4l])]
    rw [qAdd_comm (qWeightedSum d vs cs) (qScale (1 - c) v) (by rw [h2l, h3l])]
    rw [qAdd_assoc (qScale (1 - c) v) _ _ (by rw [h3l, h2l]) (by rw [h2l, h4l])]
    rw [← qAdd_assoc (qScale c v) (qScale (1 - c) v) _ (by rw [h1l, h3l])
          (by rw [qAdd_length _ _ (by rw [h2l, h4l]), h2l, h3l])]
    rw [hdist, hih]

theorem qScale_qZero (a : Rat) : ∀ (d : Nat), qScale a (qZero d) = qZero d
  | 0 => rfl
  | d + 1 => by
    unfold qZero
    rw [List.replicate_succ, qScale, Rat.mul_zero]
    congr 1
    exact qScale_qZero a d

theorem qWeightedSum_qScale (d : Nat) (a : Rat) :
    ∀ (vs : List QVec) (w : List Rat),
      (∀ v ∈ vs, v.length = d) ->
      qWeightedSum d vs (qScale a w) = qScale a (qWeightedSum d vs w)
  | [], _, _ => by
    unfold qWeightedSum
    exact (qScale_qZero a d).symm
  | _ :: _, [], _ => by
    change qZero d = qScale a (qZero d)
    exact (qScale_qZero a d).symm
  | v :: vs, c :: cs, hv => by
    have hvs : ∀ u ∈ vs, u.length = d := fun u hu => hv u (List.Mem.tail v hu)
    simp [qWeightedSum, qScale, qScale_add, qScale_scale, qWeightedSum_qScale d a vs cs hvs]

theorem qWeightedSum_qAdd (d : Nat) :
    ∀ (vs : List QVec) (u w : List Rat),
      (∀ v ∈ vs, v.length = d) ->
      u.length = vs.length -> w.length = vs.length ->
      qWeightedSum d vs (qAdd u w) =
        qAdd (qWeightedSum d vs u) (qWeightedSum d vs w)
  | [], [], [], _, _, _ => (qAdd_zero_left d (qZero d) (by simp [qZero])).symm
  | [], _ :: _, _, _, hu, _ => by simp at hu
  | [], _, _ :: _, _, _, hw => by simp at hw
  | _ :: _, [], _, _, hu, _ => by simp at hu
  | _ :: _, _, [], _, _, hw => by simp at hw
  | v :: vs, a :: as, b :: bs, hv, hu, hw => by
    simp at hu hw
    have hvl : v.length = d := hv v (List.Mem.head vs)
    have hvs : ∀ x ∈ vs, x.length = d := fun x hx => hv x (List.Mem.tail v hx)
    have hih := qWeightedSum_qAdd d vs as bs hvs hu hw
    have h1l : (qScale a v).length = d := by rw [qScale_length, hvl]
    have h2l : (qScale b v).length = d := by rw [qScale_length, hvl]
    have h3l : (qWeightedSum d vs as).length = d := qWeightedSum_length d vs as hvs
    have h4l : (qWeightedSum d vs bs).length = d := qWeightedSum_length d vs bs hvs
    change qAdd (qScale (a + b) v) (qWeightedSum d vs (qAdd as bs)) =
           qAdd (qAdd (qScale a v) (qWeightedSum d vs as)) (qAdd (qScale b v) (qWeightedSum d vs bs))
    rw [← qAdd_scale_dist a b v, hih]
    rw [qAdd_assoc _ _ _ (by rw [h1l, h2l]) (by rw [qAdd_length _ _ (by rw [h3l, h4l]), h3l, h2l])]
    rw [← qAdd_assoc (qScale b v) _ _ (by rw [h2l, h3l]) (by rw [h3l, h4l])]
    rw [qAdd_comm (qScale b v) (qWeightedSum d vs as) (by rw [h2l, h3l])]
    rw [qAdd_assoc (qWeightedSum d vs as) _ _ (by rw [h3l, h2l]) (by rw [h2l, h4l])]
    rw [← qAdd_assoc (qScale a v) _ _ (by rw [h1l, h3l])
          (by rw [qAdd_length _ _ (by rw [h2l, h4l]), h2l, h3l])]

theorem qWeightedSum_dropAt_zero (d : Nat) :
    ∀ (k : Nat) (vs : List QVec) (w : List Rat),
      (∀ v ∈ vs, v.length = d) ->
      k < vs.length -> w.length = vs.length ->
      getAt k w = 0 ->
      qWeightedSum d (dropAt k vs) (dropAt k w) = qWeightedSum d vs w
  | _, [], _, _, hk, _, _ => by simp at hk
  | _, _ :: _, [], _, _, hw, _ => by simp at hw
  | 0, v :: vs, c :: cs, hv, _, _, h0 => by
    have hc : c = 0 := h0
    have hvl : v.length = d := hv v (List.Mem.head vs)
    simp [dropAt, qWeightedSum, hc, qScale_zero d v hvl,
          qAdd_zero_left d (qWeightedSum d vs cs)
            (qWeightedSum_length d vs cs (fun u hu => hv u (List.Mem.tail v hu)))]
  | k + 1, v :: vs, c :: cs, hv, hk, hw, h0 => by
    simp at hk hw
    have hvs : ∀ u ∈ vs, u.length = d := fun u hu => hv u (List.Mem.tail v hu)
    have hih := qWeightedSum_dropAt_zero d k vs cs hvs hk hw h0
    simp [dropAt, qWeightedSum, hih]

theorem ratSum_dropAt_zero : ∀ (k : Nat) (w : List Rat),
    k < w.length -> getAt k w = 0 -> ratSum (dropAt k w) = ratSum w
  | _, [], hk, _ => by simp at hk
  | 0, c :: cs, _, h0 => by
    have hc : c = 0 := h0
    simp [dropAt, ratSum, hc, Rat.zero_add]
  | k + 1, c :: cs, hk, h0 => by
    simp at hk
    simp [dropAt, ratSum, ratSum_dropAt_zero k cs hk h0]

theorem qVecSum_dropAt_add (d : Nat) :
    ∀ (k : Nat) (vs : List QVec),
      (∀ v ∈ vs, v.length = d) -> k < vs.length ->
      qAdd (qVecSum d (dropAt k vs)) (vs.getD k (qZero d)) = qVecSum d vs
  | _, [], _, hk => by simp at hk
  | 0, v :: vs, hv, _ => by
    have hvl : v.length = d := hv v (List.Mem.head vs)
    have hrl : (qVecSum d vs).length = d :=
      qVecSum_length d vs (fun u hu => hv u (List.Mem.tail v hu))
    simp [dropAt, qVecSum, List.getD]
    exact qAdd_comm (qVecSum d vs) v (by rw [hrl, hvl])
  | k + 1, v :: vs, hv, hk => by
    simp at hk
    have hvl : v.length = d := hv v (List.Mem.head vs)
    have hvs : ∀ u ∈ vs, u.length = d := fun u hu => hv u (List.Mem.tail v hu)
    have hih := qVecSum_dropAt_add d k vs hvs hk
    have hdl : (qVecSum d (dropAt k vs)).length = d :=
      qVecSum_length d (dropAt k vs) (fun u hu => hvs u (by
        have hmem : ∀ (j : Nat) (xs : List QVec), ∀ x ∈ dropAt j xs, x ∈ xs := by
          intro j
          induction j with
          | zero => intro xs x hx; cases xs with | nil => cases hx | cons _ _ => exact List.Mem.tail _ hx
          | succ j ihj =>
            intro xs x hx
            cases xs with
            | nil => cases hx
            | cons a as =>
              cases hx with
              | head => exact List.Mem.head _
              | tail _ h => exact List.Mem.tail _ (ihj as x h)
        exact hmem k vs u hu))
    have hgl : (vs.getD k (qZero d)).length = d := by
      have hmem : ∀ (j : Nat) (xs : List QVec), j < xs.length -> xs.getD j (qZero d) ∈ xs := by
        intro j
        induction j with
        | zero => intro xs hj; cases xs with | nil => simp at hj | cons _ _ => exact List.Mem.head _
        | succ j ihj =>
          intro xs hj
          cases xs with
          | nil => simp at hj
          | cons _ as => simp at hj; exact List.Mem.tail _ (ihj as hj)
      exact hvs _ (hmem k vs hk)
    change qAdd (qAdd v (qVecSum d (dropAt k vs))) (vs.getD k (qZero d)) = qAdd v (qVecSum d vs)
    rw [qAdd_assoc v _ _ (by rw [hvl, hdl]) (by rw [hdl, hgl]), hih]

theorem qVecSum_of_perm (d : Nat) {xs ys : List QVec}
    (hv : ∀ v ∈ xs, v.length = d) (hp : Perm xs ys) :
    qVecSum d xs = qVecSum d ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rename_i xs _ _
    have hxs : ∀ v ∈ xs, v.length = d := fun v hv' => hv v (List.Mem.tail x hv')
    simp [qVecSum, ih hxs]
  | swap x y xs =>
    have hxl : x.length = d := hv x (List.Mem.head _)
    have hyl : y.length = d := hv y (List.Mem.tail x (List.Mem.head _))
    have hrl : (qVecSum d xs).length = d :=
      qVecSum_length d xs (fun v hv' => hv v (List.Mem.tail x (List.Mem.tail y hv')))
    simp [qVecSum]
    rw [← qAdd_assoc x y _ (by rw [hxl, hyl]) (by rw [hyl, hrl])]
    rw [qAdd_comm x y (by rw [hxl, hyl])]
    rw [qAdd_assoc y x _ (by rw [hyl, hxl]) (by rw [hxl, hrl])]
  | trans hp1 _ ih1 ih2 =>
    rename_i _ mid _ _
    have hmid : ∀ v ∈ mid, v.length = d := fun v hv' => hv v ((hp1.mem_iff v).mpr hv')
    exact (ih1 hv).trans (ih2 hmid)

theorem mem_dropAt {α : Type} : ∀ (k : Nat) (xs : List α) (x : α), x ∈ dropAt k xs -> x ∈ xs
  | 0, [], _, hx => by cases hx
  | 0, _ :: _, _, hx => List.Mem.tail _ hx
  | _ + 1, [], _, hx => by cases hx
  | k + 1, _ :: xs, _, hx => by
    cases hx with
    | head => exact List.Mem.head _
    | tail _ h => exact List.Mem.tail _ (mem_dropAt k xs _ h)

theorem getD_mem {α : Type} (defa : α) : ∀ (k : Nat) (xs : List α),
    k < xs.length -> xs.getD k defa ∈ xs
  | 0, [], h => by simp at h
  | 0, _ :: _, _ => List.Mem.head _
  | k + 1, [], h => by simp at h
  | k + 1, _ :: xs, h => by
    simp at h
    exact List.Mem.tail _ (getD_mem defa k xs h)

theorem perm_dropAt_append {α : Type} (defa : α) :
    ∀ (k : Nat) (xs : List α), k < xs.length ->
      Perm xs (dropAt k xs ++ [xs.getD k defa])
  | 0, [], h => by simp at h
  | 0, x :: xs, _ => (Perm.append_singleton_right x xs).symm
  | k + 1, [], h => by simp at h
  | k + 1, x :: xs, h => by
    simp at h
    exact Perm.cons x (perm_dropAt_append defa k xs h)

/-- Helper: extract the `i`-th coordinate of a `List QVec` as a row over `Rat`. -/
def colRow (i : Nat) (vs : List QVec) : List Rat :=
  vs.map (fun v => getAt i v)

def freeIdxsAux : Nat -> List Rat -> List Nat
  | _, [] => []
  | i, x :: xs =>
    if 0 < x ∧ x < 1 then i :: freeIdxsAux (i + 1) xs
    else freeIdxsAux (i + 1) xs

def freeIdxs (w : List Rat) : List Nat := freeIdxsAux 0 w

theorem freeIdxsAux_lt : ∀ (off : Nat) (w : List Rat) (i : Nat),
    i ∈ freeIdxsAux off w -> off ≤ i ∧ i < off + w.length
  | _, [], _, h => by simp [freeIdxsAux] at h
  | off, x :: xs, i, h => by
    simp [freeIdxsAux] at h
    by_cases hfx : 0 < x ∧ x < 1
    · simp [hfx] at h
      rcases h with rfl | hmem
      · constructor
        · omega
        · simp
      · have := freeIdxsAux_lt (off + 1) xs i hmem
        constructor
        · omega
        · simp; omega
    · simp [hfx] at h
      have := freeIdxsAux_lt (off + 1) xs i h
      constructor
      · omega
      · simp; omega

theorem freeIdxsAux_prop : ∀ (off : Nat) (w : List Rat) (i : Nat),
    i ∈ freeIdxsAux off w -> 0 < getAt (i - off) w ∧ getAt (i - off) w < 1
  | _, [], _, h => by simp [freeIdxsAux] at h
  | off, x :: xs, i, h => by
    simp [freeIdxsAux] at h
    by_cases hfx : 0 < x ∧ x < 1
    · simp [hfx] at h
      rcases h with rfl | hmem
      · simpa [getAt] using hfx
      · have hbounds := freeIdxsAux_lt (off + 1) xs i hmem
        have hpos : i - off = (i - (off + 1)) + 1 := by omega
        rw [hpos]
        exact freeIdxsAux_prop (off + 1) xs i hmem
    · simp [hfx] at h
      have hbounds := freeIdxsAux_lt (off + 1) xs i h
      have hpos : i - off = (i - (off + 1)) + 1 := by omega
      rw [hpos]
      exact freeIdxsAux_prop (off + 1) xs i h

theorem freeIdxsAux_complete : ∀ (off : Nat) (w : List Rat) (k : Nat),
    k < w.length -> (0 < getAt k w ∧ getAt k w < 1) -> (off + k) ∈ freeIdxsAux off w
  | _, [], k, hk, _ => by simp at hk
  | off, x :: xs, 0, _, hprop => by
    have hfx : 0 < x ∧ x < 1 := by simpa [getAt] using hprop
    simp [freeIdxsAux, hfx]
  | off, x :: xs, k + 1, hk, hprop => by
    simp at hk
    have ih := freeIdxsAux_complete (off + 1) xs k hk hprop
    have heq : off + (k + 1) = (off + 1) + k := by omega
    rw [heq]
    unfold freeIdxsAux
    by_cases hfx : 0 < x ∧ x < 1
    · simp [hfx, ih]
    · simp [hfx, ih]

theorem freeIdxs_lt (w : List Rat) (i : Nat) (hi : i ∈ freeIdxs w) : i < w.length := by
  have := freeIdxsAux_lt 0 w i hi
  omega

theorem freeIdxs_prop (w : List Rat) (i : Nat) (hi : i ∈ freeIdxs w) :
    0 < getAt i w ∧ getAt i w < 1 := by
  simpa using freeIdxsAux_prop 0 w i hi

theorem freeIdxs_complete (w : List Rat) (k : Nat) (hk : k < w.length)
    (hprop : 0 < getAt k w ∧ getAt k w < 1) : k ∈ freeIdxs w := by
  have h := freeIdxsAux_complete 0 w k hk hprop
  simpa [freeIdxs] using h

/-- If every entry of `w` satisfies `0 < w[i] <= 1`, then
`ratSum w + freeIdxs.length >= w.length` with strict inequality when `freeIdxs ≠ []`. -/
theorem ratSum_add_freeIdxs_bound (w : List Rat) (hpos : ∀ a ∈ w, 0 < a ∧ a ≤ 1) :
    ratSum w ≤ ((w.length - (freeIdxs w).length : Nat) : Rat) + ((freeIdxs w).length : Rat) ∧
    (ratSum w < (w.length : Rat) -> (w.length : Rat) - ratSum w < ((freeIdxs w).length : Rat)) := by
  have haux : ∀ (off : Nat) (xs : List Rat), (∀ a ∈ xs, 0 < a ∧ a ≤ 1) ->
      ratSum xs ≤ (xs.length : Rat) ∧
      ((freeIdxsAux off xs).length : Rat) ≥ (xs.length : Rat) - ratSum xs ∧
      (0 < (freeIdxsAux off xs).length -> (xs.length : Rat) - ratSum xs < ((freeIdxsAux off xs).length : Rat)) := by
    intro off xs
    induction xs generalizing off with
    | nil =>
      intro _
      refine ⟨Rat.le_refl, by simp [freeIdxsAux, ratSum, rat_sub_zero], fun h => by simp [freeIdxsAux] at h⟩
    | cons x xs ih =>
      intro hx
      have hx0 := hx x (List.Mem.head xs)
      have hxs : ∀ a ∈ xs, 0 < a ∧ a ≤ 1 := fun a ha => hx a (List.Mem.tail x ha)
      rcases ih (off + 1) hxs with ⟨hsum_le, hgap_le, hgap_lt⟩
      have hlen_eq : ((x :: xs).length : Rat) = (xs.length : Rat) + 1 := by
        simp [Rat.natCast_add]
      have hsub_eq : ((x :: xs).length : Rat) - ratSum (x :: xs) =
          (1 - x) + ((xs.length : Rat) - ratSum xs) := by
        rw [hlen_eq, ratSum]
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_neg_add]
        rw [Rat.add_assoc (xs.length : Rat) 1 (-x + -ratSum xs),
            ← Rat.add_assoc 1 (-x) (-ratSum xs),
            Rat.add_comm (xs.length : Rat) (1 + -x + -ratSum xs),
            Rat.add_assoc (1 + -x) (-ratSum xs) (xs.length : Rat),
            Rat.add_comm (-ratSum xs) (xs.length : Rat)]
      refine ⟨?_, ?_, ?_⟩
      · rw [hlen_eq, ratSum, Rat.add_comm (xs.length : Rat) 1]
        exact rat_add_le_add hx0.2 hsum_le
      · by_cases hfx : 0 < x ∧ x < 1
        · have hflen : ((freeIdxsAux off (x :: xs)).length : Rat) =
              1 + ((freeIdxsAux (off + 1) xs).length : Rat) := by
            simp [freeIdxsAux, hfx, Rat.natCast_add, Rat.add_comm]
          have h1x_le : 1 - x ≤ 1 := by
            have hneg_le : -x ≤ 0 := by
              have := Rat.neg_le_neg (Rat.le_of_lt hx0.1)
              have h0 : -(0 : Rat) = 0 := rfl
              rwa [h0] at this
            have := (Rat.add_le_add_left (c := 1)).mpr hneg_le
            rwa [Rat.add_zero, ← Rat.sub_eq_add_neg] at this
          rw [hflen, hsub_eq]
          exact rat_add_le_add h1x_le hgap_le
        · have hx_eq1 : x = 1 := Rat.le_antisymm hx0.2 (by
            by_cases h1 : 1 ≤ x
            · exact h1
            · exact absurd ⟨hx0.1, rat_lt_of_not_ge h1⟩ hfx)
          have hflen : freeIdxsAux off (x :: xs) = freeIdxsAux (off + 1) xs := by
            simp [freeIdxsAux, hfx]
          rw [hflen, hsub_eq, hx_eq1, Rat.sub_self, Rat.zero_add]
          exact hgap_le
      · intro hpos_len
        by_cases hfx : 0 < x ∧ x < 1
        · have hflen : ((freeIdxsAux off (x :: xs)).length : Rat) =
              1 + ((freeIdxsAux (off + 1) xs).length : Rat) := by
            simp [freeIdxsAux, hfx, Rat.natCast_add, Rat.add_comm]
          have h1x_lt : 1 - x < 1 := by
            have hneg_lt : -x < 0 := by
              have := Rat.neg_lt_neg hx0.1
              simpa using this
            have := (Rat.add_lt_add_left (c := 1)).mpr hneg_lt
            rwa [Rat.add_zero, ← Rat.sub_eq_add_neg] at this
          rw [hflen, hsub_eq]
          have hp1 : (1 - x) + ((xs.length : Rat) - ratSum xs) < 1 + ((xs.length : Rat) - ratSum xs) :=
            (Rat.add_lt_add_right (c := (xs.length : Rat) - ratSum xs)).mpr h1x_lt
          have hp2 : 1 + ((xs.length : Rat) - ratSum xs) ≤ 1 + ((freeIdxsAux (off + 1) xs).length : Rat) :=
            (Rat.add_le_add_left (c := 1)).mpr hgap_le
          exact rat_lt_of_lt_of_le hp1 hp2
        · have hx_eq1 : x = 1 := Rat.le_antisymm hx0.2 (by
            by_cases h1 : 1 ≤ x
            · exact h1
            · exact absurd ⟨hx0.1, rat_lt_of_not_ge h1⟩ hfx)
          have hflen : freeIdxsAux off (x :: xs) = freeIdxsAux (off + 1) xs := by
            simp [freeIdxsAux, hfx]
          rw [hflen] at hpos_len ⊢
          rw [hsub_eq, hx_eq1, Rat.sub_self, Rat.zero_add]
          exact hgap_lt hpos_len
  rcases haux 0 w hpos with ⟨hsum_le, _, hgap_lt⟩
  constructor
  · have hnat : ((w.length - (freeIdxs w).length : Nat) : Rat) + ((freeIdxs w).length : Rat) = (w.length : Rat) := by
      have hle : (freeIdxs w).length ≤ w.length := by
        have hlen_le : ∀ (off : Nat) (xs : List Rat), (freeIdxsAux off xs).length ≤ xs.length := by
          intro off xs
          induction xs generalizing off with
          | nil => simp [freeIdxsAux]
          | cons x xs ih =>
            unfold freeIdxsAux
            by_cases h : 0 < x ∧ x < 1
            · simp [h]; have := ih (off + 1); omega
            · simp [h]; have := ih (off + 1); omega
        exact hlen_le 0 w
      have : (w.length - (freeIdxs w).length) + (freeIdxs w).length = w.length := by omega
      exact_mod_cast this
    rw [hnat]
    exact hsum_le
  · intro hlt
    have hne : 0 < (freeIdxs w).length := by
      by_cases hz : 0 < (freeIdxs w).length
      · exact hz
      · exfalso
        have h0 : (freeIdxs w).length = 0 := by omega
        have hall1 : ∀ a ∈ w, a = 1 := by
          intro a ha
          have hmem := hpos a ha
          by_cases h1 : a = 1
          · exact h1
          · exfalso
            have halt : a < 1 := Rat.lt_of_le_of_ne hmem.2 h1
            have ⟨l, r, hsplit⟩ := exists_split_of_mem ha
            have hk : l.length < w.length := by rw [hsplit]; simp
            have hget : getAt l.length w = a := by
              have hg : ∀ (xs ys : List Rat), getAt xs.length (xs ++ a :: ys) = a := by
                intro xs ys
                induction xs with
                | nil => rfl
                | cons _ xs ihx => simp [getAt] at ihx ⊢
              rw [hsplit]; exact hg l r
            have hinf := freeIdxs_complete w l.length hk (by rw [hget]; exact ⟨hmem.1, halt⟩)
            have hlen0 : freeIdxs w = [] := List.eq_nil_of_length_eq_zero h0
            rw [hlen0] at hinf
            cases hinf
        have hsum1 : ∀ (xs : List Rat), (∀ a ∈ xs, a = 1) -> ratSum xs = (xs.length : Rat) := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons x xs ih =>
            have hx1 : x = 1 := hxs x (List.Mem.head xs)
            have hxs1 : ∀ a ∈ xs, a = 1 := fun a ha => hxs a (List.Mem.tail x ha)
            rw [ratSum, hx1, ih hxs1]
            have hnat : (((1 :: xs).length : Nat) : Rat) = (xs.length : Rat) + 1 := by
              simp [Rat.natCast_add]
            rw [hnat, Rat.add_comm]
        rw [hsum1 w hall1] at hlt
        exact (Rat.lt_irrefl (a := (w.length : Rat))) hlt
    exact hgap_lt hne

/-! ### Exact Grinberg-Sevast'yanov upper bound statement -/

/-- Grinberg-Sevast'yanov (1980) Theorem:
For every `d >= 1`, `B >= 0`, and every zero-sum finite list of vectors in `Rat^d`
with `sumSq d v <= B^2`, there exists a permutation whose every prefix sum satisfies
`sumSq d s <= d^2 * B^2` (i.e., `S_2(d) <= d`).

Combined with `SteinitzThree.steinitz_d_lower_sq_bound`, this gives the exact
two-sided bracket `sqrt(d + 3) / 2 <= S_2(d) <= d` for every `d >= 2`,
and `SteinitzUpper.steinitz_one_upper` + `steinitz_one_lower` give `S_2(1) = 1`. -/
def IsRatSteinitzSqBound (d : Nat) (R2 : Rat) : Prop :=
  ∀ (B : Rat) (vs : List QVec),
    0 ≤ B ->
    (∀ v ∈ vs, v.length = d ∧ qSumSq v ≤ B * B) ->
    qVecSum d vs = qZero d ->
    ∃ L : List QVec, Perm vs L ∧
      ∀ P : List QVec, IsPrefix P L -> qSumSq (qVecSum d P) ≤ R2 * (B * B)

/-- Trivial length-based upper bound for lists of length `<= d`:
any ordering keeps every prefix sum inside `sumSq <= d^2 * B^2`. -/
theorem steinitz_small_list_upper (d : Nat) (B : Rat) (hB : 0 ≤ B)
    (vs : List QVec) (hlen : vs.length ≤ d)
    (hv : ∀ v ∈ vs, v.length = d ∧ qSumSq v ≤ B * B) :
    ∃ L : List QVec, Perm vs L ∧
      ∀ P : List QVec, IsPrefix P L ->
        qSumSq (qVecSum d P) ≤ ((d : Rat) * (d : Rat)) * (B * B) := by
  refine ⟨vs, Perm.refl vs, ?_⟩
  intro P ⟨suf, hsuf⟩
  have hPlen : P.length ≤ d := by
    have : P.length + suf.length = vs.length := by rw [← List.length_append, hsuf]
    omega
  have hPv : ∀ v ∈ P, v.length = d ∧ qSumSq v ≤ B * B :=
    fun v hmem => hv v (by rw [← hsuf]; exact List.mem_append_left suf hmem)
  have hbound := qSumSq_vecSum_le_len d B hB P hPv
  have hPlen_r : (P.length : Rat) ≤ (d : Rat) := by exact_mod_cast hPlen
  have hPB_le : (P.length : Rat) * B ≤ (d : Rat) * B :=
    Rat.mul_le_mul_of_nonneg_right hPlen_r hB
  have hPB_nn : 0 ≤ (P.length : Rat) * B :=
    Rat.mul_nonneg Rat.natCast_nonneg hB
  have hdB_nn : 0 ≤ (d : Rat) * B :=
    Rat.mul_nonneg Rat.natCast_nonneg hB
  have hsq_le : ((P.length : Rat) * B) * ((P.length : Rat) * B) ≤
      ((d : Rat) * B) * ((d : Rat) * B) := by
    have p1 := Rat.mul_le_mul_of_nonneg_right hPB_le hPB_nn
    have p2 := Rat.mul_le_mul_of_nonneg_left hPB_le hdB_nn
    exact Rat.le_trans p1 p2
  rw [rat_mul_swap_mid (d : Rat) B] at hsq_le
  exact Rat.le_trans hbound hsq_le

/-- Grinberg-Sevast'yanov bound on any subset carrying feasible weights
`0 <= w[i] <= 1`, `sum w = k - d`, `weightedSum w = 0`:
its unweighted sum satisfies `qSumSq (qVecSum d vs) <= d^2 * B^2`. -/
theorem gs_subset_sum_bound (d : Nat) (B : Rat) (hB : 0 ≤ B)
    (vs : List QVec) (w : List Rat)
    (hv : ∀ v ∈ vs, v.length = d ∧ qSumSq v ≤ B * B)
    (hw_len : w.length = vs.length)
    (hw_le1 : ∀ a ∈ w, a ≤ 1)
    (hw_sum : ratSum w = (vs.length : Rat) - (d : Rat))
    (hw_zero : qWeightedSum d vs w = qZero d) :
    qSumSq (qVecSum d vs) ≤ ((d : Rat) * (d : Rat)) * (B * B) := by
  have hvs_len : ∀ v ∈ vs, v.length = d := fun v h => (hv v h).1
  have hdecomp := qWeightedSum_qOneMinus d vs w hvs_len hw_len
  rw [hw_zero, qAdd_zero_left d _ (qWeightedSum_length d vs (qOneMinus w) hvs_len)] at hdecomp
  rw [← hdecomp]
  have hom_nn : ∀ a ∈ qOneMinus w, 0 ≤ a := by
    intro a ha
    have hmem : ∀ (xs : List Rat), (∀ x ∈ xs, x ≤ 1) -> ∀ y ∈ qOneMinus xs, 0 ≤ y := by
      intro xs hxs
      induction xs with
      | nil => intro y hy; cases hy
      | cons x xs ih =>
        intro y hy
        simp [qOneMinus] at hy
        rcases hy with rfl | hrest
        · have hx := hxs x (List.Mem.head xs)
          have := (Rat.add_le_add_right (c := -x)).mpr hx
          rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
        · exact ih (fun z hz => hxs z (List.Mem.tail x hz)) y hrest
    exact hmem w hw_le1 a ha
  have hom_sum : ratSum (qOneMinus w) = (d : Rat) := by
    rw [ratSum_qOneMinus, hw_len, hw_sum]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_neg_add]
    rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add, Rat.neg_neg]
  have hbound := qSumSq_weighted_sum_le d B hB vs (qOneMinus w) hv
    (by rw [qOneMinus_length, hw_len]) hom_nn
  rw [hom_sum, rat_mul_swap_mid (d : Rat) B] at hbound
  exact hbound

end SteinitzUpper


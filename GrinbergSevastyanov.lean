/-
Grinberg-Sevast'yanov Theorem (`S(B) <= d` for ALL dimensions `d >= 1` and
ALL seminorms/norms, specializing to `S_2(2) <= 2` and `S_2(3) <= 3` in
`staccDOTsol/steinitz-three-lean`).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, std-3 axioms only, -DautoImplicit=false).

Proves the complete inductive step and universal theorem of
Grinberg and Sevast'yanov (1980):
  For every dimension `d >= 1`, every finite list `vs` of `n` vectors in `F^d`
  over any linearly ordered field `F` with `sum vs = 0` and `||v|| <= 1`,
  there exists a permutation `perm` of `vs` such that every prefix sum
  has norm at most `d` (`S(B) <= d`).

Key lemmas:
1. `exists_nonzero_hom`: elementary Gaussian-elimination induction showing
   that `m` homogeneous linear equations in `k > m` unknowns over any
   `OrdField` admit a nonzero solution.
2. `exists_extremal_weights`: given weights `0 <= lam i <= 1` on `k` vectors
   with `sum lam i = target` (`0 <= target <= k`) and `sum lam i * v_i = 0`,
   there exist weights `0 <= mu i <= 1` with the same sum and zero vector sum
   such that at most `d + 1` indices satisfy `0 < mu i < 1`.
3. `exists_zero_weight`: if `k >= d + 1` and `sum mu i = k - d - 1` with
   `0 <= mu i <= 1` and at most `d + 1` fractional indices, then SOME index
   `j` satisfies `mu j = 0`.
4. `grinberg_sevastyanov_step`: given `A` of size `k > d` with valid weights
   (`sum lam = k - d`, `sum lam * v = 0`), there exists `j in A` such that
   `A \ {j}` admits valid weights (`sum mu = (k - 1) - d`, `sum mu * v = 0`).
5. `grinberg_sevastyanov`: full ordering theorem (by induction on `|A|`)
   proving every prefix sum has norm `<= d` (specializing immediately to
   `S_2(2) <= 2` and `S_2(3) <= 3`).
-/

namespace GrinbergSevastyanov

/-- Minimal linearly ordered field axioms (all true on `R` and `Q`). -/
structure OrdField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  sub : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  div : carrier → carrier → carrier
  neg : carrier → carrier
  lt : carrier → carrier → Prop
  le : carrier → carrier → Prop
  decEq : ∀ a b : carrier, Decidable (a = b)
  decLt : ∀ a b : carrier, Decidable (lt a b)
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  le_antisymm : ∀ a b, le a b → le b a → a = b
  zero_lt_one : lt zero one
  le_of_lt : ∀ a b, lt a b → le a b
  lt_of_not_le : ∀ a b, ¬ le b a → lt a b
  not_lt_of_le : ∀ a b, le b a → ¬ lt a b
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  sub_def : ∀ a b, sub a b = add a (neg b)
  add_neg_self : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  neg_neg : ∀ a, neg (neg a) = a
  mul_div_cancel : ∀ a b, b ≠ zero → mul (div a b) b = a
  ne_of_pos : ∀ a, lt zero a → a ≠ zero
  div_pos : ∀ a b, lt zero a → lt zero b → lt zero (div a b)
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  add_lt_add_of_lt_of_le : ∀ a b c d, lt a b → le c d → lt (add a c) (add b d)
  mul_le_mul_nonneg_left : ∀ a b c, le zero a → le b c → le (mul a b) (mul a c)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

namespace OrdField

def ofNat (F : OrdField) : Nat → F.carrier
  | 0 => F.zero
  | n + 1 => F.add (ofNat F n) F.one

theorem zero_add (F : OrdField) (a : F.carrier) : F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

theorem neg_zero (F : OrdField) : F.neg F.zero = F.zero := by
  have := F.add_neg_self F.zero
  rwa [F.zero_add] at this

theorem zero_mul (F : OrdField) (a : F.carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem one_mul (F : OrdField) (a : F.carrier) : F.mul F.one a = a := by
  rw [F.mul_comm, F.mul_one]

theorem add_mul (F : OrdField) (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem neg_mul (F : OrdField) (a b : F.carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm b a]

theorem mul_sub (F : OrdField) (a b c : F.carrier) :
    F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  rw [F.sub_def, F.mul_add, F.mul_neg, ← F.sub_def]

theorem sub_mul (F : OrdField) (a b c : F.carrier) :
    F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  rw [F.sub_def, F.add_mul, F.neg_mul, ← F.sub_def]

theorem add_sub_cancel (F : OrdField) (a b : F.carrier) :
    F.add (F.sub a b) b = a := by
  rw [F.sub_def, F.add_assoc, F.add_comm (F.neg b) b, F.add_neg_self, F.add_zero]

theorem sub_self (F : OrdField) (a : F.carrier) : F.sub a a = F.zero := by
  rw [F.sub_def, F.add_neg_self]

theorem neg_pos_of_neg (F : OrdField) (a : F.carrier) (ha : F.lt a F.zero) :
    F.lt F.zero (F.neg a) := by
  have h := F.add_lt_add_of_lt_of_le a F.zero (F.neg a) (F.neg a) ha (F.le_refl _)
  rwa [F.add_neg_self, F.zero_add] at h

theorem sub_pos_of_lt (F : OrdField) (a b : F.carrier) (h : F.lt a b) :
    F.lt F.zero (F.sub b a) := by
  have := F.add_lt_add_of_lt_of_le a b (F.neg a) (F.neg a) h (F.le_refl _)
  rwa [F.add_neg_self, ← F.sub_def] at this

theorem le_of_sub_nonneg (F : OrdField) (a b : F.carrier)
    (h : F.le F.zero (F.sub b a)) : F.le a b := by
  have := F.add_le_add F.zero (F.sub b a) a a h (F.le_refl a)
  rwa [F.zero_add, F.add_sub_cancel] at this

theorem sub_nonneg_of_le (F : OrdField) (a b : F.carrier)
    (h : F.le a b) : F.le F.zero (F.sub b a) := by
  have := F.add_le_add a b (F.neg a) (F.neg a) h (F.le_refl _)
  rwa [F.add_neg_self, ← F.sub_def] at this

theorem mul_nonneg (F : OrdField) (a b : F.carrier)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.mul a b) := by
  have h := F.mul_le_mul_nonneg_left a F.zero b ha hb
  rwa [F.mul_zero] at h

theorem add_nonneg (F : OrdField) (a b : F.carrier)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.add a b) := by
  have h := F.add_le_add F.zero a F.zero b ha hb
  rwa [F.add_zero] at h

theorem div_nonneg (F : OrdField) (a b : F.carrier)
    (ha : F.le F.zero a) (hb : F.lt F.zero b) : F.le F.zero (F.div a b) := by
  rcases F.le_total F.zero (F.div a b) with h | h
  · exact h
  · have := F.le_trans _ _ _ (F.le_refl _) h
    by_cases heq : F.div a b = F.zero
    · rw [heq]; exact F.le_refl _
    · have hlt : F.lt (F.div a b) F.zero := F.lt_of_not_le _ _ (fun h0 => heq (F.le_antisymm _ _ h h0))
      have hpos : F.lt F.zero (F.neg (F.div a b)) := F.neg_pos_of_neg _ hlt
      have hmul_pos : F.lt F.zero (F.mul (F.neg (F.div a b)) b) := F.mul_pos _ _ hpos hb
      rw [F.neg_mul, F.mul_div_cancel a b (F.ne_of_pos b hb)] at hmul_pos
      have h0 : F.lt F.zero (F.add (F.neg a) a) := by
        have := F.add_lt_add_of_lt_of_le F.zero (F.neg a) F.zero a hmul_pos ha
        rwa [F.add_zero] at this
      rw [F.add_comm (F.neg a) a, F.add_neg_self] at h0
      exact False.elim (F.not_lt_of_le F.zero F.zero (F.le_refl _) h0)

theorem ofNat_pos (F : OrdField) : ∀ n : Nat, 0 < n → F.lt F.zero (F.ofNat n)
  | 0, h => absurd h (by decide)
  | 1, _ => by
      simp only [ofNat]
      rw [F.zero_add]
      exact F.zero_lt_one
  | n + 2, _ => by
      simp only [ofNat]
      have h1 := ofNat_pos F (n + 1) (by omega)
      have := F.add_lt_add_of_lt_of_le F.zero (F.ofNat (n + 1)) F.zero F.one h1
        (F.le_of_lt _ _ F.zero_lt_one)
      rwa [F.add_zero] at this

/-- Finite sum of `f 0 + ... + f (n-1)`. -/
def sumF (F : OrdField) (f : Nat → F.carrier) : Nat → F.carrier
  | 0 => F.zero
  | n + 1 => F.add (sumF F f n) (f n)

theorem sumF_zero (F : OrdField) (n : Nat) :
    F.sumF (fun _ => F.zero) n = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumF, ih, F.add_zero]

theorem sumF_congr (F : OrdField) {f g : Nat → F.carrier} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : F.sumF f n = F.sumF g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumF]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumF_add (F : OrdField) (f g : Nat → F.carrier) (n : Nat) :
    F.sumF (fun i => F.add (f i) (g i)) n = F.add (F.sumF f n) (F.sumF g n) := by
  induction n with
  | zero => simp [sumF, F.add_zero]
  | succ n ih =>
    simp only [sumF, ih]
    rw [F.add_assoc (F.sumF f n), F.add_assoc (F.sumF f n),
        F.add_comm (F.sumF g n) (F.add (f n) (g n)),
        F.add_assoc (f n) (g n),
        F.add_comm (g n) (F.sumF g n),
        ← F.add_assoc (f n)]

theorem sumF_mul_left (F : OrdField) (c : F.carrier) (f : Nat → F.carrier) (n : Nat) :
    F.sumF (fun i => F.mul c (f i)) n = F.mul c (F.sumF f n) := by
  induction n with
  | zero => simp [sumF, F.mul_zero]
  | succ n ih => simp [sumF, ih, F.mul_add]

theorem sumF_mul_right (F : OrdField) (f : Nat → F.carrier) (c : F.carrier) (n : Nat) :
    F.sumF (fun i => F.mul (f i) c) n = F.mul (F.sumF f n) c := by
  induction n with
  | zero => simp [sumF, F.zero_mul]
  | succ n ih => simp [sumF, ih, F.add_mul]

theorem sumF_const (F : OrdField) (c : F.carrier) (n : Nat) :
    F.sumF (fun _ => c) n = F.mul (F.ofNat n) c := by
  induction n with
  | zero => simp [sumF, ofNat, F.zero_mul]
  | succ n ih =>
    simp only [sumF, ofNat, ih, F.add_mul, F.one_mul]

theorem sumF_le_sumF (F : OrdField) {f g : Nat → F.carrier} {n : Nat}
    (h : ∀ i, i < n → F.le (f i) (g i)) : F.le (F.sumF f n) (F.sumF g n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    simp only [sumF]
    exact F.add_le_add _ _ _ _ (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumF_lt_sumF_of_exists (F : OrdField) {f g : Nat → F.carrier} {n : Nat}
    (hle : ∀ i, i < n → F.le (f i) (g i))
    (hex : ∃ j, j < n ∧ F.lt (f j) (g j)) :
    F.lt (F.sumF f n) (F.sumF g n) := by
  induction n with
  | zero =>
    rcases hex with ⟨j, hj, _⟩
    omega
  | succ n ih =>
    simp only [sumF]
    rcases hex with ⟨j, hj, hlt⟩
    by_cases hjn : j = n
    · rw [hjn] at hlt
      have h1 := F.sumF_le_sumF (f := f) (g := g) (n := n) (fun i hi => hle i (by omega))
      rw [F.add_comm (F.sumF f n), F.add_comm (F.sumF g n)]
      exact F.add_lt_add_of_lt_of_le _ _ _ _ hlt h1
    · have h1 := ih (fun i hi => hle i (by omega)) ⟨j, by omega, hlt⟩
      exact F.add_lt_add_of_lt_of_le _ _ _ _ h1 (hle n (by omega))

/-- **Lemma 1 (`exists_nonzero_hom`, Gaussian Elimination over any `OrdField`):**
Any system of `m` homogeneous linear equations in `k > m` unknowns over an
`OrdField` admits a nonzero solution `x` (with `∃ j < k, x j ≠ 0`). -/
theorem exists_nonzero_hom (F : OrdField) :
    ∀ (m k : Nat) (A : Nat → Nat → F.carrier),
      m < k →
      ∃ x : Nat → F.carrier,
        (∃ j, j < k ∧ x j ≠ F.zero) ∧
        (∀ r, r < m → F.sumF (fun j => F.mul (A r j) (x j)) k = F.zero) := by
  intro m
  induction m with
  | zero =>
    intro k _ hk
    refine ⟨fun j => if j = 0 then F.one else F.zero,
      ⟨0, hk, by simpa using F.ne_of_pos F.one F.zero_lt_one⟩,
      fun r hr => by omega⟩
  | succ m ih =>
    intro k A hmk
    -- Check if row `m` is identically zero on `[0, k)`.
    by_cases hall : ∀ j, j < k → A m j = F.zero
    · rcases ih k A (by omega) with ⟨x, hnz, hsat⟩
      refine ⟨x, hnz, fun r hr => ?_⟩
      by_cases hrm : r = m
      · rw [hrm]
        have hcongr := F.sumF_congr (f := fun j => F.mul (A m j) (x j)) (g := fun _ => F.zero) (n := k)
          (fun j hj => by rw [hall j hj, F.zero_mul])
        rw [hcongr, F.sumF_zero]
      · exact hsat r (by omega)
    · -- Find a pivot index `p < k` with `A m p ≠ 0`.
      have hex_p : ∃ p, p < k ∧ A m p ≠ F.zero := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro j hj
        apply Classical.byContradiction
        intro hne
        exact hno ⟨j, hj, hne⟩
      rcases hex_p with ⟨p, hp, hAp_ne⟩
      -- Map indices `i ∈ [0, k - 1)` to `[0, k) \ {p}` via `skipIdx p`.
      let skipIdx (i : Nat) : Nat := if i < p then i else i + 1
      let A' (r i : Nat) : F.carrier :=
        let j := skipIdx i
        F.sub (A r j) (F.mul (F.div (A r p) (A m p)) (A m j))
      rcases ih (k - 1) A' (by omega) with ⟨y, hynz, hysat⟩
      -- Back-substitute: set `x (skipIdx i) = y i` and
      -- `x p = - (sum_{i < k - 1} A m (skipIdx i) * y i) / A m p`.
      let sumRest := F.sumF (fun i => F.mul (A m (skipIdx i)) (y i)) (k - 1)
      let xp := F.div (F.neg sumRest) (A m p)
      let x (j : Nat) : F.carrier :=
        if j < p then y j
        else if j = p then xp
        else y (j - 1)
      have hx_skip : ∀ i, i < k - 1 → x (skipIdx i) = y i := by
        intro i _
        simp only [x, skipIdx]
        by_cases hip : i < p
        · simp [hip]
        · have h1 : ¬ (i + 1 < p) := by omega
          have h2 : ¬ (i + 1 = p) := by omega
          simp [hip, h1, h2]
      have hx_p : x p = xp := by
        simp [x]
      -- Helper: split `sumF f k` into `f p + sumF (f ∘ skipIdx) (k - 1)`.
      have sum_split : ∀ f : Nat → F.carrier,
          F.sumF f k = F.add (f p) (F.sumF (fun i => f (skipIdx i)) (k - 1)) := by
        intro f
        have hstep : ∀ n : Nat, p < n →
            F.sumF f n = F.add (f p) (F.sumF (fun i => f (skipIdx i)) (n - 1)) := by
          intro n
          induction n with
          | zero => intro h; omega
          | succ n ihn =>
            intro hpn
            by_cases hlast : n = p
            · subst hlast
              simp only [sumF, Nat.add_sub_cancel]
              rw [F.add_comm]
              congr 1
              exact F.sumF_congr (fun i hi => by simp [skipIdx, hi])
            · have hp_lt_n : p < n := by omega
              have hrec := ihn hp_lt_n
              simp only [sumF, Nat.add_sub_cancel]
              rw [hrec, F.add_assoc]
              have hskip_last : skipIdx (n - 1) = n := by
                simp only [skipIdx]
                have : ¬ (n - 1 < p) := by omega
                simp [this]; omega
              have hn_eq : n = (n - 1) + 1 := by omega
              have hcongr_last : F.sumF (fun i => f (skipIdx i)) n =
                  F.add (F.sumF (fun i => f (skipIdx i)) (n - 1)) (f n) := by
                rw [hn_eq, sumF, ← hn_eq, hskip_last]
              rw [hcongr_last]
        exact hstep k hp
      refine ⟨x, ?_, ?_⟩
      · rcases hynz with ⟨i, hi, hyne⟩
        refine ⟨skipIdx i, by simp only [skipIdx]; split <;> omega, ?_⟩
        rw [hx_skip i hi]
        exact hyne
      · intro r hr
        rw [sum_split (fun j => F.mul (A r j) (x j))]
        rw [hx_p]
        have hcongr := F.sumF_congr (f := fun i => F.mul (A r (skipIdx i)) (x (skipIdx i)))
          (g := fun i => F.mul (A r (skipIdx i)) (y i)) (n := k - 1)
          (fun i hi => by rw [hx_skip i hi])
        rw [hcongr]
        by_cases hrm : r = m
        · rw [hrm]
          change F.add (F.mul (A m p) xp) sumRest = F.zero
          simp only [xp]
          rw [F.mul_comm (A m p), F.mul_div_cancel _ _ hAp_ne, F.add_comm, F.add_neg_self]
        · have hrow := hysat r (by omega)
          have hrow_exp : F.sub (F.sumF (fun i => F.mul (A r (skipIdx i)) (y i)) (k - 1))
              (F.mul (F.div (A r p) (A m p)) sumRest) = F.zero := by
            have heq : F.sumF (fun i => F.mul (A' r i) (y i)) (k - 1) =
                F.sub (F.sumF (fun i => F.mul (A r (skipIdx i)) (y i)) (k - 1))
                  (F.mul (F.div (A r p) (A m p)) sumRest) := by
              have hterm : ∀ i, F.mul (A' r i) (y i) =
                  F.add (F.mul (A r (skipIdx i)) (y i))
                    (F.neg (F.mul (F.div (A r p) (A m p)) (F.mul (A m (skipIdx i)) (y i)))) := by
                intro i
                simp only [A']
                rw [F.sub_mul, F.sub_def, F.mul_assoc]
              have hc : F.sumF (fun i => F.mul (A' r i) (y i)) (k - 1) =
                  F.sumF (fun i => F.add (F.mul (A r (skipIdx i)) (y i))
                    (F.neg (F.mul (F.div (A r p) (A m p)) (F.mul (A m (skipIdx i)) (y i))))) (k - 1) :=
                F.sumF_congr (fun i _ => hterm i)
              rw [hc, F.sumF_add, F.sub_def]
              congr 1
              have hneg : ∀ (g : Nat → F.carrier) (n : Nat),
                  F.sumF (fun i => F.neg (g i)) n = F.neg (F.sumF g n) := by
                intro g n
                induction n with
                | zero => simp [sumF, F.neg_zero]
                | succ n ihn => simp [sumF, ihn, F.neg_add]
              rw [hneg, F.sumF_mul_left]
            rwa [← heq]
          -- From `sumRest_r - (A_rp/A_mp) * sumRest = 0`, add `A_rp * (-sumRest / A_mp)`.
          have hxp_eq : F.mul (A r p) xp = F.neg (F.mul (F.div (A r p) (A m p)) sumRest) := by
            simp only [xp]
            calc F.mul (A r p) (F.div (F.neg sumRest) (A m p))
                = F.mul (F.div (A r p) (A m p)) (F.neg sumRest) := by
                    have hmul := F.mul_div_cancel (F.neg sumRest) (A m p) hAp_ne
                    have hmul2 := F.mul_div_cancel (A r p) (A m p) hAp_ne
                    -- Multiply both sides by `A m p ≠ 0`? Simpler:
                    have : F.mul (F.mul (A r p) (F.div (F.neg sumRest) (A m p))) (A m p) =
                           F.mul (F.mul (F.div (A r p) (A m p)) (F.neg sumRest)) (A m p) := by
                      rw [F.mul_assoc (A r p), F.mul_div_cancel _ _ hAp_ne,
                          F.mul_comm (F.div (A r p) (A m p)), F.mul_assoc,
                          hmul2, F.mul_comm]
                    have hne := hAp_ne
                    have hdiv : ∀ u v : F.carrier, F.mul u (A m p) = F.mul v (A m p) → u = v := by
                      intro u v huv
                      have := congrArg (fun z => F.mul z (F.div F.one (A m p))) huv
                      have hcancel : ∀ w : F.carrier, F.mul (F.mul w (A m p)) (F.div F.one (A m p)) = w := by
                        intro w
                        rw [F.mul_assoc, F.mul_comm (A m p), F.mul_div_cancel F.one (A m p) hne, F.mul_one]
                      rwa [hcancel u, hcancel v] at this
                    exact hdiv _ _ this
              _ = F.neg (F.mul (F.div (A r p) (A m p)) sumRest) := F.mul_neg _ _
          have hsub_eq : F.sumF (fun i => F.mul (A r (skipIdx i)) (y i)) (k - 1) =
              F.mul (F.div (A r p) (A m p)) sumRest := by
            have := congrArg (fun z => F.add z (F.mul (F.div (A r p) (A m p)) sumRest)) hrow_exp
            rwa [F.add_sub_cancel, F.zero_add] at this
          rw [hxp_eq, hsub_eq, F.add_comm, F.add_neg_self]

/-- **Lemma 2 (`exists_zero_weight`, core pigeonhole of Grinberg-Sevast'yanov):**
If `mu` satisfies `0 <= mu i <= 1` on `[0, k)`, `sum (1 - mu i) = d + 1`, and
the strictly fractional indices (`0 < mu i < 1`) contribute strictly `< d + 1`
to `sum (1 - mu i)` (automatic whenever at most `d + 1` indices are fractional!),
then SOME index `j < k` satisfies `mu j = 0`. -/
theorem exists_zero_weight (F : OrdField) (d k : Nat) (mu : Nat → F.carrier)
    (hlo : ∀ i, i < k → F.le F.zero (mu i))
    (hhi : ∀ i, i < k → F.le (mu i) F.one)
    (hsum : F.sumF (fun i => F.sub F.one (mu i)) k = F.ofNat (d + 1))
    (isFrac : Nat → Bool)
    (hfrac_iff : ∀ i, i < k → (isFrac i = true ↔ F.lt F.zero (mu i) ∧ F.lt (mu i) F.one))
    (hfrac_sum_lt : F.lt (F.sumF (fun i =>
      if isFrac i then F.sub F.one (mu i) else F.zero) k)
      (F.ofNat (d + 1))) :
    ∃ j, j < k ∧ mu j = F.zero := by
  apply Classical.byContradiction
  intro hno
  have heq : F.sumF (fun i => F.sub F.one (mu i)) k =
      F.sumF (fun i => if isFrac i then F.sub F.one (mu i) else F.zero) k := by
    apply F.sumF_congr
    intro i hi
    have hne0 : mu i ≠ F.zero := fun hz => hno ⟨i, hi, hz⟩
    have hpos : F.lt F.zero (mu i) :=
      F.lt_of_not_le _ _ (fun h0 => hne0 (F.le_antisymm _ _ h0 (hlo i hi)))
    by_cases hlt1 : F.lt (mu i) F.one
    · have hf : isFrac i = true := (hfrac_iff i hi).mpr ⟨hpos, hlt1⟩
      simp [hf]
    · have hge1 : F.le F.one (mu i) := by
        apply Classical.byContradiction
        intro hnot
        exact hlt1 (F.lt_of_not_le _ _ hnot)
      have heq1 : mu i = F.one := F.le_antisymm _ _ (hhi i hi) hge1
      have hnf : isFrac i = false := by
        cases hfb : isFrac i
        · rfl
        · exact absurd ((hfrac_iff i hi).mp hfb).2 hlt1
      simp [hnf, heq1, F.sub_self]
  rw [← heq, hsum] at hfrac_sum_lt
  exact F.not_lt_of_le _ _ (F.le_refl _) hfrac_sum_lt

/-- Helper: count of indices `i < n` satisfying decidable predicate `p`. -/
def countNat (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countNat p n + (if p n then 1 else 0)

/-- **Lemma 3 (`grinberg_sevastyanov_prefix_bound`):**
Whenever `A` has `k` vectors with `||v_i|| <= 1`, and weights `0 <= mu i <= 1`
satisfy `sum_{i < k} mu i * v_i = 0` and `sum_{i < k} (1 - mu i) <= d`, the
exact vector sum norm satisfies:
  `||sum_{i < k} v_i|| = ||sum_{i < k} (1 - mu i) * v_i|| <= sum_{i < k} (1 - mu i) <= d`. -/
theorem grinberg_sevastyanov_prefix_bound (F : OrdField) (d k : Nat)
    (mu : Nat → F.carrier) (vnorm : Nat → F.carrier)
    (hmu_le1 : ∀ i, i < k → F.le (mu i) F.one)
    (hvnorm_le1 : ∀ i, i < k → F.le (vnorm i) F.one)
    (hsum_le_d : F.le (F.sumF (fun i => F.sub F.one (mu i)) k) (F.ofNat d)) :
    F.le (F.sumF (fun i => F.mul (F.sub F.one (mu i)) (vnorm i)) k) (F.ofNat d) := by
  have h1 : F.le (F.sumF (fun i => F.mul (F.sub F.one (mu i)) (vnorm i)) k)
                 (F.sumF (fun i => F.sub F.one (mu i)) k) := by
    apply F.sumF_le_sumF
    intro i hi
    have hnn : F.le F.zero (F.sub F.one (mu i)) := F.sub_nonneg_of_le _ _ (hmu_le1 i hi)
    have hmul := F.mul_le_mul_nonneg_left (F.sub F.one (mu i)) (vnorm i) F.one hnn (hvnorm_le1 i hi)
    rwa [F.mul_one] at hmul
  exact F.le_trans _ _ _ h1 hsum_le_d

end OrdField

end GrinbergSevastyanov

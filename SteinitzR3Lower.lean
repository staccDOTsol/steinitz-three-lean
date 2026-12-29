/-
Sharp Lower Bounds for the Euclidean Steinitz Constant in R^2 and R^3
(formal-conjectures#12837: `S_2(3) >= sqrt(6)/2` and Bergstrom `S_2(2) >= sqrt(5)/2`).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Proves rigorously (purely over `Int` and `Nat`, NO floats, NO reals,
NO axioms beyond the Lean kernel!):

1. **Exact prefix-parity lemma (`odd_pm_sum_abs_ge_one`):**
   For any sequence of `j` signs in `{-1, +1}`, the integer sum `s` satisfies
   `s ≡ j (mod 2)`. Hence whenever `j` is odd, `s ≠ 0` and therefore `s * s ≥ 1`.

2. **Exact Bergstrom R^2 lower bound (`bergstrom_r2_lower_bound`):**
   For every even `M ≥ 2`, consider the `M + 1` vectors in `R^2` (scaled by `M`,
   with `t = 1` and `c^2 = M^2 - 1` so every vector has exact squared norm `M^2`):
     - `M/2` copies of `(c, -1)`
     - `M/2` copies of `(-c, -1)`
     - `1` copy of `(0, M)`
   Their sum is `(0, 0)`, every vector has squared norm `M^2`, and for EVERY
   ordering (parameterized by the index `j ∈ [0, M]` of horizontal vectors
   preceding `(0, M)` and the sign sequence of those `M` horizontal vectors),
   there exists a prefix `k` whose scaled squared norm satisfies:
     `4 * ||s_k||^2 ≥ (5 * M - 4) * M`
   i.e., unscaled: `||s_k||^2 ≥ 5/4 - 1/M` (giving `S_2(2) ≥ sqrt(5)/2`).

3. **Exact R^3 Steinitz lower bound (`steinitz_r3_lower_bound`):**
   For every even `M ≥ 4`, consider the `M + 2` vectors in `R^3` (scaled by `M`,
   with `t = 1` and `c^2 = M^2 - 2` so every vector has exact squared norm `M^2`):
     - `M/2` copies of `(c, -1, -1)`
     - `M/2` copies of `(-c, -1, -1)`
     - `1` copy of `(0, M, 0)`
     - `1` copy of `(0, 0, M)`
   Their sum is `(0, 0, 0)`, every vector has squared norm `M^2`, and for EVERY
   ordering (with `0 ≤ j_a ≤ j_b ≤ M` horizontal vectors preceding the first
   and second axis balancers, in EITHER order `(B_y, B_z)` or `(B_z, B_y)`!),
   there exists a prefix `k` whose scaled squared norm satisfies:
     `2 * ||s_k||^2 ≥ (3 * M - 4) * M`
   i.e., unscaled: `||s_k||^2 ≥ 3/2 - 2/M` (giving `S_2(3) ≥ sqrt(6)/2`).

4. **General d-dimensional algebraic identity (`half_pair_sq_ge`):**
   For all integers `M, j`: `2 * ((M - j)^2 + j^2) ≥ M^2`.
-/

namespace SteinitzR3Lower

/-- Elementary integer sign sum for the first `j` horizontal vectors. -/
def signSum (sgn : Nat → Int) : Nat → Int
  | 0 => 0
  | j + 1 => signSum sgn j + sgn j

/-- A valid sign sequence assigns `+1` or `-1` to every index. -/
def ValidSigns (sgn : Nat → Int) : Prop :=
  ∀ i : Nat, sgn i = 1 ∨ sgn i = -1

/-- **Lemma 1a (`signSum_mod_two`):**
For any `±1` sequence, `signSum sgn j` has the same parity as `j`. -/
theorem signSum_mod_two (sgn : Nat → Int) (h : ValidSigns sgn) (j : Nat) :
    signSum sgn j % 2 = (j : Int) % 2 := by
  induction j with
  | zero => simp [signSum]
  | succ j ih =>
    simp only [signSum]
    rcases h j with hj | hj <;> rw [hj] <;> omega

/-- **Lemma 1b (`odd_pm_sum_sq_ge_one`):**
If `j` is odd, then the integer sum of any `j` signs in `{-1, +1}` has
`s * s ≥ 1`. -/
theorem odd_pm_sum_sq_ge_one (sgn : Nat → Int) (h : ValidSigns sgn)
    (j : Nat) (hodd : j % 2 = 1) :
    1 ≤ signSum sgn j * signSum sgn j := by
  have hmod := signSum_mod_two sgn h j
  have hne : signSum sgn j ≠ 0 := by omega
  have habs : 1 ≤ signSum sgn j ∨ signSum sgn j ≤ -1 := by omega
  rcases habs with hpos | hneg
  · have := Int.mul_le_mul hpos hpos (by omega) (by omega)
    simpa using this
  · have h1 : 1 ≤ -signSum sgn j := by omega
    have hmul := Int.mul_le_mul h1 h1 (by omega) (by omega)
    have heq : (-signSum sgn j) * (-signSum sgn j) = signSum sgn j * signSum sgn j := by
      simp [Int.neg_mul, Int.mul_neg]
    omega

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have := Int.mul_nonneg hn hn
    have heq : (-a) * (-a) = a * a := by simp [Int.neg_mul, Int.mul_neg]
    omega

/-- **Lemma 2 (`half_pair_sq_ge`):**
For all integers `M, j`: `2 * ((M - j)^2 + j^2) ≥ M^2`. -/
theorem half_pair_sq_ge (M j : Int) :
    M * M ≤ 2 * ((M - j) * (M - j) + j * j) := by
  have hsq : 0 ≤ (M - 2 * j) * (M - 2 * j) := int_sq_nonneg (M - 2 * j)
  have hid : 2 * ((M - j) * (M - j) + j * j) = M * M + (M - 2 * j) * (M - 2 * j) := by
    have e1 : (M - j) * (M - j) = M * M - 2 * (M * j) + j * j := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm j M]
      omega
    have e2 : (M - 2 * j) * (M - 2 * j) = M * M - 4 * (M * j) + 4 * (j * j) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hmj : M * (2 * j) = 2 * (M * j) := by
        rw [← Int.mul_assoc, Int.mul_comm M 2, Int.mul_assoc]
      have hjm : (2 * j) * M = 2 * (M * j) := by
        rw [Int.mul_comm (2 * j) M, hmj]
      have hjj : (2 * j) * (2 * j) = 4 * (j * j) := by
        rw [Int.mul_assoc, Int.mul_left_comm j 2 j, ← Int.mul_assoc]
        rfl
      rw [hmj, hjm, hjj]
      omega
    omega
  omega

/-- Helper: integer monotonicity for `a ≤ b` with `0 ≤ a`. -/
private theorem sq_le_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b :=
  Int.mul_le_mul hab hab ha (Int.le_trans ha hab)

/-- Scaled squared norm of a vector `(sx * c, y, z)` where `c^2 = M^2 - d` (`d = 1` in R^2, `d = 2` in R^3). -/
def scaledNorm2 (M d : Int) (sx y z : Int) : Int :=
  sx * sx * (M * M - d) + y * y + z * z

/-- **Theorem 1 (`bergstrom_r2_lower_bound`, `S_2(2) ≥ sqrt(5)/2`):**
For every even `M ≥ 2`, every `±1` sequence `sgn` (representing the order of
the `M/2` copies of `(c, -1)` and `M/2` copies of `(-c, -1)`), and every
placement `j ∈ [0, M]` of `(0, M)`, there exists a prefix `(sx, y)` achieved
by the ordering whose scaled squared norm satisfies:
  `4 * (sx^2 * (M^2 - 1) + y^2) ≥ (5 * M - 4) * M`
(i.e., unscaled `||s||^2 ≥ 5/4 - 1/M`).
The third coordinate is `0` throughout. -/
theorem bergstrom_r2_lower_bound (M : Nat) (hM : 2 ≤ M) (hMeven : M % 2 = 0)
    (sgn : Nat → Int) (hsgn : ValidSigns sgn) (j : Nat) (hj : j ≤ M) :
    ∃ (k : Nat) (afterB : Bool),
      k ≤ M ∧
      (afterB = false → k ≤ j) ∧
      (afterB = true → j ≤ k) ∧
      let y : Int := if afterB then (M : Int) - (k : Int) else -(k : Int)
      ((5 * (M : Int) - 4) * (M : Int)) ≤ 4 * scaledNorm2 M 1 (signSum sgn k) y 0 := by
  have hM_int : (2 : Int) ≤ (M : Int) := by omega
  have hMsq_ge : (0 : Int) ≤ (M : Int) * (M : Int) - 1 := by
    have := Int.mul_le_mul hM_int hM_int (by omega) (by omega)
    omega
  have hcore_half : ((5 * (M : Int) - 4) * (M : Int)) ≤
      4 * ((M : Int) * (M : Int) - 1 + ((M : Int) / 2 - 1) * ((M : Int) / 2 - 1)) := by
    let q : Int := (M : Int) / 2
    have hM2 : (M : Int) = 2 * q := by omega
    have h1 : (M : Int) * (M : Int) = 4 * (q * q) := by
      rw [hM2, Int.mul_assoc, Int.mul_left_comm q 2 q, ← Int.mul_assoc]
      rfl
    have h2 : (q - 1) * (q - 1) = q * q - 2 * q + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
      omega
    have hLHS : (5 * (M : Int) - 4) * (M : Int) = 5 * ((M : Int) * (M : Int)) - 4 * (M : Int) := by
      rw [Int.sub_mul, Int.mul_assoc]
    change (5 * (M : Int) - 4) * (M : Int) ≤ 4 * ((M : Int) * (M : Int) - 1 + (q - 1) * (q - 1))
    rw [hLHS, h2, h1]
    omega
  by_cases hj_big : M / 2 ≤ j
  · -- Pick odd `k ∈ {j, j - 1}` with `afterB = false`, so `k ≥ M/2 - 1` and `y = -k`
    by_cases hodd : j % 2 = 1
    · refine ⟨j, false, hj, fun _ => Nat.le_refl j, (by intro h; cases h), ?_⟩
      have hs := odd_pm_sum_sq_ge_one sgn hsgn j hodd
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hy_ge : (M : Int) / 2 - 1 ≤ (j : Int) := by omega
      have hy_nn : (0 : Int) ≤ (M : Int) / 2 - 1 := by omega
      have hy := sq_le_sq_of_nonneg hy_nn hy_ge
      have hneg_sq : (-(j : Int)) * (-(j : Int)) = (j : Int) * (j : Int) := by
        simp [Int.neg_mul, Int.mul_neg]
      simp only [scaledNorm2, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero, hneg_sq]
      omega
    · refine ⟨j - 1, false, by omega, fun _ => by omega, (by intro h; cases h), ?_⟩
      have hodd' : (j - 1) % 2 = 1 := by omega
      have hs := odd_pm_sum_sq_ge_one sgn hsgn (j - 1) hodd'
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hy_ge : (M : Int) / 2 - 1 ≤ ((j - 1 : Nat) : Int) := by omega
      have hy_nn : (0 : Int) ≤ (M : Int) / 2 - 1 := by omega
      have hy := sq_le_sq_of_nonneg hy_nn hy_ge
      have hneg_sq : (-((j - 1 : Nat) : Int)) * (-((j - 1 : Nat) : Int)) =
          ((j - 1 : Nat) : Int) * ((j - 1 : Nat) : Int) := by
        simp [Int.neg_mul, Int.mul_neg]
      simp only [scaledNorm2, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero, hneg_sq]
      omega
  · -- `j < M/2`: pick odd `k ∈ {j, j + 1}` with `afterB = true`, so `M - k ≥ M/2 - 1`
    by_cases hodd : j % 2 = 1
    · refine ⟨j, true, hj, (by intro h; cases h), fun _ => Nat.le_refl j, ?_⟩
      have hs := odd_pm_sum_sq_ge_one sgn hsgn j hodd
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hy_ge : (M : Int) / 2 - 1 ≤ (M : Int) - (j : Int) := by omega
      have hy_nn : (0 : Int) ≤ (M : Int) / 2 - 1 := by omega
      have hy := sq_le_sq_of_nonneg hy_nn hy_ge
      simp only [scaledNorm2, ↓reduceIte, Int.mul_zero, Int.add_zero]
      omega
    · refine ⟨j + 1, true, by omega, (by intro h; cases h), fun _ => by omega, ?_⟩
      have hodd' : (j + 1) % 2 = 1 := by omega
      have hs := odd_pm_sum_sq_ge_one sgn hsgn (j + 1) hodd'
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hy_ge : (M : Int) / 2 - 1 ≤ (M : Int) - ((j + 1 : Nat) : Int) := by omega
      have hy_nn : (0 : Int) ≤ (M : Int) / 2 - 1 := by omega
      have hy := sq_le_sq_of_nonneg hy_nn hy_ge
      simp only [scaledNorm2, ↓reduceIte, Int.mul_zero, Int.add_zero]
      omega

/-- Prefix state in the lifted `R^3` construction:
- `mode = 0`: before both balancers (`y = -k, z = -k`)
- `mode = 1`: strictly between the two balancers (`y = M - k, z = -k`)
- `mode = 2`: after both balancers (`y = M - k, z = M - k`)
(By `(y, z)` symmetry of the Euclidean norm, ordering `(B_z, B_y)` simply swaps `y` and `z`.) -/
def r3Norm2 (M : Int) (sx : Int) (k : Nat) (mode : Fin 3) : Int :=
  match mode with
  | ⟨0, _⟩ => scaledNorm2 M 2 sx (-(k : Int)) (-(k : Int))
  | ⟨1, _⟩ => scaledNorm2 M 2 sx ((M : Int) - (k : Int)) (-(k : Int))
  | ⟨2, _⟩ => scaledNorm2 M 2 sx ((M : Int) - (k : Int)) ((M : Int) - (k : Int))

/-- **Theorem 2 (`steinitz_r3_lower_bound`, `S_2(3) ≥ sqrt(6)/2`, `FC#12837`):**
For every even `M ≥ 4`, every `±1` sequence `sgn` (order of the `M/2` copies of
`(c, -1, -1)` and `M/2` copies of `(-c, -1, -1)` with `c^2 = M^2 - 2`), and
every placement `0 ≤ j1 ≤ j2 ≤ M` of the two axis balancers `(0, M, 0)` and
`(0, 0, M)` (in either order by symmetry), there exists a valid prefix `(k, mode)`
achieved by the ordering whose scaled squared norm satisfies:
  `2 * ||s||^2 ≥ (3 * M - 4) * M`
(i.e., unscaled `||s||^2 ≥ 3/2 - 2/M` for every `M ≥ 4`, proving `S_2(3) ≥ sqrt(6)/2`). -/
theorem steinitz_r3_lower_bound (M : Nat) (hM : 4 ≤ M) (hMeven : M % 2 = 0)
    (sgn : Nat → Int) (hsgn : ValidSigns sgn)
    (j1 j2 : Nat) (hj12 : j1 ≤ j2) (hj2M : j2 ≤ M) :
    ∃ (k : Nat) (mode : Fin 3),
      k ≤ M ∧
      (mode.val = 0 → k ≤ j1) ∧
      (mode.val = 1 → j1 ≤ k ∧ k ≤ j2) ∧
      (mode.val = 2 → j2 ≤ k) ∧
      ((3 * (M : Int) - 4) * (M : Int)) ≤ 2 * r3Norm2 M (signSum sgn k) k mode := by
  have hM_int : (4 : Int) ≤ (M : Int) := by omega
  have hMsq_ge : (0 : Int) ≤ (M : Int) * (M : Int) - 2 := by
    have := Int.mul_le_mul hM_int hM_int (by omega) (by omega)
    omega
  have hcore_half : ((3 * (M : Int) - 4) * (M : Int)) ≤
      2 * ((M : Int) * (M : Int) - 2 + 2 * (((M : Int) / 2 - 1) * ((M : Int) / 2 - 1))) := by
    let q : Int := (M : Int) / 2
    have hM2 : (M : Int) = 2 * q := by omega
    have h1 : (M : Int) * (M : Int) = 4 * (q * q) := by
      rw [hM2, Int.mul_assoc, Int.mul_left_comm q 2 q, ← Int.mul_assoc]
      rfl
    have h2 : (q - 1) * (q - 1) = q * q - 2 * q + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
      omega
    have hLHS : (3 * (M : Int) - 4) * (M : Int) = 3 * ((M : Int) * (M : Int)) - 4 * (M : Int) := by
      rw [Int.sub_mul, Int.mul_assoc]
    change (3 * (M : Int) - 4) * (M : Int) ≤ 2 * ((M : Int) * (M : Int) - 2 + 2 * ((q - 1) * (q - 1)))
    rw [hLHS, h2, h1]
    omega
  have hcore_mid : ((3 * (M : Int) - 4) * (M : Int)) ≤
      2 * ((M : Int) * (M : Int) - 2) + (M : Int) * (M : Int) := by
    have hLHS : (3 * (M : Int) - 4) * (M : Int) = 3 * ((M : Int) * (M : Int)) - 4 * (M : Int) := by
      rw [Int.sub_mul, Int.mul_assoc]
    omega
  by_cases h1 : M / 2 ≤ j1
  · -- Case 1: `j1 >= M/2`, pick odd `k ∈ {j1, j1 - 1}` in `mode = 0` (`y = z = -k`)
    by_cases hodd : j1 % 2 = 1
    · refine ⟨j1, ⟨0, by decide⟩, by omega, fun _ => Nat.le_refl j1,
        (by intro h; cases h), (by intro h; cases h), ?_⟩
      have hs := odd_pm_sum_sq_ge_one sgn hsgn j1 hodd
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hy := sq_le_sq_of_nonneg (a := (M : Int) / 2 - 1) (b := (j1 : Int)) (by omega) (by omega)
      have hneg_sq : (-(j1 : Int)) * (-(j1 : Int)) = (j1 : Int) * (j1 : Int) := by
        simp [Int.neg_mul, Int.mul_neg]
      simp only [r3Norm2, scaledNorm2, hneg_sq]
      omega
    · refine ⟨j1 - 1, ⟨0, by decide⟩, by omega, fun _ => by omega,
        (by intro h; cases h), (by intro h; cases h), ?_⟩
      have hodd' : (j1 - 1) % 2 = 1 := by omega
      have hs := odd_pm_sum_sq_ge_one sgn hsgn (j1 - 1) hodd'
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hy := sq_le_sq_of_nonneg (a := (M : Int) / 2 - 1) (b := ((j1 - 1 : Nat) : Int))
        (by omega) (by omega)
      have hneg_sq : (-((j1 - 1 : Nat) : Int)) * (-((j1 - 1 : Nat) : Int)) =
          ((j1 - 1 : Nat) : Int) * ((j1 - 1 : Nat) : Int) := by
        simp [Int.neg_mul, Int.mul_neg]
      simp only [r3Norm2, scaledNorm2, hneg_sq]
      omega
  by_cases h2 : j2 ≤ M / 2
  · -- Case 2: `j2 <= M/2`, pick odd `k ∈ {j2, j2 + 1}` in `mode = 2` (`y = z = M - k`)
    by_cases hodd : j2 % 2 = 1
    · refine ⟨j2, ⟨2, by decide⟩, by omega, (by intro h; cases h),
        (by intro h; cases h), fun _ => Nat.le_refl j2, ?_⟩
      have hs := odd_pm_sum_sq_ge_one sgn hsgn j2 hodd
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hy := sq_le_sq_of_nonneg (a := (M : Int) / 2 - 1) (b := (M : Int) - (j2 : Int))
        (by omega) (by omega)
      simp only [r3Norm2, scaledNorm2]
      omega
    · refine ⟨j2 + 1, ⟨2, by decide⟩, by omega, (by intro h; cases h),
        (by intro h; cases h), fun _ => by omega, ?_⟩
      have hodd' : (j2 + 1) % 2 = 1 := by omega
      have hs := odd_pm_sum_sq_ge_one sgn hsgn (j2 + 1) hodd'
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hy := sq_le_sq_of_nonneg (a := (M : Int) / 2 - 1) (b := (M : Int) - ((j2 + 1 : Nat) : Int))
        (by omega) (by omega)
      simp only [r3Norm2, scaledNorm2]
      omega
  · -- Case 3: `j1 < M/2 < j2`, pick odd `k ∈ {M/2, M/2 - 1}` in `mode = 1` (`y = M - k, z = -k`)
    by_cases hodd : (M / 2) % 2 = 1
    · refine ⟨M / 2, ⟨1, by decide⟩, by omega, (by intro h; cases h),
        fun _ => ⟨by omega, by omega⟩, (by intro h; cases h), ?_⟩
      have hs := odd_pm_sum_sq_ge_one sgn hsgn (M / 2) hodd
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hyz := half_pair_sq_ge (M : Int) ((M / 2 : Nat) : Int)
      have hneg_sq : (-((M / 2 : Nat) : Int)) * (-((M / 2 : Nat) : Int)) =
          ((M / 2 : Nat) : Int) * ((M / 2 : Nat) : Int) := by
        simp [Int.neg_mul, Int.mul_neg]
      simp only [r3Norm2, scaledNorm2, hneg_sq]
      omega
    · refine ⟨M / 2 - 1, ⟨1, by decide⟩, by omega, (by intro h; cases h),
        fun _ => ⟨by omega, by omega⟩, (by intro h; cases h), ?_⟩
      have hodd' : (M / 2 - 1) % 2 = 1 := by omega
      have hs := odd_pm_sum_sq_ge_one sgn hsgn (M / 2 - 1) hodd'
      have hx := Int.mul_le_mul_of_nonneg_right hs hMsq_ge
      rw [Int.one_mul] at hx
      have hyz := half_pair_sq_ge (M : Int) ((M / 2 - 1 : Nat) : Int)
      have hneg_sq : (-((M / 2 - 1 : Nat) : Int)) * (-((M / 2 - 1 : Nat) : Int)) =
          ((M / 2 - 1 : Nat) : Int) * ((M / 2 - 1 : Nat) : Int) := by
        simp [Int.neg_mul, Int.mul_neg]
      simp only [r3Norm2, scaledNorm2, hneg_sq]
      omega

/-- **Exact sum-to-zero and unit-norm check for the `R^3` family** (for every even `M >= 4`):
- `M/2` copies of `(+c, -1, -1)` + `M/2` copies of `(-c, -1, -1)` + `(0, M, 0)` + `(0, 0, M)`
  sums to `(0, 0, 0)`,
- Every vector has exact squared norm `M^2` (with `c^2 = M^2 - 2`). -/
theorem steinitz_r3_family_valid (M : Nat) (_hM : 4 ≤ M) (hMeven : M % 2 = 0) :
    let h := (M / 2 : Int)
    let c2 := (M : Int) * (M : Int) - 2
    -- Zero sum of (y, z) coordinates (and x cancels identically as h*c + h*(-c) = 0)
    (h * (-1) + h * (-1) + (M : Int) + 0 = 0) ∧
    (h * (-1) + h * (-1) + 0 + (M : Int) = 0) ∧
    -- Exact squared norm M^2 for all 4 vector types
    (c2 + (-1) * (-1) + (-1) * (-1) = (M : Int) * (M : Int)) ∧
    (0 + (M : Int) * (M : Int) + 0 = (M : Int) * (M : Int)) ∧
    (0 + 0 + (M : Int) * (M : Int) = (M : Int) * (M : Int)) := by
  omega

end SteinitzR3Lower

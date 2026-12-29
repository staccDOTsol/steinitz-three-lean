> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# steinitz-three-lean

Standalone, zero-import Lean `4.37.1` formalization of exact Euclidean Steinitz constant lower bounds in every dimension `d >= 2`, with emphasis on `d = 2` (Bergstrom 1931) and `d = 3` (`google-deepmind/formal-conjectures#12837`, `SteinitzThree`).

- Zero Mathlib, zero `Std`, zero imports (`0` imports total).
- Zero `sorry`, zero `native_decide`, zero custom axioms.
- Zero floating-point arithmetic and zero square roots: everything is exact over `Int` and `Nat`.
- Compiles cleanly with `lean -DautoImplicit=false SteinitzThree.lean` (`0` errors, `0` warnings).
- All 8 main theorems depend strictly on the standard three Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Main Theorems (`SteinitzThree.lean`)

Using the scaled Damsteeg-Halperin (1950) family `dhFamily d m` (`2m + (d - 1)` vectors in `Z^d` with denominator scale `D = 4m^2`, tilt `t = 2m`, and main component `a = D - (d - 1)`):

| Theorem | Statement |
| --- | --- |
| `steinitz_dh_norm_le_sq` | Every vector in `dhFamily d m` satisfies `sumSq d v <= D^2` (`d >= 1`, `d - 1 <= 4m^2`). |
| `steinitz_dh_sum_eq_zero` | `vecSum (dhFamily d m) i = 0` for all `i < d` (`d >= 2`). |
| `steinitz_dh_lower_sq` | For every odd `m >= 1` (`d - 1 < 4m^2`) and every `Perm (dhFamily d m) L`, some prefix `P` satisfies `4 * sumSq d (vecSum P) >= 4 * a^2 + (d - 1) * D^2`. |
| `steinitz_dh_lower_explicit` | Explicit lower bound: `4 * sumSq d (vecSum P) >= ((d + 3) * m^2 - 2 * (d - 1)) * (16 * m^2)`. |
| `steinitz_d_lower_sq_bound` | For all `d >= 2` and `q > 0`, `IsSteinitzSqBound d p q -> (d + 3) * q <= 4 * p` (i.e. `S_2(d) >= sqrt(d + 3) / 2`). |
| `steinitz_two_lower_sq_bound` | Bergstrom (1931) in `R^2`: `5 * q <= 4 * p` (`S_2(2) >= sqrt(5) / 2`). |
| `steinitz_three_lower_sq_bound` | Damsteeg-Halperin in `R^3` (`FC#12837`): `3 * q <= 2 * p` (`S_2(3) >= sqrt(6) / 2`). |
| `steinitz_three_tet_lower` | Concrete 4-vector regular tetrahedron in `Z^3` (`sumSq 3 v <= 3`, every permutation has a length-2 prefix with `sumSq 3 = 4`, giving `S_2(3) >= 2 / sqrt(3)`). |

## Alternative Direct Prefix-Parity Proof (`SteinitzR3Lower.lean`)

`SteinitzR3Lower.lean` (`351L`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `6/6` theorems strictly `[propext, Classical.choice, Quot.sound]`) gives an independent, direct prefix-parity proof of both sharp lower bounds over `Int`/`Nat` (parameterized by any `+-1` sequence `sgn`, strictly more general than balanced sequences):

- `signSum_mod_two`, `odd_pm_sum_sq_ge_one`: `j` odd implies `signSum sgn j ^ 2 >= 1`.
- `half_pair_sq_ge`: `2 * ((M - j)^2 + j^2) >= M^2` for all `M, j : Int`.
- `bergstrom_r2_lower_bound`: for every even `M >= 2`, `4 * ||s||^2 >= (5*M - 4)*M` (`S_2(2) >= sqrt(5)/2`).
- `steinitz_r3_lower_bound`: for every even `M >= 4`, `2 * ||s||^2 >= (3*M - 4)*M` (`S_2(3) >= sqrt(6)/2`).
- `steinitz_r3_family_valid`: exact zero-sum and squared-norm-`M^2` check for all 4 vector types.

(Minor doc nit: header line 11 writes `odd_pm_sum_abs_ge_one` for `odd_pm_sum_sq_ge_one`.)

## Exact 1D Bound & Grinberg-Sevast'yanov Engine (`SteinitzUpper.lean`)

`SteinitzUpper.lean` (`1,578L`, `67,557B`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `11/11` theorems strictly `[propext, Classical.choice, Quot.sound]`) proves the exact 1D Steinitz constant `S_2(1) = 1` over `Int` and every algebraic/LP building block of Grinberg-Sevast'yanov (1980) `S_2(d) <= d` over `Rat`:

- `steinitz_one_upper`, `steinitz_one_sq_upper`: exact 1D upper bound `S_2(1) <= 1` over `Int`.
- `steinitz_one_lower`: matching 1D lower bound `q <= p` (`[1, -1]` forces `S_2(1) >= 1`).
- `qDot_sq_le`, `qSumSq_add_le`: exact Euclidean Cauchy-Schwarz (discriminant proof) and squared triangle inequality over `Rat`.
- `exists_nonzero_kernel_vec`: constructive Gaussian elimination over `Rat` (`m < n` homogeneous equations in `n` variables admit a nonzero solution).
- `qSumSq_weighted_sum_le`, `qSumSq_vecSum_le_len`: exact weighted and unweighted sum norm bounds over `Rat`.
- `ratSum_add_freeIdxs_bound`: strict free-variable count lower bound when `0 < w[i] <= 1` and `ratSum w < w.length`.
- `steinitz_small_list_upper`: any ordering satisfies `sumSq <= d^2 * B^2` for lists of length `<= d`.
- `gs_subset_sum_bound`: any subset with feasible weights `w <= 1`, `ratSum w = k - d`, `qWeightedSum = 0` satisfies `sumSq (vecSum) <= d^2 * B^2`.

(Honest scope note: `SteinitzUpper.lean` proves exact `S_2(1) = 1` and the building blocks above; the final `gs_drop_one` simplex-step loop assembling `IsRatSteinitzSqBound d (d * d)` is not yet included. Minor docstring nit: header lines 12-24 mention `dot_sq_le`, `sumSq_add_le`, `steinitz_gs_upper`, `steinitz_two_upper_le_two`, and `steinitz_three_upper_le_three`, whereas the file exports `qDot_sq_le`, `qSumSq_add_le`, and stops cleanly at `gs_subset_sum_bound`.)

## Abstract Ordered-Field Building Blocks (`GrinbergSevastyanov.lean`)

`GrinbergSevastyanov.lean` (`491L`, `22,404B`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `3/3` headline theorems strictly `[propext, Classical.choice, Quot.sound]`) proves the 3 core abstract `OrdField` lemmas for Grinberg-Sevast'yanov (1980):

- `OrdField.exists_nonzero_hom`: complete from-scratch Gaussian elimination over ANY `OrdField` (`m < k` homogeneous equations in `k` unknowns admit a nonzero solution).
- `OrdField.exists_zero_weight`: core pigeonhole (`sum (1 - mu_i) = d + 1` with fractional sum `< d + 1` forces some `mu_j = 0`).
- `OrdField.grinberg_sevastyanov_prefix_bound`: `sum_{i < k} (1 - mu_i) * ||v_i|| <= d`.

(Honest scope note: header lines 9-32 list `exists_extremal_weights`, `grinberg_sevastyanov_step`, and `grinberg_sevastyanov` as target context; those full assembly theorems are not yet proved in `GrinbergSevastyanov.lean`. Prior-art context: `openai/math` `OAI.Analysis.Steinitz.Main` (Sep 2026) formalized the asymptotic `Theta(sqrt(d))` Euclidean Steinitz-Bergstrom theorem.)

## Complete Grinberg-Sevast'yanov Upper Bound (`SteinitzGS.lean`)

`SteinitzGS.lean` (`2,552L`, `114,171B`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `9/9` headline theorems strictly `[propext, Classical.choice, Quot.sound]`) closes the full end-to-end Grinberg-Sevast'yanov (1980) theorem `S_2(d) <= d` for ALL `d >= 1` over `Rat` with zero Mathlib:

- `gs_drop_one`: full constructive simplex-step drop-one loop (strong induction on `(freeIdxs w).length`) gluing `exists_nonzero_kernel_vec`, `expandFree`, `minStep_spec`, `step_stays_in_unit`, `step_hits_boundary`, and `freeIdxs_length_lt_of_drop`.
- `gs_upper_aux`: full backward induction from `k = n` down to `k = d + 1` (with `steinitz_small_list_upper` closing `k <= d`).
- `steinitz_gs_upper`: `IsRatSteinitzSqBound d ((d : Rat) * (d : Rat))` for ALL `d >= 1` (`S_2(d) <= d`).
- `steinitz_gs_upper_nat`: `IsRatSteinitzSqBound d ((d * d : Nat) : Rat)` for ALL `d >= 1`.
- `steinitz_two_upper_le_two`: `IsRatSteinitzSqBound 2 ((2 : Nat) * (2 : Nat))` (`S_2(2) <= 2`).
- `steinitz_three_upper_le_three`: `IsRatSteinitzSqBound 3 ((3 : Nat) * (3 : Nat))` (`S_2(3) <= 3`).

Combined with `SteinitzThree.lean`, this repository proves the complete, self-contained, zero-import Lean `4.37.1` two-sided bracket `sqrt(d + 3) / 2 <= S_2(d) <= d` for ALL `d >= 2` and exact `S_2(1) = 1`.

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false SteinitzThree.lean
lean -DautoImplicit=false SteinitzR3Lower.lean
lean -DautoImplicit=false SteinitzUpper.lean
lean -DautoImplicit=false GrinbergSevastyanov.lean
lean -DautoImplicit=false SteinitzGS.lean
shasum -a 256 -c SHA256SUMS.txt
```

To print axioms for all 8 main theorems:

```sh
{ cat SteinitzThree.lean; printf '
#print axioms SteinitzThree.steinitz_dh_norm_le_sq
#print axioms SteinitzThree.steinitz_dh_sum_eq_zero
#print axioms SteinitzThree.steinitz_dh_lower_sq
#print axioms SteinitzThree.steinitz_dh_lower_explicit
#print axioms SteinitzThree.steinitz_d_lower_sq_bound
#print axioms SteinitzThree.steinitz_two_lower_sq_bound
#print axioms SteinitzThree.steinitz_three_lower_sq_bound
#print axioms SteinitzThree.steinitz_three_tet_lower
'; } | lean -DautoImplicit=false --stdin
```

## Author

Jarett Dunn (`@staccoverflow`). Licensed under the MIT License.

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

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false SteinitzThree.lean
lean -DautoImplicit=false SteinitzR3Lower.lean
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

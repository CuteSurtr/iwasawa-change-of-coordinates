# Current Blockers and Status

> **Status, 2026-09-28.** Partly out of date. The integration formula is proved in
> `IwasawaIntegration.lean` by Haar uniqueness, so the Route B items listed as
> remaining below (B1c' steps 3 to 5, B1d, B2b, Level 3) are no longer needed for
> it. The Cayley density blocker still stands, but only for the explicit
> description of Haar measure on `K`. The build now runs from this repository's
> own `lakefile.toml`, not from a parent Lake project. See the README for the
> current state.
>
> **Status, 1 December 2026 (KST).** The Cayley density blocker is closed: the chart domain is
> nonempty for every `k0` in `SO(n)` (`IwasawaCayleyDomain.lean`), and Haar measure on
> `SO(n)` in Cayley coordinates (meaning `haarK` restricted to `SO(n)`) is proved up to a
> constant (`IwasawaHaarKInvariant.lean`). There is no active blocker left for the explicit
> description of Haar measure on `K`, except that the constant is not computed.

This file is a current status note for the Iwasawa change-of-coordinates
project. Older status logs have been superseded by the proved
diffeomorphism and derivative layers.

## Verified Core Status

- Active branch `haar-polynull`. The namespace for the project declarations
  is `IwasawaCoC` (the Haar layers live under `IwasawaCoC.Complete`).
- `lake build` succeeds from the parent Lake project root.
- The whole `iwasawa_change_of_coords/` subtree has ZERO active Lean `sorry`,
  `admit`, or `axiom` declarations and builds clean.
- `IwasawaCoC.contMDiff_iwasawaSymm` depends only on
  `[propext, Classical.choice, Quot.sound]`.
- `IwasawaCoC.iwasawaDiffeomorph` depends only on
  `[propext, Classical.choice, Quot.sound]`.
- `IwasawaCoC.mfderiv_iwasawaMap_at_factored` depends only on
  `[propext, Classical.choice, Quot.sound]`.
- The diffeomorphism and manifold derivative layers are closed (unchanged).

## Derivative Layer

The general derivative theorem is closed:

```lean
IwasawaCoC.mfderiv_iwasawaMap_at_factored
```

Its right-hand side is the direct chart-level matrix Leibniz map

```lean
iwasawaMatrixLeibnizCLM k a u
```

This is the actual derivative of `iwasawaMap` in the current charts.
The Cayley chart convention contributes the `-2` factor on the `K`
component.

The older

```lean
lieTwistCLM a
```

is retained as an auxiliary source twist. It is useful for isolating the
`A`-action on `NN` and for recognizing the positive-root density factor,
but it is not the full derivative of `iwasawaMap` in the current chart
convention.

## Jacobian Layer

`IwasawaJacobianExplicit.lean` proves the explicit determinant formula

```lean
adNN_det_eq_pair_product
```

which computes

```text
det(adNN a) = ∏_{i<j} a_i / a_j.
```

This is the positive-root product expected in the Iwasawa measure
formula. This auxiliary determinant is now connected to the determinant of
the actual derivative: `absDetInIwasawaBases_fderiv_iwasawaCharted_general`
(IwasawaComplete.lean) gives `|det fderiv|` of `iwasawaCharted` as
`absDetInIwasawaBases`, and
`absDetInIwasawaBases_one_a_one_eq_scaled_det_pow_mul_det_adNN`
(IwasawaJacobianExplicit.lean) folds in `adNN_det_eq_pair_product` with the
chart constants explicit (the `2^{n(n-1)/2} . |det a|^n . |det adNN a|`
form). The Jacobian and derivative layers are closed and axiom clean.

## Haar Bridge (axiom removed)

`IwasawaBridge.lean` previously declared one explicit axiom,
`iwasawa_haar_pushforward_bridge`, as future facing scaffolding. That axiom
has been REMOVED: it now survives only as prose in comments
(IwasawaBridge.lean and IwasawaComplete.lean), and the whole subtree is
axiom clean. The real Haar/change-of-variables development now lives in the
`IwasawaHaar.lean` / `IwasawaHaarK.lean` / `PolynomialNullSet.lean` files
under `IwasawaCoC.Complete` and proceeds via the Route B change-of-variables
program (see `RouteAssessment.md`), not via a single bridge axiom.

## Former Active Blocker, closed 1 December 2026 (KST)

The single active blocker was recorded as density of the Cayley image in `SO(n)`, because
that would give the nonemptiness that B1c' step 2 needs over all of `SO(n)`. The nonemptiness
is now proved directly, and the density follows from it instead of being an input.

What was already there: the B1c' step 2 measure core `cayleyLeftDom_compl_null` in
`IwasawaHaarK.lean` (if `cayleyLeftDom k0` is nonempty then its complement, the set the chart
misses, has `volSk` measure zero) and the generic case
`cayleyLeftDom_nonempty_of_one_add_unit` (take `X = 0` when `1 + k0` is invertible).

What is proved now, for `k0` in `K n = O(n)` and every `n`:

- `CayleySignChoice.lean`: some diagonal sign matrix `D` has `1 + k0 D` invertible, because the
  determinants of `1 + D k0` over all sign choices add up to `2 ^ n`.
- `CayleySignPath.lean`: a curve of orthogonal matrices that starts at a block diagonal matrix
  with blocks `1` and `-1` (the second of even size) and has `1 + R` invertible for `t != 0`.
- `CayleySignSplit.lean` joins the two. For `det k0 = 1` the sign matrix has determinant `1`,
  so an even number of minus signs; splitting the indices identifies `D` with the start of the
  curve, and by continuity `1 + k0 R` stays invertible for small `t`
  (`Matrix.exists_orthogonal_det_one_add_ne_zero_and_mul`).
- `IwasawaCayleyDomain.lean`: `cayleyLeftDom_nonempty_of_det_eq_one`, with no condition on the
  spectrum of `k0`; the exact criterion `cayleyLeftDom_nonempty_iff` (nonempty if and only if
  `det k0 = 1`); `cayleyLeftDom_compl_null_of_det_eq_one` (B1c' step 2 on all of `SO(n)`) and
  `cayleyLeftDom_compl_null_iff`.

Consequences in the same file: `cayleyLeftDom k0` is dense in `Sk n` for `k0` in `SO(n)`
(`dense_cayleyLeftDom`); the closure of the Cayley image in `O(n)` is `SO(n)`
(`closure_range_cayleyToK`); every element of `SO(n)` is a product of two Cayley transforms
(`exists_cayleyToK_mul_cayleyToK_iff`); `SO(n)` is path connected
(`isPathConnected_det_eq_one`).

B1c' steps 3 to 5 and B1d are in `IwasawaHaarKInvariant.lean`: the derivative of the Mobius
translation (`hasFDerivAt_cayleyLeftMap`), the density transformation
(`abs_det_mul_rhoK_cayleyLeftMap`), left invariance of `nuK` under `SO(n)`
(`map_mul_left_nuK`), finiteness (`instIsFiniteMeasure_nuK`),
`nuK = c . haarK` restricted to `SO(n)` with `c > 0` (`nuK_eq_smul_restrict_haarK`), the
`det = -1` component for `n >= 1` as a translate (`smul_haarK_eq_nuK_add_map`), and that the
matrices of `SO(n)` with eigenvalue `-1` form a Haar null set (`haarK_detOne_inter_eq_zero`).

CORRECTNESS NOTE. The target `nuK = c . haarK` on all of `O(n)`, as in
`nuK_eq_smul_haarK_of_invariant`, is false for `n >= 1`: `nuK` is concentrated on `SO(n)`, so it
is not left invariant under `O(n)` (`not_isMulLeftInvariant_nuK`).

## Remaining Work

- B2a (Level 2 measure half) has LANDED, axiom clean in `IwasawaHaar.lean`
  (`nuG_lintegral_eq_setLIntegral_coord`,
  `haarG_lintegral_eq_smul_setLIntegral_coord`): the `haarG` integral equals
  a positive scalar times a coordinate Lebesgue integral weighted by
  `detWeightCoord` over `Set.range gToCoord`. It was independent of the
  density gap for the K factor.
- The PHASE-2 discharge for all `SO(n)`, B1c' steps 3, 4 and 5, the `det = -1` component and
  B1d (in the corrected form above) are done.
- Not done: the value of the constant `c`. B2b (area formula on `iwasawaCharted`) and
  Level 3 (B3a/B3b/B3c) of this route are not done either, and are not needed: the integration
  formula is proved in `IwasawaIntegration.lean` by another route.

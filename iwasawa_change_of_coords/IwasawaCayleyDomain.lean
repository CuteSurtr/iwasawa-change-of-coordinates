/-
# IwasawaCayleyDomain.lean

The chart domain `cayleyLeftDom k₀` of the Möbius left translation is nonempty for every
`k₀ ∈ SO(n)`, also when `-1` is an eigenvalue of `k₀`. This is the step that `IwasawaHaarK.lean`
and `KDensityPlan.md` left open.

The proof does not go through density of the Cayley image or connectedness of `SO(n)`. The
determinant expansion of `CayleySignChoice.lean` gives a diagonal sign matrix `D` with
`1 + k₀ D` invertible, the rotation curve of `CayleySignPath.lean` moves `D` into the Cayley chart
without losing that, and `CayleySignSplit.lean` joins the two.

What follows from it here: `cayleyLeftDom k₀` is nonempty exactly when `det k₀ = 1`
(`cayleyLeftDom_nonempty_iff`), its complement is `volSk`-null exactly when `det k₀ = 1`
(`cayleyLeftDom_compl_null_iff`), it is dense in `Sk n` for `k₀ ∈ SO(n)` (`dense_cayleyLeftDom`),
the closure of the Cayley image in `O(n)` is `SO(n)` (`closure_range_cayleyToK`), every element of
`SO(n)` is a product of two Cayley transforms (`exists_cayleyToK_mul_cayleyToK_iff`), and `SO(n)`
is path connected (`isPathConnected_det_eq_one`).
-/

import iwasawa_change_of_coords.IwasawaHaarK
import iwasawa_change_of_coords.CayleySignSplit

namespace IwasawaCoC

open Matrix Iwasawa MeasureTheory Module
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Complete

attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpNormedAddCommGroup
attribute [local instance] Matrix.linftyOpNormedSpace
attribute [local instance] Matrix.linftyOpNonUnitalSemiNormedRing
attribute [local instance] Matrix.linftyOpSemiNormedRing
attribute [local instance] Matrix.linftyOpNonUnitalNormedRing
attribute [local instance] Matrix.linftyOpNormedRing
attribute [local instance] Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

/-! ## Determinants on the chart -/

/-- The Cayley transform of a skew-symmetric matrix has determinant one. -/
theorem det_cayleyToK (X : Sk n) : (cayleyToK X).1.det = 1 :=
  Matrix.det_eq_one_of_mul_transpose_eq_one_of_det_one_add_ne_zero _ (cayleyToK X).2
    (cayleyEquiv X).2.2.ne_zero

/-- If the chart domain of `k₀` contains a point, then `k₀` has determinant one. -/
theorem det_eq_one_of_mem_cayleyLeftDom (k₀ : K n) {X : Sk n} (hX : X ∈ cayleyLeftDom k₀) :
    k₀.1.det = 1 := by
  have hX' : IsUnit (1 + k₀.1 * cayley X.1).det := hX
  have h : (k₀.1 * cayley X.1).det = 1 :=
    Matrix.det_eq_one_of_mul_transpose_eq_one_of_det_one_add_ne_zero _
      (isOrthogonal_k_mul_cayley k₀ X) hX'.ne_zero
  have hX1 : (cayley X.1).det = 1 := det_cayleyToK X
  rwa [Matrix.det_mul, hX1, mul_one] at h

/-! ## Nonemptiness on `SO(n)` -/

/-- **The chart domain is nonempty on all of `SO(n)`.** No condition on the spectrum of `k₀`. -/
theorem cayleyLeftDom_nonempty_of_det_eq_one (k₀ : K n) (h : k₀.1.det = 1) :
    (cayleyLeftDom k₀).Nonempty := by
  obtain ⟨R, hR, hR1, hkR⟩ :=
    Matrix.exists_orthogonal_det_one_add_ne_zero_and_mul k₀.1 k₀.2 h
  have hU : IsUnit (1 + R).det := hR1.isUnit
  refine ⟨⟨cayleyInv R, cayleyInv_isSkew R hR hU⟩, ?_⟩
  show IsUnit (1 + k₀.1 * cayley (cayleyInv R)).det
  rw [cayley_cayleyInv R hU]
  exact hkR.isUnit

/-- **Exact criterion.** The chart domain of `k₀ ∈ O(n)` is nonempty if and only if
`k₀ ∈ SO(n)`. -/
theorem cayleyLeftDom_nonempty_iff (k₀ : K n) :
    (cayleyLeftDom k₀).Nonempty ↔ k₀.1.det = 1 :=
  ⟨fun ⟨_, hX⟩ => det_eq_one_of_mem_cayleyLeftDom k₀ hX, cayleyLeftDom_nonempty_of_det_eq_one k₀⟩

/-- On the component of determinant `-1` the chart domain is empty. -/
theorem cayleyLeftDom_eq_empty_of_det_eq_neg_one (k₀ : K n) (h : k₀.1.det = -1) :
    cayleyLeftDom k₀ = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, cayleyLeftDom_nonempty_iff, h]
  norm_num

/-! ## The chart-miss set is null exactly on `SO(n)` -/

/-- `volSk` is an additive Haar measure on `Sk n`. -/
instance instIsAddHaarMeasure_volSk : (volSk (n := n)).IsAddHaarMeasure := by
  unfold volSk
  infer_instance

/-- **Step 2 on all of `SO(n)`.** For `k₀ ∈ SO(n)` the complement of the chart domain is
`volSk`-null, without a nonemptiness hypothesis. -/
theorem cayleyLeftDom_compl_null_of_det_eq_one (k₀ : K n) (h : k₀.1.det = 1) :
    volSk (cayleyLeftDom k₀)ᶜ = 0 :=
  cayleyLeftDom_compl_null k₀ (cayleyLeftDom_nonempty_of_det_eq_one k₀ h)

/-- The complement of the chart domain of `k₀ ∈ O(n)` is `volSk`-null if and only if
`k₀ ∈ SO(n)`. -/
theorem cayleyLeftDom_compl_null_iff (k₀ : K n) :
    volSk (cayleyLeftDom k₀)ᶜ = 0 ↔ k₀.1.det = 1 := by
  refine ⟨fun h => ?_, cayleyLeftDom_compl_null_of_det_eq_one k₀⟩
  rw [← cayleyLeftDom_nonempty_iff]
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne, Set.compl_empty] at h
  exact IsOpen.measure_ne_zero volSk isOpen_univ Set.univ_nonempty h

/-! ## Density of the chart domain and of the Cayley image -/

/-- For `k₀ ∈ SO(n)` the chart domain is dense in `Sk n`. -/
theorem dense_cayleyLeftDom (k₀ : K n) (h : k₀.1.det = 1) : Dense (cayleyLeftDom k₀) := by
  have hae : ∀ᵐ X ∂(volSk (n := n)), X ∈ cayleyLeftDom k₀ :=
    cayleyLeftDom_compl_null_of_det_eq_one k₀ h
  exact Measure.dense_of_ae hae

/-- `cayley 0 = 1`. -/
theorem cayleyToK_zero : cayleyToK (0 : Sk n) = 1 := by
  apply Subtype.ext
  show cayley ((0 : Sk n) : Matrix (Fin n) (Fin n) ℝ) = 1
  simp [cayley]

/-- The Cayley image is the set of orthogonal matrices without the eigenvalue `-1`. -/
theorem range_cayleyToK :
    Set.range (cayleyToK : Sk n → K n) = {k : K n | (1 + k.1).det ≠ 0} := by
  ext k
  constructor
  · rintro ⟨X, rfl⟩
    exact (cayleyEquiv X).2.2.ne_zero
  · intro hk
    have hU : IsUnit (1 + k.1).det := isUnit_iff_ne_zero.mpr hk
    exact ⟨⟨cayleyInv k.1, cayleyInv_isSkew k.1 k.2 hU⟩,
      Subtype.ext (cayley_cayleyInv k.1 hU)⟩

/-- **Density of the Cayley image in `SO(n)`.** The closure in `O(n)` of the set of Cayley
transforms of skew-symmetric matrices is the set of orthogonal matrices of determinant one. -/
theorem closure_range_cayleyToK :
    closure (Set.range (cayleyToK : Sk n → K n)) = {k : K n | k.1.det = 1} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ?_
    · rintro _ ⟨X, rfl⟩
      exact det_cayleyToK X
    · exact isClosed_eq continuous_subtype_val.matrix_det continuous_const
  · intro k hk
    have hcont : Continuous fun X : Sk n => k * cayleyToK X :=
      continuous_const.mul continuous_cayleyToK
    have hmem : (0 : Sk n) ∈ closure (cayleyLeftDom k) := dense_cayleyLeftDom k hk 0
    have hmaps : Set.MapsTo (fun X : Sk n => k * cayleyToK X) (cayleyLeftDom k)
        (Set.range (cayleyToK : Sk n → K n)) := fun X hX =>
      ⟨cayleyLeftTransSk k hX, cayleyToK_cayleyLeftTransSk k hX⟩
    have h0 := map_mem_closure hcont hmem hmaps
    simpa [cayleyToK_zero] using h0

/-! ## Products of two Cayley transforms -/

/-- `cayley (-X)` is the inverse of `cayley X`. -/
theorem cayleyToK_mul_cayleyToK_neg (X : Sk n) : cayleyToK X * cayleyToK (-X) = 1 := by
  have h1 : IsUnit (1 + X.1).det := one_add_skew_isUnit X
  have h2 : IsUnit (1 - X.1).det := by
    have h := one_add_skew_isUnit (-X)
    rwa [show ((-X : Sk n) : Matrix (Fin n) (Fin n) ℝ) = -X.1 from rfl, ← sub_eq_add_neg] at h
  apply Subtype.ext
  show (1 - X.1) * (1 + X.1)⁻¹ * ((1 - -X.1) * (1 + -X.1)⁻¹) = 1
  rw [sub_neg_eq_add, ← sub_eq_add_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + X.1)⁻¹,
    Matrix.nonsing_inv_mul _ h1, Matrix.one_mul, Matrix.mul_nonsing_inv _ h2]

/-- The inverse of a Cayley transform is the Cayley transform of the negative. -/
theorem inv_cayleyToK (X : Sk n) : (cayleyToK X)⁻¹ = cayleyToK (-X) :=
  inv_eq_of_mul_eq_one_right (cayleyToK_mul_cayleyToK_neg X)

/-- **`SO(n)` is the product of two copies of the Cayley image.** -/
theorem exists_cayleyToK_mul_cayleyToK_iff (k : K n) :
    (∃ X Y : Sk n, cayleyToK X * cayleyToK Y = k) ↔ k.1.det = 1 := by
  constructor
  · rintro ⟨X, Y, rfl⟩
    rw [K_coe_mul, Matrix.det_mul, det_cayleyToK, det_cayleyToK, one_mul]
  · intro h
    obtain ⟨X, hX⟩ := cayleyLeftDom_nonempty_of_det_eq_one k h
    refine ⟨cayleyLeftTransSk k hX, -X, ?_⟩
    rw [cayleyToK_cayleyLeftTransSk, ← inv_cayleyToK, mul_inv_cancel_right]

/-- **`SO(n)` is path connected**, as a subset of `O(n)`. -/
theorem isPathConnected_det_eq_one : IsPathConnected {k : K n | k.1.det = 1} := by
  have hcont : Continuous fun p : Sk n × Sk n => cayleyToK p.1 * cayleyToK p.2 :=
    (continuous_cayleyToK.comp continuous_fst).mul (continuous_cayleyToK.comp continuous_snd)
  have hrange : Set.range (fun p : Sk n × Sk n => cayleyToK p.1 * cayleyToK p.2)
      = {k : K n | k.1.det = 1} := by
    ext k
    rw [Set.mem_setOf_eq, ← exists_cayleyToK_mul_cayleyToK_iff]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
    · rintro ⟨X, Y, rfl⟩
      exact ⟨(X, Y), rfl⟩
  rw [← hrange]
  exact isPathConnected_range hcont

/-! ## Axiom check

Each `#print axioms` below is wrapped in `#guard_msgs`, so `lake build` fails if one of
these results ever depends on `sorryAx` or on an axiom beyond the standard three. -/

/-- info: 'IwasawaCoC.Complete.cayleyLeftDom_nonempty_of_det_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cayleyLeftDom_nonempty_of_det_eq_one

/-- info: 'IwasawaCoC.Complete.cayleyLeftDom_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cayleyLeftDom_nonempty_iff

/-- info: 'IwasawaCoC.Complete.cayleyLeftDom_eq_empty_of_det_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cayleyLeftDom_eq_empty_of_det_eq_neg_one

/-- info: 'IwasawaCoC.Complete.cayleyLeftDom_compl_null_of_det_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cayleyLeftDom_compl_null_of_det_eq_one

/-- info: 'IwasawaCoC.Complete.cayleyLeftDom_compl_null_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cayleyLeftDom_compl_null_iff

/-- info: 'IwasawaCoC.Complete.dense_cayleyLeftDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dense_cayleyLeftDom

/-- info: 'IwasawaCoC.Complete.range_cayleyToK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms range_cayleyToK

/-- info: 'IwasawaCoC.Complete.closure_range_cayleyToK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closure_range_cayleyToK

/-- info: 'IwasawaCoC.Complete.exists_cayleyToK_mul_cayleyToK_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_cayleyToK_mul_cayleyToK_iff

/-- info: 'IwasawaCoC.Complete.isPathConnected_det_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_det_eq_one

end Complete

end IwasawaCoC

/-
# IwasawaHaarKInvariant.lean

Haar measure on `SO(n)` in Cayley coordinates.

`IwasawaHaarK.lean` defines the candidate measure `nuK`, the image under the Cayley chart of the
density `|det (1 + X)|^{-(n-1)}` on skew-symmetric matrices. This file proves

* `map_mul_left_nuK`: `nuK` is invariant under left multiplication by every `k₀ ∈ SO(n)`. This is
  the change of variables along the Möbius translation, and it uses that its domain is co-null
  (`cayleyLeftDom_compl_null_of_det_eq_one`);
* `instIsFiniteMeasure_nuK`: `nuK` is finite;
* `nuK_eq_smul_restrict_haarK`: `nuK` is a positive multiple of Haar measure on `O(n)` restricted
  to `SO(n)`, and `lintegral_restrict_haarK` is the same statement as an integral formula;
* `haarK_detOne_inter_eq_zero`: the matrices of `SO(n)` with eigenvalue `-1` form a Haar null set;
* `smul_haarK_eq_nuK_add_map`: for a fixed `r ∈ O(n)` of determinant `-1`, Haar measure on `O(n)`
  is a positive multiple of `nuK` plus the image of `nuK` under left multiplication by `r`;
* `not_isMulLeftInvariant_nuK`: for `n ≥ 1` the measure `nuK` is not left invariant under all of
  `O(n)`, so the hypotheses of `nuK_eq_smul_haarK_of_invariant` can only be met for `n = 0`.

The constant is not computed.
-/

import iwasawa_change_of_coords.IwasawaCayleyDomain
import iwasawa_change_of_coords.IwasawaIntegration
import Mathlib.MeasureTheory.Function.Jacobian

namespace IwasawaCoC

open Matrix Iwasawa MeasureTheory Module
open scoped ENNReal NNReal Topology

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

/-! ## The Möbius translation as a map of `Sk n` -/

/-- The Möbius translation `Ψ k₀` as a total map `Sk n → Sk n`. On `cayleyLeftDom k₀` it is
`cayleyLeftTransSk` (`cayleyLeftMap_eq`); elsewhere it is the skew part of a matrix without
meaning, and is never used. -/
noncomputable def cayleyLeftMap (k₀ : K n) (X : Sk n) : Sk n := skProj (cayleyLeftTrans k₀ X)

lemma cayleyLeftMap_eq (k₀ : K n) {X : Sk n} (hX : X ∈ cayleyLeftDom k₀) :
    cayleyLeftMap k₀ X = cayleyLeftTransSk k₀ hX :=
  skProj_subtype_val (cayleyLeftTransSk k₀ hX)

/-- On the domain, the Cayley chart turns `cayleyLeftMap k₀` into left multiplication by `k₀`. -/
lemma cayleyToK_cayleyLeftMap (k₀ : K n) {X : Sk n} (hX : X ∈ cayleyLeftDom k₀) :
    cayleyToK (cayleyLeftMap k₀ X) = k₀ * cayleyToK X := by
  rw [cayleyLeftMap_eq k₀ hX, cayleyToK_cayleyLeftTransSk]

/-- The Cayley chart is injective. -/
lemma cayleyToK_injective : Function.Injective (cayleyToK : Sk n → K n) := by
  intro X Y h
  have h' : cayley X.1 = cayley Y.1 := congrArg Subtype.val h
  apply Subtype.ext
  rw [← cayleyInv_cayley X, ← cayleyInv_cayley Y, h']

lemma injOn_cayleyLeftMap (k₀ : K n) : Set.InjOn (cayleyLeftMap k₀) (cayleyLeftDom k₀) := by
  intro X hX Y hY h
  have h' := congrArg cayleyToK h
  rw [cayleyToK_cayleyLeftMap k₀ hX, cayleyToK_cayleyLeftMap k₀ hY] at h'
  exact cayleyToK_injective (mul_left_cancel h')

lemma cayleyLeftMap_mem (k₀ : K n) {X : Sk n} (hX : X ∈ cayleyLeftDom k₀) :
    cayleyLeftMap k₀ X ∈ cayleyLeftDom k₀⁻¹ := by
  show IsUnit (1 + (k₀⁻¹ * cayleyToK (cayleyLeftMap k₀ X)).1).det
  rw [cayleyToK_cayleyLeftMap k₀ hX, inv_mul_cancel_left]
  exact (cayleyEquiv X).2.2

/-- The image under `cayleyLeftMap k₀` of the domain points whose left translate lies in `s`. -/
lemma image_cayleyLeftMap (k₀ : K n) (s : Set (K n)) :
    cayleyLeftMap k₀ '' (cayleyLeftDom k₀ ∩ cayleyToK ⁻¹' ((fun k => k₀ * k) ⁻¹' s))
      = cayleyLeftDom k₀⁻¹ ∩ cayleyToK ⁻¹' s := by
  ext Y
  constructor
  · rintro ⟨X, ⟨hX, hXs⟩, rfl⟩
    refine ⟨cayleyLeftMap_mem k₀ hX, ?_⟩
    rw [Set.mem_preimage, cayleyToK_cayleyLeftMap k₀ hX]
    exact hXs
  · rintro ⟨hY, hYs⟩
    have hX : cayleyLeftMap k₀⁻¹ Y ∈ cayleyLeftDom k₀ := by
      have h := cayleyLeftMap_mem k₀⁻¹ hY
      rwa [inv_inv] at h
    have hcX : cayleyToK (cayleyLeftMap k₀⁻¹ Y) = k₀⁻¹ * cayleyToK Y :=
      cayleyToK_cayleyLeftMap k₀⁻¹ hY
    refine ⟨cayleyLeftMap k₀⁻¹ Y, ⟨hX, ?_⟩, ?_⟩
    · show k₀ * cayleyToK (cayleyLeftMap k₀⁻¹ Y) ∈ s
      rw [hcX, mul_inv_cancel_left]
      exact hYs
    · apply cayleyToK_injective
      rw [cayleyToK_cayleyLeftMap k₀ hX, hcX, mul_inv_cancel_left]

/-! ## Step 3: the derivative -/

/-- For orthogonal `Q` with `1 + Q` invertible, `((1 + Q)⁻¹)ᵀ = (1 + Q)⁻¹ Q`. -/
lemma transpose_inv_one_add_of_isOrthogonal {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonal Q) (h : IsUnit (1 + Q).det) :
    ((1 + Q)⁻¹).transpose = (1 + Q)⁻¹ * Q := by
  have hQ' : Q * Q.transpose = 1 := hQ
  rw [Matrix.transpose_nonsing_inv]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.mul_one, hQ', add_comm Q 1, Matrix.nonsing_inv_mul _ h]

/-- `cayley X · ((1 + X)⁻¹)ᵀ = (1 + X)⁻¹` for skew-symmetric `X`. -/
lemma cayley_mul_transpose_inv_one_add (X : Sk n) :
    cayley X.1 * ((1 + X.1)⁻¹).transpose = (1 + X.1)⁻¹ := by
  have h1 : IsUnit (1 + X.1).det := one_add_skew_isUnit X
  have hT : (1 + X.1).transpose = 1 - X.1 := by
    rw [Matrix.transpose_add, Matrix.transpose_one, show X.1.transpose = -X.1 from X.2,
      ← sub_eq_add_neg]
  have h2 : IsUnit (1 - X.1).det := by
    rw [← hT, Matrix.det_transpose]
    exact h1
  have hcomm : (1 - X.1) * (1 + X.1) = (1 + X.1) * (1 - X.1) := by noncomm_ring
  rw [Matrix.transpose_nonsing_inv, hT]
  show (1 - X.1) * (1 + X.1)⁻¹ * (1 - X.1)⁻¹ = (1 + X.1)⁻¹
  calc (1 - X.1) * (1 + X.1)⁻¹ * (1 - X.1)⁻¹
      = (1 - X.1) * ((1 - X.1) * (1 + X.1))⁻¹ := by rw [Matrix.mul_inv_rev, Matrix.mul_assoc]
    _ = (1 - X.1) * ((1 + X.1) * (1 - X.1))⁻¹ := by rw [hcomm]
    _ = (1 + X.1)⁻¹ := by
        rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2, Matrix.one_mul]

/-- The matrix `B = (1 + X)⁻¹ (1 + k₀ · cayley X)⁻¹` for which the derivative of the Möbius
translation is `δ ↦ (2B)ᵀ δ (2B)`. -/
noncomputable def cayleyLeftSandwich (k₀ : K n) (X : Sk n) : Matrix (Fin n) (Fin n) ℝ :=
  (1 + X.1)⁻¹ * (1 + k₀.1 * cayley X.1)⁻¹

lemma transpose_cayleyLeftSandwich (k₀ : K n) {X : Sk n} (hX : X ∈ cayleyLeftDom k₀) :
    (cayleyLeftSandwich k₀ X).transpose
      = (1 + k₀.1 * cayley X.1)⁻¹ * k₀.1 * (1 + X.1)⁻¹ := by
  rw [cayleyLeftSandwich, Matrix.transpose_mul,
    transpose_inv_one_add_of_isOrthogonal (isOrthogonal_k_mul_cayley k₀ X) hX]
  calc (1 + k₀.1 * cayley X.1)⁻¹ * (k₀.1 * cayley X.1) * ((1 + X.1)⁻¹).transpose
      = (1 + k₀.1 * cayley X.1)⁻¹ * k₀.1 * (cayley X.1 * ((1 + X.1)⁻¹).transpose) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + k₀.1 * cayley X.1)⁻¹ * k₀.1 * (1 + X.1)⁻¹ := by
        rw [cayley_mul_transpose_inv_one_add]

/-- **Step 3.** At a point `X` of its domain, the Möbius translation has derivative
`δ ↦ (2B)ᵀ δ (2B)` with `B = (1 + X)⁻¹ (1 + k₀ · cayley X)⁻¹`. -/
theorem hasFDerivAt_cayleyLeftMap (k₀ : K n) {X : Sk n} (hX : X ∈ cayleyLeftDom k₀) :
    HasFDerivAt (cayleyLeftMap k₀)
      (sandwichOnSkCLM ((2 : ℝ) • cayleyLeftSandwich k₀ X)) X := by
  have h := (skProj (n := n)).hasFDerivAt.comp X (hasFDerivAt_cayleyLeftTrans k₀ hX)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro δ
  have harg : cayleyFDerivCLM (k₀.1 * cayley X.1) (k₀.1 * cayleyFDerivCLM X.1 δ.1)
      = (sandwichOnSkCLM ((2 : ℝ) • cayleyLeftSandwich k₀ X) δ).1 := by
    rw [cayleyFDerivCLM_apply, cayleyFDerivCLM_apply, sandwichOnSkCLM_apply_val,
      Matrix.transpose_smul, transpose_cayleyLeftSandwich k₀ hX, cayleyLeftSandwich]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    norm_num
  show skProj (cayleyFDerivCLM (k₀.1 * cayley X.1) (k₀.1 * cayleyFDerivCLM X.1 δ.1)) = _
  rw [harg, skProj_subtype_val]

/-! ## Step 4: the density transformation -/

/-- `(1 + cayley Y) (1 + Y) = 2`, in determinant form. -/
lemma det_one_add_cayley_mul_det_one_add (Y : Sk n) :
    (1 + cayley Y.1).det * (1 + Y.1).det = 2 ^ n := by
  have h : (1 + cayley Y.1) * (1 + Y.1) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hc : cayley Y.1 * (1 + Y.1) = 1 - Y.1 := by
      unfold cayley
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (one_add_skew_isUnit Y), Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.one_mul, hc, two_smul]
    abel
  rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- **Step 4.** The absolute Jacobian of the Möbius translation times the density at the image
point is the density at the point. -/
theorem abs_det_mul_rhoK_cayleyLeftMap (k₀ : K n) {X : Sk n} (hX : X ∈ cayleyLeftDom k₀) :
    ENNReal.ofReal |(sandwichOnSkCLM ((2 : ℝ) • cayleyLeftSandwich k₀ X)).det|
      * rhoK (cayleyLeftMap k₀ X) = rhoK X := by
  set Y := cayleyLeftMap k₀ X with hY
  have hcY : cayley Y.1 = k₀.1 * cayley X.1 :=
    congrArg Subtype.val (cayleyToK_cayleyLeftMap k₀ hX)
  have hmul : (1 + k₀.1 * cayley X.1).det * (1 + Y.1).det = 2 ^ n := by
    rw [← hcY]
    exact det_one_add_cayley_mul_det_one_add Y
  have hdet : (sandwichOnSkCLM ((2 : ℝ) • cayleyLeftSandwich k₀ X)).det
      = (2 ^ n * ((1 + X.1).det)⁻¹ * ((1 + k₀.1 * cayley X.1).det)⁻¹) ^ (n - 1) := by
    show LinearMap.det (sandwichOnSkCLM ((2 : ℝ) • cayleyLeftSandwich k₀ X)).toLinearMap = _
    rw [det_sandwichOnSkCLM, Matrix.det_smul, Fintype.card_fin, cayleyLeftSandwich,
      Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      mul_assoc]
  have hq : |(1 + k₀.1 * cayley X.1).det| ≠ 0 := abs_ne_zero.mpr (IsUnit.ne_zero hX)
  have hy : |(1 + Y.1).det| ≠ 0 := abs_ne_zero.mpr (one_add_skew_isUnit Y).ne_zero
  rw [rhoK, rhoK, ← ENNReal.ofReal_mul (abs_nonneg _), hdet]
  congr 1
  rw [abs_pow, ← mul_pow]
  congr 1
  rw [← hmul, abs_mul, abs_mul, abs_mul, abs_inv, abs_inv]
  field_simp

/-! ## Step 5: left invariance under `SO(n)` -/

lemma measurableSet_cayleyLeftDom (k₀ : K n) : MeasurableSet (cayleyLeftDom k₀) :=
  (isOpen_cayleyLeftDom k₀).measurableSet

/-- Intersecting with the co-null chart domain does not change an integral over `Sk n`. -/
lemma setLIntegral_cayleyLeftDom_inter (k₀ : K n) (h : k₀.1.det = 1) (A : Set (Sk n)) :
    ∫⁻ X in cayleyLeftDom k₀ ∩ A, rhoK X ∂volSk = ∫⁻ X in A, rhoK X ∂volSk := by
  have hD : (cayleyLeftDom k₀ : Set (Sk n)) =ᵐ[volSk] (Set.univ : Set (Sk n)) :=
    ae_eq_univ.mpr (cayleyLeftDom_compl_null_of_det_eq_one k₀ h)
  have h0 : (cayleyLeftDom k₀ ∩ A : Set (Sk n)) =ᵐ[volSk] (Set.univ ∩ A : Set (Sk n)) :=
    ae_eq_set_inter hD Filter.EventuallyEq.rfl
  rw [Set.univ_inter] at h0
  exact setLIntegral_congr h0

/-- **Step 5: `nuK` is left invariant under `SO(n)`.** -/
theorem map_mul_left_nuK (k₀ : K n) (h : k₀.1.det = 1) :
    Measure.map (fun k => k₀ * k) (nuK (n := n)) = nuK := by
  have h' : (k₀⁻¹).1.det = 1 := by rw [K_coe_inv, Matrix.det_transpose, h]
  ext s hs
  have hpre : MeasurableSet ((fun k => k₀ * k) ⁻¹' s) := (measurable_const_mul k₀) hs
  have hAm : MeasurableSet (cayleyToK ⁻¹' ((fun k => k₀ * k) ⁻¹' s) : Set (Sk n)) :=
    measurable_cayleyToK hpre
  have hCm : MeasurableSet (cayleyToK ⁻¹' s : Set (Sk n)) := measurable_cayleyToK hs
  have hDm : MeasurableSet (cayleyLeftDom k₀) := measurableSet_cayleyLeftDom k₀
  rw [Measure.map_apply (measurable_const_mul k₀) hs, nuK_apply hpre, nuK_apply hs,
    withDensity_apply _ hAm, withDensity_apply _ hCm,
    ← setLIntegral_cayleyLeftDom_inter k₀ h (cayleyToK ⁻¹' ((fun k => k₀ * k) ⁻¹' s)),
    ← setLIntegral_cayleyLeftDom_inter k₀⁻¹ h' (cayleyToK ⁻¹' s),
    ← image_cayleyLeftMap k₀ s,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volSk (hDm.inter hAm)
      (fun X hX => (hasFDerivAt_cayleyLeftMap k₀ hX.1).hasFDerivWithinAt)
      ((injOn_cayleyLeftMap k₀).mono Set.inter_subset_left) rhoK]
  exact setLIntegral_congr_fun (hDm.inter hAm) fun X hX =>
    (abs_det_mul_rhoK_cayleyLeftMap k₀ hX.1).symm

/-! ## `nuK` lives on `SO(n)` and is finite -/

/-- The set `SO(n)` inside `K n = O(n)`. -/
def detOne (n : ℕ) : Set (K n) := {k : K n | k.1.det = 1}

lemma continuous_det_K : Continuous fun k : K n => k.1.det :=
  continuous_subtype_val.matrix_det

lemma isClosed_detOne : IsClosed (detOne n) := isClosed_eq continuous_det_K continuous_const

lemma measurableSet_detOne : MeasurableSet (detOne n) := isClosed_detOne.measurableSet

/-- The determinant of an orthogonal matrix is `1` or `-1`. -/
lemma det_K_eq_one_or (k : K n) : k.1.det = 1 ∨ k.1.det = -1 := by
  have h : k.1.det ^ 2 = 1 := k.2.det_sq
  rw [sq] at h
  exact mul_self_eq_one_iff.mp h

/-- `SO(n)` is open in `O(n)`. -/
lemma isOpen_detOne : IsOpen (detOne n) := by
  have hset : detOne n = (fun k : K n => k.1.det) ⁻¹' Set.Ioi 0 := by
    ext k
    show k.1.det = 1 ↔ 0 < k.1.det
    rcases det_K_eq_one_or k with h | h <;> rw [h] <;> norm_num
  rw [hset]
  exact isOpen_Ioi.preimage continuous_det_K

lemma one_mem_detOne : (1 : K n) ∈ detOne n := by
  show ((1 : K n) : Matrix (Fin n) (Fin n) ℝ).det = 1
  rw [K_coe_one, Matrix.det_one]

/-- For `y ∈ SO(n)`, `x * y ∈ SO(n)` if and only if `x ∈ SO(n)`. -/
lemma mul_mem_detOne_iff {y : K n} (hy : y ∈ detOne n) (x : K n) :
    x * y ∈ detOne n ↔ x ∈ detOne n := by
  have hy' : y.1.det = 1 := hy
  show (x * y).1.det = 1 ↔ x.1.det = 1
  rw [K_coe_mul, Matrix.det_mul, hy', mul_one]

lemma inv_mem_detOne {k : K n} (hk : k ∈ detOne n) : k⁻¹ ∈ detOne n := by
  have hk' : k.1.det = 1 := hk
  show (k⁻¹).1.det = 1
  rw [K_coe_inv, Matrix.det_transpose, hk']

/-- `nuK` gives no mass to the complement of `SO(n)`. -/
lemma nuK_compl_detOne : nuK (detOne n)ᶜ = 0 := by
  rw [nuK_apply measurableSet_detOne.compl]
  have hempty : (cayleyToK ⁻¹' (detOne n)ᶜ : Set (Sk n)) = ∅ := by
    ext X
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact det_cayleyToK X
  rw [hempty, measure_empty]

/-- The measure `ρK · volSk` on `Sk n` is locally finite: the density is continuous. -/
instance instIsLocallyFiniteMeasure_withDensity_rhoK :
    IsLocallyFiniteMeasure ((volSk (n := n)).withDensity rhoK) := by
  have hcont : Continuous fun X : Sk n => (|(1 + X.1).det|⁻¹) ^ (n - 1) := by
    refine Continuous.pow ?_ (n - 1)
    refine Continuous.inv₀ ?_ (fun X => abs_ne_zero.mpr (one_add_skew_isUnit X).ne_zero)
    exact ((continuous_const.add continuous_subtype_val).matrix_det).abs
  exact IsLocallyFiniteMeasure.withDensity_ofReal hcont

/-- A neighbourhood of `1` in `O(n)` whose Cayley coordinates stay in the unit ball. -/
lemma preimage_closedBall_mem_nhds_one :
    {k : K n | cayley k.1 ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) 1} ∈ 𝓝 (1 : K n) := by
  have hunit : IsUnit (1 + (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
    have h := det_one_add_cayley_mul_det_one_add (0 : Sk n)
    have h0 : cayley ((0 : Sk n) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      congrArg Subtype.val (cayleyToK_zero (n := n))
    rw [h0] at h
    refine isUnit_iff_ne_zero.mpr fun hz => ?_
    rw [hz, zero_mul] at h
    exact (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)) h.symm
  have h1 : ContinuousAt cayley (1 : Matrix (Fin n) (Fin n) ℝ) :=
    (hasFDerivAt_cayley_matrix 1 hunit).continuousAt
  have h2 : ContinuousAt (fun k : K n => cayley k.1) (1 : K n) :=
    ContinuousAt.comp (g := cayley) (f := fun k : K n => k.1) h1
      continuous_subtype_val.continuousAt
  have hval : cayley ((1 : K n) : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    rw [K_coe_one]
    simp [cayley]
  have h3 : Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) 1
      ∈ 𝓝 (cayley ((1 : K n) : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [hval]
    exact Metric.closedBall_mem_nhds _ one_pos
  exact h2.preimage_mem_nhds h3

/-- **`nuK` is finite.** `SO(n)` is compact and is covered by finitely many left translates of a
neighbourhood of `1` of finite measure. -/
instance instIsFiniteMeasure_nuK : IsFiniteMeasure (nuK (n := n)) := by
  set V : Set (K n) :=
    {k : K n | cayley k.1 ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) 1} with hV
  set W : Set (K n) := interior V with hW
  have hWnhds : W ∈ 𝓝 (1 : K n) := interior_mem_nhds.mpr preimage_closedBall_mem_nhds_one
  have hWm : MeasurableSet W := isOpen_interior.measurableSet
  have hWfin : nuK W < ⊤ := by
    rw [nuK_apply hWm]
    have hsub : (cayleyToK ⁻¹' W : Set (Sk n)) ⊆ Metric.closedBall (0 : Sk n) 1 := by
      intro X hX
      have hXW : cayleyToK X ∈ W := hX
      have hXV : cayleyToK X ∈ V := interior_subset hXW
      have hX' : cayley (cayley X.1) ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) 1 := hXV
      rw [cayley_self_inverse X.1 (one_add_skew_isUnit X), mem_closedBall_zero_iff] at hX'
      rw [mem_closedBall_zero_iff]
      exact hX'
    exact lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top
  have hU : ∀ k ∈ detOne n, (fun x : K n => k⁻¹ * x) ⁻¹' W ∈ 𝓝 k := by
    intro k _
    have hc : ContinuousAt (fun x : K n => k⁻¹ * x) k :=
      (continuous_const.mul continuous_id).continuousAt
    refine hc.preimage_mem_nhds ?_
    show W ∈ 𝓝 (k⁻¹ * k)
    rw [inv_mul_cancel]
    exact hWnhds
  obtain ⟨t, ht, hcover⟩ := isClosed_detOne.isCompact.elim_nhds_subcover
    (fun k : K n => (fun x : K n => k⁻¹ * x) ⁻¹' W) hU
  have hS : nuK (detOne n) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hcover) ?_
    refine lt_of_le_of_lt (measure_biUnion_finset_le t _) ?_
    refine ENNReal.sum_lt_top.mpr fun k hk => ?_
    show nuK ((fun x : K n => k⁻¹ * x) ⁻¹' W) < ⊤
    have hinv : nuK ((fun x : K n => k⁻¹ * x) ⁻¹' W) = nuK W := by
      rw [← Measure.map_apply (measurable_const_mul k⁻¹) hWm,
        map_mul_left_nuK k⁻¹ (inv_mem_detOne (ht k hk))]
    rw [hinv]
    exact hWfin
  refine ⟨?_⟩
  calc nuK (Set.univ : Set (K n)) ≤ nuK (detOne n) + nuK (detOne n)ᶜ := by
        rw [← Set.union_compl_self (detOne n)]
        exact measure_union_le _ _
    _ < ⊤ := by
        rw [nuK_compl_detOne, add_zero]
        exact hS

/-- `nuK` is not the zero measure. -/
lemma nuK_univ_ne_zero : nuK (Set.univ : Set (K n)) ≠ 0 := by
  rw [nuK_apply MeasurableSet.univ, Set.preimage_univ, Ne,
    withDensity_apply_eq_zero' measurable_rhoK.aemeasurable]
  have hset : {X : Sk n | rhoK X ≠ 0} ∩ Set.univ = Set.univ := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ, and_true, iff_true]
    rw [rhoK, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (inv_pos.mpr (abs_pos.mpr (one_add_skew_isUnit X).ne_zero)) _
  rw [hset]
  exact IsOpen.measure_ne_zero volSk isOpen_univ Set.univ_nonempty

/-! ## Comparison with Haar measure on `O(n)` -/

/-- The Fubini computation behind uniqueness: both sides are the mass of
`{(x, y) | x * y ∈ A}` for the product of `haarK` restricted to `SO(n)` and `nuK`. -/
lemma nuK_mul_haarK_detOne {A : Set (K n)} (hA : MeasurableSet A) :
    nuK A * haarK (detOne n) = haarK (A ∩ detOne n) * nuK (Set.univ : Set (K n)) := by
  set E : Set (K n × K n) := {p | p.1 * p.2 ∈ A} with hE
  have hEm : MeasurableSet E := (measurable_fst.mul measurable_snd) hA
  set ν : Measure (K n) := (haarK (n := n)).restrict (detOne n) with hν
  have hI1 : (ν.prod nuK) E = nuK A * haarK (detOne n) := by
    rw [Measure.prod_apply hEm, hν]
    have hcongr : Set.EqOn (fun x => nuK (Prod.mk x ⁻¹' E)) (fun _ => nuK A) (detOne n) := by
      intro x hx
      show nuK ((fun y => x * y) ⁻¹' A) = nuK A
      rw [← Measure.map_apply (measurable_const_mul x) hA, map_mul_left_nuK x hx]
    rw [setLIntegral_congr_fun measurableSet_detOne hcongr, setLIntegral_const]
  have hI2 : (ν.prod nuK) E = haarK (A ∩ detOne n) * nuK (Set.univ : Set (K n)) := by
    rw [Measure.prod_apply_symm hEm]
    have hcongr : ∀ᵐ y ∂(nuK (n := n)),
        ν ((fun x => (x, y)) ⁻¹' E) = haarK (A ∩ detOne n) := by
      have hae : ∀ᵐ y ∂(nuK (n := n)), y ∈ detOne n := nuK_compl_detOne
      filter_upwards [hae] with y hy
      show ν ((fun x => x * y) ⁻¹' A) = haarK (A ∩ detOne n)
      rw [hν, Measure.restrict_apply ((measurable_mul_const y) hA)]
      have hset : (fun x => x * y) ⁻¹' A ∩ detOne n
          = (fun x => x * y) ⁻¹' (A ∩ detOne n) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, mul_mem_detOne_iff hy x]
      rw [hset, measure_preimage_mul_right]
    rw [lintegral_congr_ae hcongr, lintegral_const]
  rw [← hI1, hI2]

/-- **Haar measure on `SO(n)` in Cayley coordinates.** The measure `nuK`, with density
`|det (1 + X)|^{-(n-1)}` in the Cayley chart, is a positive multiple of Haar measure on `O(n)`
restricted to `SO(n)`. -/
theorem nuK_eq_smul_restrict_haarK :
    ∃ c : ℝ≥0, 0 < c ∧ nuK (n := n) = c • (haarK (n := n)).restrict (detOne n) := by
  have hH0 : haarK (detOne n) ≠ 0 := IsOpen.measure_ne_zero _ isOpen_detOne ⟨1, one_mem_detOne⟩
  have hHtop : haarK (detOne n) ≠ ⊤ := isClosed_detOne.isCompact.measure_lt_top.ne
  have hN0 : nuK (Set.univ : Set (K n)) ≠ 0 := nuK_univ_ne_zero
  have hNtop : nuK (Set.univ : Set (K n)) ≠ ⊤ := measure_ne_top _ _
  have hctop : nuK (Set.univ : Set (K n)) / haarK (detOne n) ≠ ⊤ := ENNReal.div_ne_top hNtop hH0
  refine ⟨(nuK (Set.univ : Set (K n)) / haarK (detOne n)).toNNReal,
    ENNReal.toNNReal_pos (ENNReal.div_ne_zero.mpr ⟨hN0, hHtop⟩) hctop, ?_⟩
  ext A hA
  rw [Measure.smul_apply, Measure.restrict_apply hA, Measure.nnreal_smul_coe_apply,
    ENNReal.coe_toNNReal hctop]
  have h := nuK_mul_haarK_detOne hA
  calc nuK A = nuK A * haarK (detOne n) / haarK (detOne n) :=
        (ENNReal.mul_div_cancel_right hH0 hHtop).symm
    _ = haarK (A ∩ detOne n) * nuK (Set.univ : Set (K n)) / haarK (detOne n) := by rw [h]
    _ = nuK (Set.univ : Set (K n)) / haarK (detOne n) * haarK (A ∩ detOne n) := by
        rw [mul_comm, ENNReal.mul_div_right_comm]

/-- **The matrices of `SO(n)` with eigenvalue `-1` form a Haar null set**, so almost every element
of `SO(n)` is the Cayley transform of a skew-symmetric matrix (`range_cayleyToK`). -/
theorem haarK_detOne_inter_eq_zero :
    haarK (detOne n ∩ {k : K n | (1 + k.1).det = 0}) = 0 := by
  obtain ⟨c, hc, h⟩ := nuK_eq_smul_restrict_haarK (n := n)
  have hclosed : IsClosed {k : K n | (1 + k.1).det = 0} :=
    isClosed_eq (continuous_const.add continuous_subtype_val).matrix_det continuous_const
  have h0 : nuK {k : K n | (1 + k.1).det = 0} = 0 := by
    rw [nuK_apply hclosed.measurableSet]
    have hempty : (cayleyToK ⁻¹' {k : K n | (1 + k.1).det = 0} : Set (Sk n)) = ∅ := by
      ext X
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact (cayleyEquiv X).2.2.ne_zero
    rw [hempty, measure_empty]
  rw [h, Measure.smul_apply, Measure.restrict_apply hclosed.measurableSet,
    Measure.nnreal_smul_coe_apply, mul_eq_zero] at h0
  rcases h0 with hc0 | h1
  · exact absurd (ENNReal.coe_eq_zero.mp hc0) hc.ne'
  · rwa [Set.inter_comm]

/-- **Integral form.** For every measurable `f : O(n) → [0, ∞]`,
`c · ∫_{SO(n)} f(k) dk = ∫ |det (1 + X)|^{-(n-1)} f(cayley X) dX`. -/
theorem lintegral_restrict_haarK :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : K n → ℝ≥0∞, Measurable f →
      (c : ℝ≥0∞) * ∫⁻ k in detOne n, f k ∂haarK
        = ∫⁻ X, rhoK X * f (cayleyToK X) ∂volSk := by
  obtain ⟨c, hc, h⟩ := nuK_eq_smul_restrict_haarK (n := n)
  refine ⟨c, hc, fun f hf => ?_⟩
  have hL : (c : ℝ≥0∞) * ∫⁻ k in detOne n, f k ∂haarK = ∫⁻ k, f k ∂(nuK (n := n)) := by
    rw [h, lintegral_smul_measure]
    rfl
  have hF : Measurable fun X : Sk n => f (cayleyToK X) := hf.comp measurable_cayleyToK
  rw [hL, nuK, lintegral_map hf measurable_cayleyToK,
    lintegral_withDensity_eq_lintegral_mul _ measurable_rhoK hF]
  rfl

/-- **Haar measure on all of `O(n)`.** With the same constant for every `r ∈ O(n)` of determinant
`-1`, Haar measure on `O(n)` is a multiple of `nuK` plus the image of `nuK` under `k ↦ r * k`. -/
theorem smul_haarK_eq_nuK_add_map :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ r : K n, r.1.det = -1 →
      c • haarK (n := n) = nuK + Measure.map (fun k => r * k) nuK := by
  obtain ⟨c, hc, h⟩ := nuK_eq_smul_restrict_haarK (n := n)
  refine ⟨c, hc, fun r hr => ?_⟩
  have hmap : Measure.map (fun k => r * k) ((haarK (n := n)).restrict (detOne n))
      = (haarK (n := n)).restrict (detOne n)ᶜ := by
    ext A hA
    rw [Measure.map_apply (measurable_const_mul r) hA,
      Measure.restrict_apply ((measurable_const_mul r) hA), Measure.restrict_apply hA]
    have hset : (fun k => r * k) ⁻¹' A ∩ detOne n
        = (fun k => r * k) ⁻¹' (A ∩ (detOne n)ᶜ) := by
      ext k
      have hk : k ∈ detOne n ↔ r * k ∉ detOne n := by
        show k.1.det = 1 ↔ ¬ (r * k).1.det = 1
        rw [K_coe_mul, Matrix.det_mul, hr]
        rcases det_K_eq_one_or k with hk | hk <;> rw [hk] <;> norm_num
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, hk]
    rw [hset, measure_preimage_mul]
  rw [h, Measure.map_smul, hmap, ← smul_add,
    Measure.restrict_add_restrict_compl measurableSet_detOne]

/-! ## Why the whole of `O(n)` is the wrong invariance group for `nuK` -/

/-- For `n ≥ 1` there is an orthogonal matrix of determinant `-1`. -/
lemma exists_det_eq_neg_one (hn : 0 < n) : ∃ r : K n, r.1.det = -1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let s : Fin n → Bool := fun i => decide (i ≠ i₀)
  refine ⟨⟨Matrix.cayleySignMatrix s, Matrix.cayleySignMatrix_mul_transpose s⟩, ?_⟩
  show (Matrix.cayleySignMatrix s).det = -1
  have hcard : Fintype.card {i // ¬ s i = true} = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨i₀, by simp [s]⟩, fun y => Subtype.ext ?_⟩
    have hy := y.2
    simpa [s] using hy
  rw [Matrix.det_cayleySignMatrix, hcard, pow_one]

/-- For `n ≥ 1`, `nuK` is not left invariant under all of `O(n)`: it is concentrated on `SO(n)`.
So the hypotheses of `nuK_eq_smul_haarK_of_invariant` can be met only for `n = 0`; the statement
for all `n` is `nuK_eq_smul_restrict_haarK`. -/
theorem not_isMulLeftInvariant_nuK (hn : 0 < n) : ¬ (nuK (n := n)).IsMulLeftInvariant := by
  intro hinv
  obtain ⟨r, hr⟩ := exists_det_eq_neg_one hn
  have hset : (fun k => r * k) ⁻¹' detOne n ⊆ (detOne n)ᶜ := by
    intro k hk hk'
    have h1 : (r * k).1.det = 1 := hk
    have h2 : k.1.det = 1 := hk'
    rw [K_coe_mul, Matrix.det_mul, hr, h2] at h1
    norm_num at h1
  have h0 : nuK (detOne n) = 0 := by
    rw [← measure_preimage_mul (nuK (n := n)) r (detOne n)]
    exact measure_mono_null hset nuK_compl_detOne
  refine nuK_univ_ne_zero (n := n) ?_
  rw [← Set.union_compl_self (detOne n)]
  exact measure_union_null h0 nuK_compl_detOne

/-! ## Axiom check

Each `#print axioms` below is wrapped in `#guard_msgs`, so `lake build` fails if one of
these results ever depends on `sorryAx` or on an axiom beyond the standard three. -/

/-- info: 'IwasawaCoC.Complete.hasFDerivAt_cayleyLeftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasFDerivAt_cayleyLeftMap

/-- info: 'IwasawaCoC.Complete.abs_det_mul_rhoK_cayleyLeftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_det_mul_rhoK_cayleyLeftMap

/-- info: 'IwasawaCoC.Complete.map_mul_left_nuK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_mul_left_nuK

/-- info: 'IwasawaCoC.Complete.instIsFiniteMeasure_nuK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms instIsFiniteMeasure_nuK

/-- info: 'IwasawaCoC.Complete.nuK_eq_smul_restrict_haarK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nuK_eq_smul_restrict_haarK

/-- info: 'IwasawaCoC.Complete.haarK_detOne_inter_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms haarK_detOne_inter_eq_zero

/-- info: 'IwasawaCoC.Complete.lintegral_restrict_haarK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lintegral_restrict_haarK

/-- info: 'IwasawaCoC.Complete.smul_haarK_eq_nuK_add_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smul_haarK_eq_nuK_add_map

/-- info: 'IwasawaCoC.Complete.not_isMulLeftInvariant_nuK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_isMulLeftInvariant_nuK

end Complete

end IwasawaCoC

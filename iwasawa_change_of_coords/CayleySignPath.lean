import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

namespace IwasawaSignPath

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A rational rotation curve from minus the identity to the Cayley chart. -/
noncomputable def rotation (t : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  ((t^2 - 1) / (1 + t^2)) • 1 - ((2*t) / (1 + t^2)) • Matrix.J ι ℝ

lemma rotation_zero : rotation (ι := ι) 0 = -1 := by
  simp [rotation]

lemma rotation_continuous : Continuous (rotation (ι := ι)) := by
  unfold rotation
  have h : ∀ t : ℝ, 1 + t^2 ≠ 0 := fun t => by positivity
  exact ((continuous_id.pow 2 |>.sub continuous_const).div
    (continuous_const.add (continuous_id.pow 2)) h).smul continuous_const |>.sub
    (((continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) h).smul continuous_const)

lemma rotation_orthogonal (t : ℝ) :
    rotation (ι := ι) t * (rotation (ι := ι) t)ᵀ = 1 := by
  have h : 1 + t^2 ≠ 0 := by positivity
  simp only [rotation, transpose_sub, transpose_smul, transpose_one, J_transpose,
    smul_neg, sub_neg_eq_add]
  simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, Matrix.mul_one, J_squared, smul_neg]
  match_scalars <;> field_simp [h] <;> ring

/-- The sum with identity has an explicit inverse away from parameter zero. -/
lemma rotation_one_add_right_inverse (t : ℝ) (ht : t ≠ 0) :
    (1 + rotation (ι := ι) t) *
      ((1/2 : ℝ) • 1 + (1/(2*t)) • Matrix.J ι ℝ) = 1 := by
  have h : 1 + t^2 ≠ 0 := by positivity
  simp only [rotation, add_mul, sub_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, J_squared, smul_neg]
  match_scalars <;> field_simp [h, ht] <;> ring

lemma rotation_one_add_det_ne_zero (t : ℝ) (ht : t ≠ 0) :
    (1 + rotation (ι := ι) t).det ≠ 0 := by
  have h := congrArg Matrix.det (rotation_one_add_right_inverse (ι := ι) t ht)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-- Add an identity block for the positive signs. -/
noncomputable def curve (t : ℝ) : Matrix (κ ⊕ (ι ⊕ ι)) (κ ⊕ (ι ⊕ ι)) ℝ :=
  Matrix.fromBlocks 1 0 0 (rotation t)

lemma curve_zero : curve (ι := ι) (κ := κ) 0 = Matrix.fromBlocks 1 0 0 (-1) := by
  simp [curve, rotation_zero]

lemma curve_continuous : Continuous (curve (ι := ι) (κ := κ)) := by
  exact continuous_const.matrix_fromBlocks continuous_const continuous_const rotation_continuous

lemma curve_orthogonal (t : ℝ) :
    curve (ι := ι) (κ := κ) t * (curve (ι := ι) (κ := κ) t)ᵀ = 1 := by
  simp [curve, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    rotation_orthogonal, Matrix.fromBlocks_one]

lemma curve_one_add_det_ne_zero (t : ℝ) (ht : t ≠ 0) :
    (1 + curve (ι := ι) (κ := κ) t).det ≠ 0 := by
  rw [← Matrix.fromBlocks_one, curve, Matrix.fromBlocks_add]
  simp only [zero_add, Matrix.det_fromBlocks_zero₂₁]
  apply mul_ne_zero
  · rw [← two_smul ℝ (1 : Matrix κ κ ℝ), Matrix.det_smul, Matrix.det_one, mul_one]
    positivity
  · exact rotation_one_add_det_ne_zero t ht

end IwasawaSignPath

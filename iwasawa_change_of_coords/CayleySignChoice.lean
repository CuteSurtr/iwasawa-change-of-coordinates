import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Diagonal sign choices for Cayley charts

The determinant is multilinear in its rows. Summing over independent choices
of signs therefore produces a nonzero sum, so one choice avoids the singular
set. For a special orthogonal matrix, that sign choice has determinant one.
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A diagonal matrix with independently chosen signs. -/
def cayleySignMatrix (s : ι → Bool) : Matrix ι ι ℝ :=
  diagonal fun i => if s i then 1 else -1

theorem sum_det_one_add_cayleySignMatrix_mul (Q : Matrix ι ι ℝ) :
    (∑ s : ι → Bool, (1 + cayleySignMatrix s * Q).det) =
      (2 : ℝ) ^ Fintype.card ι := by
  let g (i : ι) (b : Bool) : ι → ℝ :=
    (1 : Matrix ι ι ℝ) i + if b then Q i else -Q i
  have h := (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap.map_sum g
  have hsum : (fun i => ∑ b : Bool, g i b) = (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
    ext i j
    simp [g]
    ring
  have hrow (s : ι → Bool) : (fun i => g i (s i)) =
      (1 : Matrix ι ι ℝ) + cayleySignMatrix s * Q := by
    ext i j
    simp only [g, cayleySignMatrix, diagonal_mul, Matrix.add_apply]
    cases hs : s i <;> simp [hs]
  change Matrix.det (fun i => ∑ b : Bool, g i b) =
    ∑ s : ι → Bool, Matrix.det (fun i => g i (s i)) at h
  simp_rw [hrow] at h
  rw [hsum, det_smul, det_one, mul_one] at h
  exact h.symm

theorem exists_cayleySignMatrix_det_one_add_mul_ne_zero (Q : Matrix ι ι ℝ) :
    ∃ s : ι → Bool, (1 + Q * cayleySignMatrix s).det ≠ 0 := by
  by_contra! h
  have hz : (∑ s : ι → Bool, (1 + cayleySignMatrix s * Q).det) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    rw [det_one_add_mul_comm]
    exact h s
  rw [sum_det_one_add_cayleySignMatrix_mul] at hz
  exact (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) hz

/-- An orthogonal matrix in the Cayley chart has determinant one. -/
theorem det_eq_one_of_mul_transpose_eq_one_of_det_one_add_ne_zero
    (Q : Matrix ι ι ℝ) (hQ : Q * Q.transpose = 1)
    (hchart : (1 + Q).det ≠ 0) : Q.det = 1 := by
  have hmul : Q * (1 + Q.transpose) = 1 + Q := by
    rw [mul_add, mul_one, hQ, add_comm]
  have heq := congrArg Matrix.det hmul
  rw [det_mul] at heq
  have ht : (1 + Q.transpose).det = (1 + Q).det := by
    rw [← det_transpose, transpose_add, transpose_one, transpose_transpose]
  rw [ht] at heq
  exact (mul_right_cancel₀ hchart (heq.trans (one_mul _).symm))

end Matrix

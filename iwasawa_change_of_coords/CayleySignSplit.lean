import iwasawa_change_of_coords.CayleySignChoice
import iwasawa_change_of_coords.CayleySignPath

/-! # From a sign choice to an orthogonal factor in the Cayley chart

`CayleySignChoice` gives, for every real square matrix `Q`, a diagonal sign matrix `D` with
`1 + Q * D` invertible. If `Q` is special orthogonal then `D` has determinant one, so it has an
even number of entries `-1`. Splitting the index type into the positive indices and two halves
of the negative ones identifies `D` with the end point `t = 0` of the rotation curve of
`CayleySignPath`. For small `t ≠ 0` the point `R` of that curve is orthogonal, `1 + R` is
invertible and, by continuity, `1 + Q * R` is still invertible.
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sign matrix is orthogonal. -/
theorem cayleySignMatrix_mul_transpose (s : ι → Bool) :
    cayleySignMatrix s * (cayleySignMatrix s)ᵀ = 1 := by
  rw [cayleySignMatrix, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  cases s i <;> simp

/-- The determinant of a sign matrix is `-1` to the number of its negative signs. -/
theorem det_cayleySignMatrix (s : ι → Bool) :
    (cayleySignMatrix s).det = (-1) ^ Fintype.card {i // ¬ s i = true} := by
  rw [cayleySignMatrix, det_diagonal, Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const, Fintype.card_subtype]

/-- A sign matrix of determinant one has an even number of negative signs. -/
theorem even_card_neg_of_det_cayleySignMatrix_eq_one (s : ι → Bool)
    (h : (cayleySignMatrix s).det = 1) : Even (Fintype.card {i // ¬ s i = true}) := by
  rw [det_cayleySignMatrix] at h
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h

/-- **Index splitting.** If the number of negative signs is even, the index type is the positive
indices together with two copies of `Fin m`, and in these indices the sign matrix is the block
diagonal matrix with blocks `1` and `-1`. -/
theorem exists_equiv_submatrix_cayleySignMatrix (s : ι → Bool)
    (h : Even (Fintype.card {i // ¬ s i = true})) :
    ∃ (m : ℕ) (e : {i // s i = true} ⊕ (Fin m ⊕ Fin m) ≃ ι),
      (cayleySignMatrix s).submatrix e e = fromBlocks 1 0 0 (-1) := by
  obtain ⟨m, hm⟩ := h
  have hcard : Fintype.card {i // ¬ s i = true} = Fintype.card (Fin m ⊕ Fin m) := by
    rw [hm, Fintype.card_sum, Fintype.card_fin]
  let σ : {i // ¬ s i = true} ≃ Fin m ⊕ Fin m := Fintype.equivOfCardEq hcard
  refine ⟨m, ((Equiv.refl _).sumCongr σ.symm).trans (Equiv.sumCompl fun i => s i = true), ?_⟩
  have h1 : (1 : Matrix {i // s i = true} {i // s i = true} ℝ) = diagonal fun _ => 1 :=
    diagonal_one.symm
  have h2 : (-1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) = diagonal fun _ => -1 := by
    rw [← diagonal_one, diagonal_neg]
  rw [cayleySignMatrix, submatrix_diagonal_equiv, h1, h2, fromBlocks_diagonal]
  congr 1
  funext i
  rcases i with i | i
  · simp [i.2]
  · have hi : ¬ s (σ.symm i).1 = true := (σ.symm i).2
    simp [hi]

/-- **The orthogonal factor.** For every special orthogonal `Q` there is an orthogonal `R` such
that neither `R` nor `Q * R` has the eigenvalue `-1`. -/
theorem exists_orthogonal_det_one_add_ne_zero_and_mul (Q : Matrix ι ι ℝ)
    (hQ : Q * Qᵀ = 1) (hdet : Q.det = 1) :
    ∃ R : Matrix ι ι ℝ, R * Rᵀ = 1 ∧ (1 + R).det ≠ 0 ∧ (1 + Q * R).det ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_cayleySignMatrix_det_one_add_mul_ne_zero Q
  have hDD : cayleySignMatrix s * (cayleySignMatrix s)ᵀ = 1 := cayleySignMatrix_mul_transpose s
  have hQD : (Q * cayleySignMatrix s) * (Q * cayleySignMatrix s)ᵀ = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cayleySignMatrix s), hDD,
      Matrix.one_mul, hQ]
  have hdetQD : (Q * cayleySignMatrix s).det = 1 :=
    det_eq_one_of_mul_transpose_eq_one_of_det_one_add_ne_zero _ hQD hs
  have hdetD : (cayleySignMatrix s).det = 1 := by
    rwa [det_mul, hdet, one_mul] at hdetQD
  obtain ⟨m, e, he⟩ := exists_equiv_submatrix_cayleySignMatrix s
    (even_card_neg_of_det_cayleySignMatrix_eq_one s hdetD)
  -- the curve of `CayleySignPath`, moved back to the index type `ι`
  let c : ℝ → Matrix ({i // s i = true} ⊕ (Fin m ⊕ Fin m))
      ({i // s i = true} ⊕ (Fin m ⊕ Fin m)) ℝ := IwasawaSignPath.curve
  let R : ℝ → Matrix ι ι ℝ := fun t => (c t).submatrix e.symm e.symm
  have hR0 : R 0 = cayleySignMatrix s := by
    have h0 : c 0 = (cayleySignMatrix s).submatrix e e := by
      rw [he]
      exact IwasawaSignPath.curve_zero
    show (c 0).submatrix e.symm e.symm = cayleySignMatrix s
    rw [h0, submatrix_submatrix]
    simp
  have hRcont : Continuous R :=
    (IwasawaSignPath.curve_continuous (ι := Fin m) (κ := {i // s i = true})).matrix_submatrix _ _
  have hRorth : ∀ t, R t * (R t)ᵀ = 1 := fun t => by
    show (c t).submatrix e.symm e.symm * ((c t).submatrix e.symm e.symm)ᵀ = 1
    have hc : c t * (c t)ᵀ = 1 := IwasawaSignPath.curve_orthogonal t
    rw [transpose_submatrix, submatrix_mul_equiv, hc, submatrix_one_equiv]
  have hRone : ∀ t, t ≠ 0 → (1 + R t).det ≠ 0 := fun t ht => by
    have hsub : 1 + R t = (1 + c t).submatrix e.symm e.symm := by
      rw [submatrix_add]
      show 1 + R t = (1 : Matrix _ _ ℝ).submatrix e.symm e.symm + (c t).submatrix e.symm e.symm
      rw [submatrix_one_equiv]
    rw [hsub, det_submatrix_equiv_self]
    exact IwasawaSignPath.curve_one_add_det_ne_zero t ht
  have hf : Continuous fun t => (1 + Q * R t).det :=
    (continuous_const.add (continuous_const.matrix_mul hRcont)).matrix_det
  have hf0 : (1 + Q * R 0).det ≠ 0 := by rwa [hR0]
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hf.continuousAt.eventually_ne hf0)
  have hdist : dist (ε / 2) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact ⟨R (ε / 2), hRorth _, hRone _ (half_pos hε).ne', hball hdist⟩

/-! ## Axiom check

Each `#print axioms` below is wrapped in `#guard_msgs`, so `lake build` fails if one of
these results ever depends on `sorryAx` or on an axiom beyond the standard three. -/

/-- info: 'Matrix.exists_equiv_submatrix_cayleySignMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_equiv_submatrix_cayleySignMatrix

/-- info: 'Matrix.exists_orthogonal_det_one_add_ne_zero_and_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_orthogonal_det_one_add_ne_zero_and_mul

end Matrix

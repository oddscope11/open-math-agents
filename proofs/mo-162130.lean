import OMAStatements.S_mo_162130
open Matrix InnerProductGeometry
open scoped MatrixOrder ComplexOrder

namespace P162130

/-- The geometric mean: a positive definite `S` with `S A S = B`. -/
lemma exists_mean {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef ∧ S * A * S = B := by
  set T := CFC.sqrt A with hT
  have hTT : T * T = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hTp : T.PosDef := (hA.isStrictlyPositive.sqrt A).posDef
  have hTu : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hTp.isUnit
  have hTh : Tᴴ = T := hTp.1
  have hC : (T * B * T).PosDef := by
    have := hB.conjTranspose_mul_mul_same (B := T) (mulVec_injective_of_isUnit hTp.isUnit)
    rwa [hTh] at this
  set M := CFC.sqrt (T * B * T) with hM
  have hMM : M * M = T * B * T := CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg
  have hMp : M.PosDef := (hC.isStrictlyPositive.sqrt _).posDef
  have hTi : T⁻¹.PosDef := hTp.inv
  refine ⟨T⁻¹ * M * T⁻¹, ?_, ?_⟩
  · have := hMp.conjTranspose_mul_mul_same (B := T⁻¹) (mulVec_injective_of_isUnit hTi.isUnit)
    rwa [hTi.1] at this
  · have h1 : T⁻¹ * T = 1 := nonsing_inv_mul _ hTu
    have h2 : T * T⁻¹ = 1 := mul_nonsing_inv _ hTu
    calc T⁻¹ * M * T⁻¹ * A * (T⁻¹ * M * T⁻¹)
        = T⁻¹ * M * (T⁻¹ * T) * (T * T⁻¹) * M * T⁻¹ := by rw [← hTT]; noncomm_ring
      _ = T⁻¹ * (M * M) * T⁻¹ := by rw [h1, h2]; noncomm_ring
      _ = (T⁻¹ * T) * B * (T * T⁻¹) := by rw [hMM]; noncomm_ring
      _ = B := by rw [h1, h2]; simp

/-- Diagonalisation of a positive definite matrix by an element of `SO(n)`. -/
lemma exists_diag {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    ∃ O ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
      O * S * Oᵀ = diagonal d := by
  obtain ⟨O, hO, d, hd, hE⟩ : ∃ O ∈ orthogonalGroup (Fin n) ℝ, ∃ d : Fin n → ℝ,
      (∀ i, 0 < d i) ∧ O * S * Oᵀ = diagonal d := by
    let U : Matrix (Fin n) (Fin n) ℝ := (hS.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU : U ∈ unitaryGroup (Fin n) ℝ := hS.1.eigenvectorUnitary.2
    have h1 : star U * U = 1 := (mem_unitaryGroup_iff').1 hU
    have h2 : U * star U = 1 := (mem_unitaryGroup_iff).1 hU
    have hsp : S = U * diagonal hS.1.eigenvalues * star U := by
      have := hS.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    have hst : star U = Uᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    refine ⟨star U, ?_, hS.1.eigenvalues, hS.eigenvalues_pos, ?_⟩
    · exact (mem_unitaryGroup_iff).2 (by rw [star_star]; exact h1)
    · rw [hst, transpose_transpose, ← hst]
      calc star U * S * U = star U * (U * diagonal hS.1.eigenvalues * star U) * U := by rw [← hsp]
        _ = (star U * U) * diagonal hS.1.eigenvalues * (star U * U) := by noncomm_ring
        _ = _ := by rw [h1]; simp
  have hOO : O * Oᵀ = 1 := by
    have := (mem_unitaryGroup_iff).1 hO
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hdet : O.det * O.det = 1 := by
    have := congrArg det hOO
    rwa [det_mul, det_transpose, det_one] at this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨O, ⟨hO, by simp⟩, d, hd, hE⟩
  · let i0 : Fin n := ⟨0, hn⟩
    let e : Fin n → ℝ := Function.update 1 i0 O.det
    have he : ∀ i, e i * e i = 1 := by
      intro i
      by_cases hi : i = i0
      · subst hi; simpa [e] using hdet
      · simp [e, Function.update_of_ne hi]
    have hedet : (diagonal e).det = O.det := by
      rw [det_diagonal]
      simp [e, Finset.prod_update_of_mem]
    have hee : diagonal e * diagonal e = 1 := by
      rw [diagonal_mul_diagonal]; simp [he]
    refine ⟨diagonal e * O, ⟨?_, ?_⟩, d, hd, ?_⟩
    · refine (mem_unitaryGroup_iff).2 ?_
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_mul, diagonal_transpose]
      calc diagonal e * O * (Oᵀ * diagonal e) = diagonal e * (O * Oᵀ) * diagonal e := by noncomm_ring
        _ = 1 := by rw [hOO, mul_one, hee]
    · show (diagonal e * O).det = 1
      rw [det_mul, hedet, hdet]
    · rw [transpose_mul, diagonal_transpose]
      calc diagonal e * O * S * (Oᵀ * diagonal e) = diagonal e * (O * S * Oᵀ) * diagonal e := by noncomm_ring
        _ = diagonal d := by
          rw [hE, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1; ext i
          calc e i * d i * e i = (e i * e i) * d i := by ring
            _ = d i := by rw [he]; ring

lemma inner_comb {n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin n)) (O : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    inner ℝ (∑ k, O i k • a k) (∑ k, O j k • a k) = (O * gram ℝ a * Oᵀ) i j := by
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gram_apply, transpose_apply]
  ring

theorem OMA_main_aux : type_of% @OMA.S_mo_162130.main := by
  intro n a b ha hb
  obtain ⟨S, hS, hSAS⟩ := exists_mean (gram ℝ a) (gram ℝ b)
    (posDef_gram_of_linearIndependent ha) (posDef_gram_of_linearIndependent hb)
  obtain ⟨O, hO, d, hd, hE⟩ := exists_diag S hS
  refine ⟨O, hO, ?_⟩
  have hOO : Oᵀ * O = 1 := by
    have := (mem_unitaryGroup_iff').1 hO.1
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have key : O * gram ℝ b * Oᵀ = diagonal d * (O * gram ℝ a * Oᵀ) * diagonal d := by
    rw [← hE, ← hSAS]
    calc O * (S * gram ℝ a * S) * Oᵀ
        = O * S * 1 * gram ℝ a * 1 * S * Oᵀ := by noncomm_ring
      _ = O * S * (Oᵀ * O) * gram ℝ a * (Oᵀ * O) * S * Oᵀ := by rw [hOO]
      _ = _ := by noncomm_ring
  have hin : ∀ i j, inner ℝ (∑ k, O i k • b k) (∑ k, O j k • b k) =
      d i * d j * inner ℝ (∑ k, O i k • a k) (∑ k, O j k • a k) := by
    intro i j
    rw [inner_comb, inner_comb, key, mul_diagonal, diagonal_mul]
    ring
  have hnorm : ∀ i, ‖∑ k, O i k • b k‖ = d i * ‖∑ k, O i k • a k‖ := by
    intro i
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hd i).le (norm_nonneg _)), mul_pow,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hin]
    ring
  intro i j
  unfold angle
  rw [hin, hnorm, hnorm]
  congr 1
  have hi := (hd i).ne'
  have hj := (hd j).ne'
  rw [show d i * ‖∑ k, O i k • a k‖ * (d j * ‖∑ k, O j k • a k‖) =
    (d i * d j) * (‖∑ k, O i k • a k‖ * ‖∑ k, O j k • a k‖) by ring]
  rw [mul_div_mul_left _ _ (mul_ne_zero hi hj)]

end P162130

theorem OMA.solution : type_of% @OMA.S_mo_162130.main := P162130.OMA_main_aux

import OMAStatements.S_mo_456324

-- Problem: Greedy perimeter packing in a triangle
-- Upstream: formal-conjectures statements/mo-456324.lean:0 (declaration OMA.S_mo_456324.main)
-- Credit: @oddscope11

namespace K456324

open OMA.S_mo_456324

lemma bound (c x y s : ℝ) (hc : c * c = 3) (hs : 0 < s)
    (h0 : s ≤ 0 * x + 1 * y + 1) (h1 : s ≤ -(c/2) * x + -(1/2) * y + 1)
    (h2 : s ≤ c/2 * x + -(1/2) * y + 1) (hd : (1 + s)^2 ≤ (0 - x)^2 + (0 - y)^2) :
    s ≤ 1/3 := by
  have a0 : 0 ≤ 1 + y - s := by linarith
  have a1 : 0 ≤ 1 - c/2*x - y/2 - s := by linarith
  have a2 : 0 ≤ 1 + c/2*x - y/2 - s := by linarith
  have m : 0 ≤ 1 - s := by linarith
  have e01 := mul_nonneg a0 a1
  have e02 := mul_nonneg a0 a2
  have e12 := mul_nonneg a1 a2
  have key : x^2 + y^2 ≤ 4 * (1-s)^2 := by
    have hx : (c*x)^2 = 3 * x^2 := by rw [mul_pow, pow_two c, hc]
    nlinarith
  have h4 : (1+s)^2 ≤ (2*(1-s))^2 := by nlinarith
  have := abs_le_of_sq_le_sq' h4 (by linarith)
  linarith [this.2]

theorem key : ¬ (type_of% @OMA.S_mo_456324.main) := by
  intro H
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * c = 3 := ⟨√3, Real.mul_self_sqrt (by norm_num)⟩
  have hT : triangle ![(0, 2), (-c, -1), (c, -1)] ![(0, 1), (-(c/2), -(1/2)), (c/2, -(1/2))]
      ![1, 1, 1] := by
    intro i
    fin_cases i
    · refine ⟨by simp [dot], by norm_num [dot], ?_⟩
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · norm_num [dot]
      · norm_num [dot]
    · refine ⟨by simp [dot]; nlinarith, by simp [dot]; nlinarith, ?_⟩
      intro j hj
      fin_cases j
      · norm_num [dot]
      · exact absurd rfl hj
      · simp [dot]; nlinarith
    · refine ⟨by simp [dot]; nlinarith, by simp [dot]; nlinarith, ?_⟩
      intro j hj
      fin_cases j
      · norm_num [dot]
      · simp [dot]; nlinarith
      · exact absurd rfl hj
  have hG := H _ _ _ hT 3 ![(0, 0), (0, 4/3), (-(2*c/3), -(2/3))] ![1, 1/3, 1/3] ?_ ?_
    ![(0, 4/5), (-(2*c/5), -(2/5)), (2*c/5, -(2/5))] ![3/5, 3/5, 3/5] ?_
  · simp only [Fin.sum_univ_three] at hG
    simp at hG
    nlinarith [Real.pi_pos]
  · intro i
    refine ⟨by fin_cases i <;> norm_num, ?_, ?_⟩
    · intro j
      fin_cases i <;> fin_cases j <;> simp [dot] <;> nlinarith
    · intro j hj
      fin_cases i <;> fin_cases j <;> simp at hj <;> simp [dsq] <;> nlinarith
  · intro i z s hf
    obtain ⟨hs, hw, hd⟩ := hf
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    fin_cases i
    · change s ≤ 1
      nlinarith
    · change s ≤ 1/3
      exact bound c z.1 z.2 s hc hs h0 h1 h2 (hd 0 (by decide))
    · change s ≤ 1/3
      exact bound c z.1 z.2 s hc hs h0 h1 h2 (hd 0 (by decide))
  · intro i
    refine ⟨by fin_cases i <;> norm_num, ?_, ?_⟩
    · intro j
      fin_cases i <;> fin_cases j <;> simp [dot] <;> nlinarith
    · intro j hj
      fin_cases i <;> fin_cases j <;> simp at hj <;> simp [dsq] <;> nlinarith

end K456324

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := K456324.key

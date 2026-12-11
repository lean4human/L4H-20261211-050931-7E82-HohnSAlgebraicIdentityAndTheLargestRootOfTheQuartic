import Target

/-- Hohn's identity: expanding both sides in `y⁻¹`. -/
lemma lhs_eq (y : ℝ) (hy : y ≠ 0) :
    lhs y = -(2 * (y ^ 2 + 1) * (y ^ 4 - y ^ 3 - y ^ 2 - y + 1)) / y ^ 6 := by
  unfold lhs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  field_simp
  ring

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨lhs_eq, ?_⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt 13 := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = Real.sqrt (2 * s - 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (1 + s) / 2 := ⟨_, rfl⟩
  have hr : rConst = (1 + s + t) / 4 := by rw [ht_def, hs_def]; rfl
  have hs2 : s ^ 2 = 13 := by rw [hs_def]; exact Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := by rw [hs_def]; exact Real.sqrt_nonneg _
  have hs1 : 1 < s := by nlinarith
  have hs5 : s < 5 := by nlinarith
  have ht2 : t ^ 2 = 2 * s - 2 := by rw [ht_def]; exact Real.sq_sqrt (by linarith)
  have ht0 : 0 ≤ t := by rw [ht_def]; exact Real.sqrt_nonneg _
  -- r is a root of y^2 - β y + 1
  have hrq : rConst ^ 2 - β * rConst + 1 = 0 := by
    rw [hr, hβ]; linear_combination (1 / 16) * ht2 - (1 / 16) * hs2
  have hβ2 : β ^ 2 - β - 3 = 0 := by
    rw [hβ]; linear_combination (1 / 4) * hs2
  -- factorisation of Q
  have hQ : ∀ y : ℝ, y ^ 4 - y ^ 3 - y ^ 2 - y + 1
      = (y ^ 2 - β * y + 1) * (y ^ 2 + (β - 1) * y + 1) := by
    intro y; linear_combination y ^ 2 * hβ2
  have hrpos : 0 < rConst := by rw [hr]; linarith
  have hb1 : 0 < β - 1 := by rw [hβ]; linarith
  have hb2 : β - 1 < 2 := by rw [hβ]; linarith
  have hbsq : (β - 1) ^ 2 < 4 := by nlinarith
  refine ⟨⟨hrpos.ne', ?_⟩, ?_⟩
  · rw [lhs_eq _ hrpos.ne', hQ, hrq]; simp
  · rintro y ⟨hy, hly⟩
    rw [lhs_eq _ hy] at hly
    have hQy : y ^ 4 - y ^ 3 - y ^ 2 - y + 1 = 0 := by
      have h1 : y ^ 2 + 1 ≠ 0 := by positivity
      rcases div_eq_zero_iff.mp hly with h | h
      · rcases mul_eq_zero.mp (neg_eq_zero.mp h) with h' | h'
        · exact absurd h' (mul_ne_zero two_ne_zero h1)
        · exact h'
      · exact absurd h (pow_ne_zero _ hy)
    rw [hQ] at hQy
    have hpos : 0 < y ^ 2 + (β - 1) * y + 1 := by
      nlinarith [sq_nonneg (y + (β - 1) / 2)]
    have hyq : y ^ 2 - β * y + 1 = 0 := by
      rcases mul_eq_zero.mp hQy with h | h
      · exact h
      · linarith
    by_contra hlt
    push_neg at hlt
    have hfac : (y - rConst) * (y + rConst - β) = 0 := by
      linear_combination hyq - hrq
    have h1 : 0 < y - rConst := by linarith
    have h2 : 0 < y + rConst - β := by linarith
    have := mul_pos h1 h2
    linarith

module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Coarse

/-! # Optimal binary decisions and a sharp comparison inequality -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {p q : B × C → ℝ} {F : B → A} {Y : C → ℝ}

theorem accuracy_rows (p : B × C → ℝ) (Y : C → ℝ) (h : B → ℝ) :
    accuracy p Y h = (1+∑ b, h b*(∑ c, p (b,c)*Y c))/2 := by
  unfold accuracy
  rw [Fintype.sum_prod_type]
  simp_rw [mul_sum, mul_left_comm (h _) (p _)]

theorem optimal (p : B × C → ℝ) (Y : C → ℝ) (h : B → ℝ) (hh : ∀ b, |h b| ≤ 1) :
    accuracy p Y h ≤ best p Y := by
  rw [accuracy_rows,best]
  gcongr with b
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hh b)

omit [Fintype B] in
theorem sign_rule (p : B × C → ℝ) (Y : C → ℝ) (b : B) :
    |chooseSign p Y b|=1 := by unfold chooseSign;split <;> simp

/-- The maximum is attained for every table, including empty observation rows. -/
theorem attainment (p : B × C → ℝ) (Y : C → ℝ) :
    accuracy p Y (chooseSign p Y) = best p Y := by
  rw [accuracy_rows,best]
  have h (b) : chooseSign p Y b * (∑ c, p (b,c)*Y c) = |∑ c, p (b,c)*Y c| := by
    unfold chooseSign
    split
    · next he => rw [one_mul,abs_of_nonneg he]
    next he => rw [neg_one_mul,abs_of_neg (not_le.mp he)]
  simp_rw [h]

theorem pull_accuracy (p : B × C → ℝ) (F : B → A) (Y : C → ℝ) (h : A → ℝ) :
    accuracy (merge F p) Y h = accuracy p Y (h ∘ F) := by
  unfold accuracy merge
  rw [image_average];rfl

/-- Information cannot hurt the best decision. -/
theorem decision_order (p : B × C → ℝ) (F : B → A) (Y : C → ℝ) :
    best (merge F p) Y ≤ best p Y := by
  rw [← attainment (merge F p),pull_accuracy]
  exact optimal _ _ _ (fun b => (sign_rule _ _ _).le)

theorem fit_accuracy (hp : law p) (F : B → A) (Y : C → ℝ) :
    best (fitted F p) Y = best (merge F p) Y := by
  have hm : law (merge F p) := image_law _ hp
  let g (a) := |∑ c, merge F p (a,c)*Y c|
  have hz (a) (ha : marginal (merge F p) a=0) : g a = 0 := by
    simp [g,zero_row hm ha]
  have h (b) : |∑ c, fitted F p (b,c)*Y c| =
      marginal p b / marginal (merge F p) (F b) * g (F b) := by
    have hn : 0 ≤ marginal p b / marginal (merge F p) (F b) :=
      div_nonneg ((image_law _ hp).1 _) ((image_law _ hm).1 _)
    simp only [fitted,mul_assoc,← mul_sum,abs_mul,abs_of_nonneg hn,g]
  unfold best
  simp_rw [h]
  rw [sum_ratio p F g hz]

theorem best_lipschitz (p q : B × C → ℝ) (hy : ∀ c, |Y c| ≤ 1) :
    2*(best p Y-best q Y) ≤ ∑ z, |p z-q z| := by
  unfold best
  rw [Fintype.sum_prod_type]
  have hh (b) : |∑ c, p (b,c)*Y c| - |∑ c, q (b,c)*Y c| ≤ ∑ c, |p (b,c)-q (b,c)| := by
    apply (abs_sub_abs_le_abs_sub _ _).trans
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro c _
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hy c)
  have he := sum_le_sum (s:=univ) (fun b _ => hh b)
  rw [sum_sub_distrib] at he
  linarith

/-- Information loss in nats controls squared loss in Bayes accuracy. -/
theorem accuracy_cost (hp : law p) (F : B → A) (hy : ∀ c, |Y c| ≤ 1) :
    2*(best p Y-best (merge F p) Y)^2 ≤ cost F p := by
  have h := best_lipschitz p (fitted F p) hy
  rw [fit_accuracy hp] at h
  have he := (pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (decision_order p F Y))) h 2).trans (table_pinsker hp F)
  linarith

end
end BernoulliComponents
end

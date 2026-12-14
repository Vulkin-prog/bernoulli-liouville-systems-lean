module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Bernoulli

/-! # A sharp finite Pinsker bound, including vanishing probabilities -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

theorem log_derivative (hx : 0 < a) :
    HasDerivAt logGap ((a-1)^3/(a*(2*a+1)^2)) a := by
  have h := hasDerivAt_id' a
  have h₁ := (h.sub_const (1:ℝ)).mul (h.add_const (5:ℝ))
  have h₂ := ((h.const_mul (2:ℝ)).add_const (1:ℝ)).const_mul (2:ℝ)
  have hh := (h₁.div h₂ (by dsimp;positivity)).sub (Real.hasDerivAt_log hx.ne')
  change HasDerivAt logGap _ a at hh
  convert hh using 1
  dsimp
  field_simp
  ring

/-- The derivative of the gap changes sign exactly at 1. -/
theorem log_majorant (hx : 0 < a) : Real.log a ≤ (a-1)*(a+5)/(2*(2*a+1)) := by
  have h₁ : logGap 1=0 := by norm_num [logGap]
  rw [← sub_nonneg]
  change 0 ≤ logGap a
  rw [← h₁]
  let d (x : ℝ) := (x-1)^3/(x*(2*x+1)^2)
  rcases le_total a 1 with h|h
  · have he : AntitoneOn logGap (Set.Icc a 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=d) (convex_Icc _ _)
      · exact fun x h => (log_derivative (hx.trans_le h.1)).continuousAt.continuousWithinAt
      · exact fun x h => (log_derivative (hx.trans_le (interior_subset h).1)).hasDerivWithinAt
      intro x h
      have hx' := hx.trans_le (interior_subset h).1
      have hu : x-1 ≤ 0 := sub_nonpos.mpr (interior_subset h).2
      exact div_nonpos_of_nonpos_of_nonneg (by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu) (by positivity)
    exact he (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  have he : MonotoneOn logGap (Set.Icc 1 a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=d) (convex_Icc _ _)
    · exact fun x h => (log_derivative (lt_of_lt_of_le zero_lt_one h.1)).continuousAt.continuousWithinAt
    · exact fun x h => (log_derivative (lt_of_lt_of_le zero_lt_one (interior_subset h).1)).hasDerivWithinAt
    intro x h
    have hx' := lt_of_lt_of_le zero_lt_one (interior_subset h).1
    have hu := sub_nonneg.mpr (interior_subset h).1
    unfold d
    positivity
  exact he (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

theorem pinsker_scalar (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < a → 0 < b) :
    |a-b|^2 ≤ (a+2*b) * ((2/3)*(-a*Real.log b+(b-a)-Real.negMulLog a)) := by
  rw [sq_abs]
  rcases ha.eq_or_lt with h|h
  · rw [← h,Real.negMulLog_zero]
    nlinarith [sq_nonneg b]
  have ht := log_majorant (div_pos (hh h) h)
  rw [Real.log_div (hh h).ne' h.ne'] at ht
  have he : (b/a-1)*(b/a+5)/(2*(2*(b/a)+1)) = (b-a)*(b+5*a)/(2*a*(2*b+a)) := by
    field_simp
  rw [he,le_div_iff₀ (by positivity)] at ht
  rw [Real.negMulLog_def]
  linarith

/-- Sharp Pinsker inequality in nats. Absolute continuity is required
only on the positive atoms of the first law. -/
theorem pinsker {A : Type} [Fintype A] {p q : A → ℝ}
    (hp : law p) (hq : law q) (hs : ∀ i, 0 < p i → 0 < q i) :
    (∑ i, |p i-q i|)^2 ≤ 2*((∑ i, -p i*Real.log (q i))-entropy p) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r:=fun i => |p i-q i|)
    (f:=fun i => p i+2*q i)
    (g:=fun i => (2/3)*(-p i*Real.log (q i)+(q i-p i)-Real.negMulLog (p i)))
    (fun i _ => by have := hp.1 i;have := hq.1 i; positivity)
    (fun i _ => mul_nonneg (by norm_num)
      (sub_nonneg.mpr (below_tangent (hp.1 i) (hq.1 i) (hs i))))
    (fun i _ => pinsker_scalar (hp.1 i) (hq.1 i) (hs i))
  apply h.trans_eq
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,hp.2,hq.2]
  unfold entropy
  ring

end
end BernoulliComponents
end

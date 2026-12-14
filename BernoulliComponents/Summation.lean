module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Future

/-! # Summable loss of accuracy at every fixed prediction gap -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

open Filter
open scoped Topology
variable {P : Process} {g : Word r → Bool} {Y : ℕ → Word k → ℝ}

theorem gain_nonneg (g : Word r → Bool) (P : Process) (Y : Word k → ℝ) (n : ℕ) :
    0 ≤ gain g P Y n := by
  rw [gain,← block_merge]
  exact sub_nonneg.mpr (decision_order _ _ _)

theorem drop_sum (hp : stationary P) (g : Word r → Bool) (k m : ℕ) :
    (∑ n ∈ range m, (loss g P n-loss g P (n+k))) =
    ∑ i ∈ range k, (loss g P i-loss g P (i+m)) ∧
    (∑ i ∈ range k, (loss g P i-loss g P (i+m))) ≤ k*(r*Real.log 2) := by
  constructor
  · have h := sum_range_add (loss g P) k m
    rw [add_comm k m, sum_range_add] at h
    simp_rw [add_comm k _,add_comm m _] at h
    rw [sum_sub_distrib,sum_sub_distrib]
    linarith
  calc
    _ ≤ ∑ _i ∈ range k, (r*Real.log 2) :=
      sum_le_sum fun i _ => (sub_le_self _ (loss_bounds hp g _).1).trans (loss_bounds hp g i).2
    _ = _ := by simp [nsmul_eq_mul]

theorem distance_partial (hp : stationary P) (g : Word r → Bool) (k m : ℕ) :
    ∑ n ∈ range m, distance g P k n ^ 2 ≤ 2*k*(r*Real.log 2) := by
  have he (n : ℕ) : distance g P k n ^ 2 ≤ 2*(loss g P n-loss g P (n+k)) := by
    rw [← exact_drop hp]
    exact table_pinsker (law_raw hp _ _ _) _
  have hs := sum_le_sum (s:=range m) fun n _ => he n
  rw [← mul_sum,(drop_sum hp g k m).1] at hs
  exact hs.trans (by rw [mul_assoc]; gcongr;exact (drop_sum hp g k m).2)

/-- A bound on the sum over all past lengths of the squared mean L¹ error
in approximating the raw conditional future by its output-past counterpart. -/
theorem distance_series (hp : stationary P) (g : Word r → Bool) (k : ℕ) :
    Summable (fun n => distance g P k n ^ 2) ∧
    ∑' n, distance g P k n ^ 2 ≤ 2*k*(r*Real.log 2) := by
  have h := summable_of_sum_range_le (fun n => sq_nonneg _) (distance_partial hp g k)
  exact ⟨h,h.tsum_le_of_sum_range_le (distance_partial hp g k)⟩

theorem gain_partial (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1)
    (m : ℕ) : ∑ n ∈ range m, gain g P (Y n) n ^ 2 ≤ k*(r*Real.log 2)/2 := by
  have he (n) : 2*gain g P (Y n) n ^ 2 ≤ loss g P n-loss g P (n+k) := by
    unfold gain
    rw [← exact_drop hp,← block_merge]
    exact accuracy_cost (law_raw hp _ _ _) _ (hy n)
  have h := sum_le_sum (s:=range m) fun n _ => he n
  rw [← mul_sum,(drop_sum hp g k m).1] at h
  linarith [h.trans (drop_sum hp g k m).2]

/-- Uniformly over bounded, even length-dependent, responses, the square
losses in Bayes success are summable with an explicit total. -/
theorem gain_series (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1) :
    Summable (fun n => gain g P (Y n) n ^ 2) ∧
    ∑' n, gain g P (Y n) n ^ 2 ≤ k*(r*Real.log 2)/2 := by
  have h := summable_of_sum_range_le (fun n => sq_nonneg _) (gain_partial hp g hy)
  exact ⟨h,h.tsum_le_of_sum_range_le (gain_partial hp g hy)⟩

/-- A finite set of lengths on which the discrepancy reaches ε can never
contain more than k r log(2)/(2 ε²) elements. -/
theorem bad_lengths (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1)
    (s : Finset ℕ) (ha : 0 < a) (hs : ∀ n ∈ s, a ≤ gain g P (Y n) n) :
    (s.card:ℝ) ≤ k*(r*Real.log 2)/2/a^2 := by
  obtain ⟨m,hm⟩ := s.exists_nat_subset_range
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _n ∈ s, a^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ n ∈ s, gain g P (Y n) n ^ 2 := sum_le_sum fun n hn => pow_le_pow_left₀ ha.le (hs n hn) _
    _ ≤ ∑ n ∈ range m, gain g P (Y n) n ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := gain_partial hp g hy _

theorem vanish (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1) :
    Tendsto (fun n => gain g P (Y n) n) atTop (𝓝 0) := by
  have h := (gain_series hp g hy).1.tendsto_atTop_zero.sqrt
  simpa only [Real.sqrt_sq (gain_nonneg _ _ _ _),Real.sqrt_zero] using h

/-- Transfer of a limiting prediction formula without a rate hypothesis. -/
theorem transfer (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1)
    (hr : Tendsto (fun n => best (rawLaw g P n k) (Y n)) atTop (𝓝 a)) :
    Tendsto (fun n => best (blockLaw (output g P) n k) (Y n)) atTop (𝓝 a) := by
  simpa only [gain,sub_sub_cancel,sub_zero] using hr.sub (vanish hp g hy)

end
end BernoulliComponents
end

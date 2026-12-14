module

public import BernoulliComponents.BasisData

/-! # Divergence of prime harmonic mass in each reduced residue class -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

open Filter
open scoped Topology
variable {q a : ℕ}

theorem shell_limit [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun n : ℕ => (∑ p ∈ shell q a n, Real.log p)/(2:ℝ)^n) atTop
      (𝓝 ((q.totient:ℝ)⁻¹)) := by
  let A := fun n : ℕ => ∑ p ∈ Ioc 0 (2^n) with Nat.Prime p ∧ p ≡ a [MOD q], Real.log p
  have he : Tendsto (fun n => A n / (2:ℝ)^n) atTop (𝓝 ((q.totient:ℝ)⁻¹)) := by
    have h := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)))
    simp only [Function.comp_def,Nat.floor_natCast] at h
    simpa only [A,Nat.cast_pow,Nat.cast_ofNat] using h
  have hh := ((he.comp (tendsto_add_atTop_nat 1)).const_mul (2:ℝ)).sub he
  rw [show 2*(q.totient:ℝ)⁻¹-(q.totient:ℝ)⁻¹=(q.totient:ℝ)⁻¹ by ring] at hh
  apply hh.congr'
  refine Eventually.of_forall fun n => ?_
  have hI : A n + (∑ p ∈ shell q a n, Real.log p)= A (n+1) := by
    simp only [A,shell,sum_filter]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp only [Function.comp_apply,← hI,pow_succ]
  field_simp
  ring

theorem shell_comparison (q a n : ℕ) :
    (∑ p ∈ shell q a n, Real.log p)/(2:ℝ)^n ≤
      2*((n:ℝ)+1)*Real.log 2 * primeWeight q a n := by
  unfold primeWeight
  rw [sum_div,mul_sum]
  apply sum_le_sum
  intro p hp
  have hd := (mem_filter.mp hp).2.1
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hd.pos
  have hp₁ : (p:ℝ)≤(2:ℝ)^(n+1) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hh := Real.log_le_log hp₀ hp₁
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
  rw [pow_succ] at hp₁
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp₁ (Real.log_nonneg (show (1:ℝ)≤p by
    exact_mod_cast hd.one_le)),mul_le_mul_of_nonneg_left hh (show 0≤(2:ℝ)^n by positivity)]

/-- Prime harmonic mass diverges on each reduced progression. -/
theorem divergent [NeZero q] (ha : a.Coprime q) :
    ¬Summable (primeWeight q a) := by
  intro h
  have ht : (0:ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
  have hp : 0 < (q.totient:ℝ)⁻¹ := by positivity
  have hh := (shell_limit ha).eventually (lt_mem_nhds (half_lt_self hp))
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply (h.mul_left (4*q.totient*Real.log 2)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hh] with n hn
  have hl : (q.totient:ℝ)⁻¹/2 ≤ 2*((n:ℝ)+1)*Real.log 2 * primeWeight q a n :=
    le_trans (le_of_lt hn) (shell_comparison _ _ _)
  rw [Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_pos (by positivity),
    div_le_iff₀ (by positivity)]
  field_simp at hl
  linarith

/-- No bound can hold on all finite sets of the indicated primes. -/
theorem unbounded_prime_mass [NeZero q] (ha : a.Coprime q) (b : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≡ a [MOD q]) ∧ b < ∑ p ∈ S, 1/(p:ℝ) := by
  by_contra! h
  apply divergent ha
  apply summable_of_sum_range_le (f:=primeWeight q a) (c:=b) (fun n => sum_nonneg fun p _ => by positivity)
  intro n
  let f := fun p : ℕ => if Nat.Prime p ∧ p ≡ a [MOD q] then 1/(p:ℝ) else 0
  have he : (∑ i ∈ range n, primeWeight q a i)=∑ p ∈ Ioc 1 (2^n), f p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,primeWeight,shell,sum_filter]
      exact sum_Ioc_consecutive f (Nat.one_le_two_pow) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [he]
  simp only [f,← sum_filter]
  exact h _ (fun _ h => (mem_filter.mp h).2)

end
end BernoulliComponents
end

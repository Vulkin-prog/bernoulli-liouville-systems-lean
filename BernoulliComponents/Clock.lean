module

public import BernoulliComponents.Harmonic
public import Mathlib.Probability.Martingale.Convergence

/-! # Prime tests and independence of the profinite origin -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {q a : ℕ} {g : ℕ → Ω → ℝ} {f : Ω → ℝ} {d : ℝ}

omit [IsProbabilityMeasure μ] in
theorem orthogonal_sum (S : Finset ℕ) (hg : ∀ p ∈ S, MemLp (g p) 2 μ)
    (hv : ∀ p ∈ S, ∀ l ∈ S, (∫ ω, g p ω*g l ω ∂μ) ≤ if p=l then 1/(p:ℝ) else 0) :
    (∫ ω, (∑ p ∈ S, g p ω)*(∑ p ∈ S, g p ω) ∂μ) ≤ ∑ p ∈ S, 1/(p:ℝ) := by
  have hs := memLp_finsetSum S hg
  simp_rw [sum_mul]
  rw [integral_finsetSum (f:=fun i ω => g i ω*(∑ p ∈ S, g p ω)) S
    (fun i hi => (hg i hi).integrable_mul hs)]
  apply sum_le_sum
  intro p hp
  simp_rw [mul_sum]
  rw [integral_finsetSum (f:=fun i ω => g p ω*g i ω) S (fun i hi => (hg p hp).integrable_mul (hg i hi))]
  apply (sum_le_sum (s:=S) (fun i hi => hv p hp i hi)).trans
  simp [hp]

omit [IsProbabilityMeasure μ] in
theorem bessel_test (S : Finset ℕ) (hf : MemLp f 2 μ) (hg : ∀ p ∈ S, MemLp (g p) 2 μ)
    (hv : ∀ p ∈ S, ∀ l ∈ S, (∫ ω, g p ω*g l ω ∂μ) ≤ if p=l then 1/(p:ℝ) else 0)
    (hm : ∀ p ∈ S, (∫ ω, f ω*g p ω ∂μ)=d*(1/(p:ℝ))) :
    d^2 * (∑ p ∈ S, 1/(p:ℝ)) ≤ ∫ ω, f ω*f ω ∂μ := by
  let G := fun ω => ∑ p ∈ S, g p ω
  have hs : MemLp G 2 μ := memLp_finsetSum S hg
  have he : (∫ ω, f ω*G ω ∂μ)=d*(∑ p ∈ S, 1/(p:ℝ)) := by
    simp only [G,mul_sum]
    rw [integral_finsetSum (f:=fun i ω => f ω*g i ω) S (fun i hi => hf.integrable_mul (hg i hi))]
    exact sum_congr rfl hm
  have h : 0 ≤ ∫ ω, f ω*f ω - 2*d*(f ω*G ω)+d^2*(G ω*G ω) ∂μ := by
    apply integral_nonneg
    intro ω
    dsimp
    nlinarith [sq_nonneg (f ω-d*G ω)]
  have hf' : Integrable (fun ω => f ω*f ω) μ := hf.integrable_mul hf
  have hg' : Integrable (fun ω => G ω*G ω) μ := hs.integrable_mul hs
  have ht : Integrable (fun ω => f ω*G ω) μ := hf.integrable_mul hs
  have hr : Integrable (fun ω => f ω*f ω-2*d*(f ω*G ω)) μ := hf'.sub (ht.const_mul _)
  rw [integral_add hr (hg'.const_mul _),integral_sub hf' (ht.const_mul _),
    integral_const_mul,integral_const_mul,he] at h
  unfold G at h
  linarith [mul_le_mul_of_nonneg_left (orthogonal_sum S hg hv) (sq_nonneg d)]

omit [IsProbabilityMeasure μ] in
/-- If the covariance with every prime-divisibility test in one reduced
class is a fixed discrepancy divided by p, then the discrepancy vanishes. -/
theorem zero_discrepancy [NeZero q] (ha : a.Coprime q) (hf : MemLp f 2 μ)
    (hg : ∀ p, Nat.Prime p → MemLp (g p) 2 μ)
    (hv : ∀ p, Nat.Prime p → ∀ l, Nat.Prime l →
      (∫ ω, g p ω*g l ω ∂μ) ≤ if p=l then 1/(p:ℝ) else 0)
    (hm : ∀ p, Nat.Prime p → p ≡ a [MOD q] → (∫ ω, f ω*g p ω ∂μ)=d*(1/(p:ℝ))) :
    d=0 := by
  by_contra h
  have hd : 0 < d^2 := sq_pos_of_ne_zero h
  obtain ⟨S,hS,hb⟩ := unbounded_prime_mass ha ((∫ ω, f ω*f ω ∂μ)/d^2)
  have hh := bessel_test S hf (fun p hp => hg _ (hS _ hp).1)
    (fun p hp l hl => hv _ (hS _ hp).1 _ (hS _ hl).1)
    (fun p hp => hm _ (hS _ hp).1 (hS _ hp).2)
  rw [div_lt_iff₀ hd,mul_comm] at hb
  exact (not_lt_of_ge hh) hb

end
end BernoulliComponents
end

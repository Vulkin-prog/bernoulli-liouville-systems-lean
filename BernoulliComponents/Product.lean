module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Kernel

/-! # The conditional product and its two prediction regimes -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {r n k t : ℕ} {P : Process} {X : ℤ → Ω → Bool} {g : Word r → Bool}

variable {H : ℤ → Ω → ℝ}

theorem actual_sites (X : ℤ → Ω → Bool) (D : Finset (Fin r)) (k : ℕ) :
    (fun w => (pm (signal (parity D) X k w):ℝ)) = signs X (sites D k) := by
  funext w
  have hh : (k:ℤ) ∉ D.image (fun i => (k:ℤ)-r+i.val) := by
    simp only [mem_image,not_exists,not_and]
    intros
    omega
  have hi : Set.InjOn (fun i : Fin r => (k:ℤ)-r+i.val) ↑D := by
    intro i _ j _ he
    apply Fin.ext
    change (k:ℤ)-r+i.val=(k:ℤ)-r+j.val at he
    omega
  have he (a b : Bool) : pm (a ^^ b)=pm a*pm b := by cases a <;> cases b <;> norm_num [pm]
  rw [signal,he,parity_sign,signs,sites,prod_insert hh,prod_image hi]
  push_cast
  rfl

/-- The conditional prediction formula, pulled back to the sign system. -/
theorem predicted_product (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (D : Finset (Fin r)) (k : ℕ) :
    μ[signs X (sites D k) | pastField (signal (parity D) X)] =ᵐ[μ]
      signs X {i ∈ sites D k | i < 0} * biases H {i ∈ sites D k | 0 ≤ i} := by
  have h := same_prediction hp hx (parity D) (last_bounded k)
  have he : response X (parity D) (lastSign k) = signs X (sites D k) := by
    rw [← actual_sites]
    funext w
    simp [response,lastSign,sample]
  rw [he] at h
  exact h.symm.trans (raw_cut hx hk _)

/-- The limiting success for every nonempty finite product, including
singletons, when the structural input holds. -/
theorem product_limit (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (D : Finset (Fin r)) (k : ℕ) :
    Tendsto (success P (parity D) k) atTop
      (𝓝 ((1+∫ ω, |biases H {i ∈ sites D k | 0 ≤ i} ω| ∂μ)/2)) := by
  have h := predict_sign hp hx (parity D) k
  rw [actual_sites] at h
  have he : (∫ ω, |μ[signs X (sites D k) | pastField X] ω| ∂μ) =
      ∫ ω, |biases H {i ∈ sites D k | 0 ≤ i} ω| ∂μ := by
    apply integral_congr_ae
    filter_upwards [raw_cut hx hk (sites D k)] with ω hh
    rw [hh,Pi.mul_apply,abs_mul,signs_abs,one_mul]
  rw [he] at h
  exact h

/-- All nonempty products have the same one-step success under the kernel. -/
theorem one_step (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (D : Finset (Fin r)) :
    Tendsto (success P (parity D) 0) atTop (𝓝 ((1+∫ ω, |H 0 ω| ∂μ)/2)) := by
  have he : {i ∈ sites D 0 | 0 ≤ i} = {0} := by
    ext x
    simp only [mem_filter,sites,mem_insert,mem_image,mem_singleton]
    constructor
    · rintro ⟨e|⟨i,_,e⟩,h⟩ <;> omega
    intro h
    exact ⟨Or.inl (by omega),by omega⟩
  simpa only [he,biases,prod_singleton] using product_limit hp hx hk D 0

/-- The two branches of the single-lag formula. The gap is k+1 and all
amplitude indices are in coordinates relative to the cut. -/
theorem pair_limit (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (hr : 0 < r) (k : ℕ) :
    Tendsto (success P (pairRule hr) k) atTop
      (𝓝 ((1 + if r ≤ k then ∫ ω, |H ((k:ℤ)-r) ω * H k ω| ∂μ
        else ∫ ω, |H k ω| ∂μ)/2)) := by
  have h := product_limit hp hx hk ({⟨0,hr⟩} : Finset (Fin r)) k
  have he : sites ({⟨0,hr⟩} : Finset (Fin r)) k = {(k:ℤ)-r,(k:ℤ)} := by
    simp [sites,pair_comm]
  rw [he] at h
  have hne : (k:ℤ)-r ≠ (k:ℤ) := by omega
  by_cases e : r ≤ k
  · rw [ite_eq_left e]
    simpa only [filter_insert,show 0 ≤ (k:ℤ)-r by omega,Nat.cast_nonneg,ite_true,
      filter_singleton,pairRule,biases,prod_pair hne] using h
  rw [ite_eq_right e]
  simpa only [filter_insert,show ¬0 ≤ (k:ℤ)-r by omega,Nat.cast_nonneg,ite_false,ite_true,
    filter_singleton,pairRule,biases,prod_singleton] using h

end
end BernoulliComponents
end

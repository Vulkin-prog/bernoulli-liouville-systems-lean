module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Paths

/-! # Prediction from finite and infinite pasts -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {r n k t : ℕ} {P : Process} {X : ℤ → Ω → Bool} {g : Word r → Bool}

theorem last_bounded (k : ℕ) (w : Word (k+1)) : |lastSign k w| ≤ 1 := by
  unfold lastSign pm
  split <;> norm_num

theorem distance_zero (hp : stationary P) (g : Word r → Bool) (k : ℕ) :
    Tendsto (distance g P k) atTop (𝓝 0) := by
  have hn (n) : 0 ≤ distance g P k n := sum_nonneg fun _ _ => abs_nonneg _
  have h := (distance_series hp g k).1.tendsto_atTop_zero.sqrt
  simpa only [Real.sqrt_sq (hn _),Real.sqrt_zero] using h

theorem finite_conditional (hp : stationary P) (hx : realizes μ X P)
    (g : Word r → Bool) {Y : Word k → ℝ} (hy : ∀ c, |Y c| ≤ 1) (n : ℕ) :
    (∫ ω, |μ[response X g Y | observed (past X (n+r))] ω -
      μ[response X g Y | observed (past (signal g X) n)] ω| ∂μ) ≤ distance g P k n := by
  have hl := observed_le (signal_law hx g) n
  rw [← past_filter] at hl ⊢
  exact mean_distance (law_raw hp g n k) (sliding g n) (raw_model hx g n k)
    (observed_le hx _) hl hy

/-- The entire raw past and the entire filtered past give almost surely
identical conditional predictions for every bounded future-block response.
Taking all word indicators identifies the two conditional distributions. -/
theorem same_prediction (hp : stationary P) (hx : realizes μ X P)
    (g : Word r → Bool) {Y : Word k → ℝ} (hy : ∀ c, |Y c| ≤ 1) :
    μ[response X g Y | pastField X] =ᵐ[μ] μ[response X g Y | pastField (signal g X)] := by
  let ℱ : Filtration ℕ m₀ := ⟨fun n => observed (past X (n+r)),
    fun _ _ h => past_mono X (Nat.add_le_add_right h r),fun _ => observed_le hx _⟩
  let 𝒢 : Filtration ℕ m₀ := ⟨fun n => observed (past (signal g X) n),past_mono _,
    observed_le (signal_law hx g)⟩
  rw [← full_past X r]
  apply same_limit ℱ 𝒢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (distance_zero hp g k)
    (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (finite_conditional hp hx g hy)

/-- Optimal finite-past success converges to the formula computed from the
raw past, even though only outputs enter the finite decision. -/
theorem prediction_limit (hp : stationary P) (hx : realizes μ X P)
    (g : Word r → Bool) {Y : Word k → ℝ} (hy : ∀ c, |Y c| ≤ 1) :
    Tendsto (fun n => best (blockLaw (output g P) n k) Y) atTop
      (𝓝 ((1+∫ ω, |μ[response X g Y | pastField X] ω| ∂μ)/2)) := by
  let ℱ : Filtration ℕ m₀ := ⟨fun n => observed (past X (n+r)),
    fun _ _ h => past_mono X (Nat.add_le_add_right h r),fun _ => observed_le hx _⟩
  apply transfer (Y:=fun _ => Y) hp g (fun _ => hy)
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).add
    (absolute_martingale (μ:=μ) ℱ (response X g Y))).div_const 2
  rw [← full_past X r]
  exact h.congr' (Eventually.of_forall (fun n => (bayes (law_raw hp g n k) (raw_model hx g n k)
    (observed_le hx _) Y).symm))

/-- The specialization to the last output, at a prediction gap of k+1. -/
theorem predict_sign (hp : stationary P) (hx : realizes μ X P) (g : Word r → Bool) (k : ℕ) :
    Tendsto (fun n => best (blockLaw (output g P) n (k+1)) (lastSign k)) atTop
      (𝓝 ((1+∫ ω, |μ[(fun w => (pm (signal g X k w):ℝ)) | pastField X] ω| ∂μ)/2)) := by
  have h := prediction_limit hp hx g (last_bounded k)
  have he : response X g (lastSign k) = fun w => (pm (signal g X k w):ℝ) := by
    funext w
    simp [response,lastSign,sample]
  rw [he] at h
  exact h

end
end BernoulliComponents
end

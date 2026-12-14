module

public import BernoulliComponents.Condition

/-! # L¹ comparison for conditional means on arbitrary probability spaces -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {p : B × C → ℝ} {U : Ω → B} {V : Ω → C} {Y : C → ℝ}

theorem fit_row_identity (p : B × C → ℝ) (F : B → A) (Y : C → ℝ) (b : B) :
    marginal p b * rowMean (merge F p) Y (F b) = ∑ c, fitted F p (b,c)*Y c := by
  simp only [rowMean,fitted,mul_assoc,← mul_sum]
  ring

theorem row_distance (hp : law p) (F : B → A) (hy : ∀ c, |Y c| ≤ 1) :
    (∑ b, marginal p b * |rowMean p Y b-rowMean (merge F p) Y (F b)|) ≤
    ∑ z, |p z-fitted F p z| := by
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro b _
  have hn : 0 ≤ marginal p b := (image_law _ hp).1 _
  rw [← abs_of_nonneg hn,← abs_mul,mul_sub,row_identity hp,fit_row_identity p,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro c _
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hy c)

omit [IsProbabilityMeasure μ] in
theorem merge_model (hu : represents μ (fun ω => (U ω,V ω)) p) (F : B → A) :
    represents μ (fun ω => (F (U ω),V ω)) (merge F p) :=
  represents_map hu (fun z => (F z.1,z.2))

/-- The difference of the two conditional means in L¹ is bounded by
the mean L¹ distance of the conditional probability vectors. -/
theorem mean_distance (hp : law p) (F : B → A) (hu : represents μ (fun ω => (U ω,V ω)) p)
    (hl : observed U ≤ m₀) (hf : observed (F ∘ U) ≤ m₀) (hy : ∀ c, |Y c| ≤ 1) :
    (∫ ω, |μ[(Y ∘ V) | observed U] ω - μ[(Y ∘ V) | observed (F ∘ U)] ω| ∂μ) ≤
    ∑ z, |p z-fitted F p z| := by
  let f b := |rowMean p Y b-rowMean (merge F p) Y (F b)|
  have hm : law (merge F p) := image_law _ hp
  have hi : (fun ω => |μ[(Y ∘ V) | observed U] ω - μ[(Y ∘ V) | observed (F ∘ U)] ω|) =ᵐ[μ]
      fun ω => f (U ω) := by
    filter_upwards [row_condition hp hu hl Y,row_condition (U:=F ∘ U) hm (merge_model hu F) hf Y] with ω h₁ h₂
    rw [← h₁,← h₂]
    rfl
  rw [integral_congr_ae hi]
  exact ((represents_map hu Prod.fst f).2).trans_le (row_distance hp F hy)

theorem absolute_martingale (ℱ : Filtration ℕ m₀) (X : Ω → ℝ) :
    Tendsto (fun n => ∫ ω, |μ[X | ℱ n] ω| ∂μ) atTop
      (𝓝 (∫ ω, |μ[X | ⨆ n, ℱ n] ω| ∂μ)) := by
  let f (n : ℕ) := μ[X | ℱ n]
  let h := μ[X | ⨆ n, ℱ n]
  refine tendsto_integral_of_L1' (fun ω => |h ω|) (F:=fun n ω => |f n ω|)
    (Eventually.of_forall (fun _ => integrable_condExp.abs)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_condExp (ℱ:=ℱ) (μ:=μ) X) (fun _ => bot_le) ?_
  intro n
  apply eLpNorm_mono
  · exact (integrable_condExp.abs.sub integrable_condExp.abs).aestronglyMeasurable
  intro ω
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- Equality of two full-past projections from convergence of the expected
absolute discrepancies, with no assumption on the countability of Ω. -/
theorem same_limit (ℱ 𝒢 : Filtration ℕ m₀) (X : Ω → ℝ)
    (h : Tendsto (fun n => ∫ ω, |μ[X | ℱ n] ω - μ[X | 𝒢 n] ω| ∂μ) atTop (𝓝 0)) :
    μ[X | ⨆ n, ℱ n] =ᵐ[μ] μ[X | ⨆ n, 𝒢 n] := by
  let f (n : ℕ) := μ[X | ℱ n] - μ[X | 𝒢 n]
  have hi (n) : Integrable (f n) μ := integrable_condExp.sub integrable_condExp
  have hf : Tendsto (fun n => eLpNorm (f n - 0) 1 μ) atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp h
    simp only [Function.comp_def,ENNReal.ofReal_zero] at ht
    simp_rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (hi _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi _),Real.norm_eq_abs]
    exact ht
  have hg : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop
      (𝓝 ((μ[X | ⨆ n, ℱ n] - μ[X | ⨆ n, 𝒢 n]) ω)) := by
    filter_upwards [tendsto_ae_condExp (μ:=μ) (ℱ:=ℱ) X,tendsto_ae_condExp (μ:=μ) (ℱ:=𝒢) X]
      with ω h₁ h₂ using h₁.sub h₂
  have he := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun n => (hi n).aestronglyMeasurable) hg)
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hf)
  exact he.mono fun _ e => sub_eq_zero.mp e

end
end BernoulliComponents
end

module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Summation

/-! # From joint probability tables to conditional expectations -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {p : B × C → ℝ} {U : Ω → B} {V : Ω → C} {Y : C → ℝ}

omit [IsProbabilityMeasure μ] in
theorem represents_map {X : Ω → B} {w : B → ℝ} (hw : represents μ X w) (F : B → A) :
    represents μ (F ∘ X) (imageLaw F w) := by
  intro h
  rw [image_average]
  exact hw (h ∘ F)

theorem row_identity (hp : law p) (Y : C → ℝ) (b : B) :
    marginal p b * rowMean p Y b = ∑ c, p (b,c)*Y c := by
  by_cases h : marginal p b=0
  · simp [h,zero_row hp h]
  rw [rowMean,mul_div_cancel₀ _ h]

theorem row_test (hp : law p) (Y : C → ℝ) (s : Set B) :
    (∑ z, p z*(if z.1 ∈ s then rowMean p Y z.1 else 0)) =
    ∑ z, p z*(if z.1 ∈ s then Y z.2 else 0) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  by_cases h : b ∈ s
  · simp only [h,ite_true,← sum_mul,← row_sum,row_identity hp]
  simp [h]

omit [IsProbabilityMeasure μ] [Fintype B] in
theorem observed_measurable (U : Ω → B) (g : B → ℝ) :
    Measurable[observed U] (fun ω => g (U ω)) := by
  intro s _
  exact ⟨g ⁻¹' s,trivial,rfl⟩

/-- The row formula is a version of the conditional expectation on a
possibly infinite probability space. -/
theorem row_condition (hp : law p) (hu : represents μ (fun ω => (U ω,V ω)) p)
    (hl : observed U ≤ m₀) (Y : C → ℝ) :
    (fun ω => rowMean p Y (U ω)) =ᵐ[μ] μ[(Y ∘ V) | observed U] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hl (hu (fun z => Y z.2)).1
    (fun _ _ _ => (hu (fun z => rowMean p Y z.1)).1.integrableOn) ?_
    (observed_measurable U _).stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  rw [← integral_indicator (hl _ hs),← integral_indicator (hl _ hs)]
  obtain ⟨t,_,rfl⟩ := hs
  have h₁ := (hu (fun z => if z.1 ∈ t then rowMean p Y z.1 else 0)).2
  have h₂ := (hu (fun z => if z.1 ∈ t then Y z.2 else 0)).2
  rw [row_test hp Y t] at h₁
  simpa only [Set.indicator,Set.mem_preimage,Function.comp_apply] using h₁.trans h₂.symm

/-- The Bayes formula written as an integral of an absolute conditional mean. -/
theorem bayes (hp : law p) (hu : represents μ (fun ω => (U ω,V ω)) p)
    (hl : observed U ≤ m₀) (Y : C → ℝ) :
    best p Y=(1+∫ ω, |μ[(Y ∘ V) | observed U] ω| ∂μ)/2 := by
  have h := (represents_map hu Prod.fst (fun b => |rowMean p Y b|)).2
  have he (b) : imageLaw Prod.fst p b * |rowMean p Y b| = |∑ c, p (b,c)*Y c| := by
    rw [← row_identity hp,abs_mul,marginal,abs_of_nonneg ((image_law Prod.fst hp).1 b)]
  simp_rw [he] at h
  have ht := integral_congr_ae (μ:=μ) (f:=fun ω => |rowMean p Y (U ω)|)
    (g:=fun ω => |μ[(Y ∘ V) | observed U] ω|) ((row_condition hp hu hl Y).mono
      (fun _ e => congrArg abs e))
  rw [best,← ht,← h]
  rfl

end
end BernoulliComponents
end

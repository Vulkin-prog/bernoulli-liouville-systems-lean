module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Prediction

/-! # From a conditional product kernel to the cut formula -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {r n k t : ℕ} {P : Process} {X : ℤ → Ω → Bool} {g : Word r → Bool}

variable {H : ℤ → Ω → ℝ} {S : Finset ℤ}

theorem signs_abs (X : ℤ → Ω → Bool) (S : Finset ℤ) (ω : Ω) : |signs X S ω|=1 := by
  have he (b : Bool) : |(pm b:ℝ)|=1 := by cases b <;> norm_num [pm]
  simp [signs,Finset.abs_prod,he]

omit [IsProbabilityMeasure μ] in
theorem past_le (hx : realizes μ X P) : pastField X ≤ m₀ :=
  iSup_le (observed_le hx)

theorem signs_int (hx : realizes μ X P) (S : Finset ℤ) : Integrable (signs X S) μ := by
  have hm : Measurable (signs X S) :=
    S.measurable_prod fun i _ => (measurable_of_finite (fun b => (pm b:ℝ))).comp (hx.1 i)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω => by
    rw [Real.norm_eq_abs,signs_abs])

omit [IsProbabilityMeasure μ] in
theorem biases_meas (hk : splitMoment μ m X H) (S : Finset ℤ) :
    StronglyMeasurable[m] (biases H S) := (S.measurable_prod fun i _ => hk.2.1 i).stronglyMeasurable

theorem biases_int (hx : realizes μ X P) (hk : splitMoment μ m X H) (S : Finset ℤ) :
    Integrable (biases H S) μ := by
  refine Integrable.of_bound ((biases_meas hk S).mono
    (hk.1.trans (past_le hx))).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,biases,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hk.2.2.1 _ _)

theorem cylinder_integral (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (hS : ∀ i ∈ S, 0 ≤ i) (n : ℕ) {E : Set Ω}
    (he : MeasurableSet[observed (past X n)] E) :
    ∫ ω in E, signs X S ω ∂μ = ∫ ω in E, biases H S ω ∂μ := by
  have hl := hk.1.trans (past_le hx)
  have hE := observed_le hx n _ he
  let I := E.indicator (fun _ => (1:ℝ))
  have hm : I * biases H S = E.indicator (biases H S) := by
    funext ω
    by_cases h : ω ∈ E <;> simp [I,h]
  have hi : Integrable I μ := (integrable_const _).indicator hE
  have hj : Integrable (I * biases H S) μ := by rw [hm];exact (biases_int hx hk S).indicator hE
  have h := (hk.2.2.2 n E he S hS).trans
    (condExp_mul_of_stronglyMeasurable_right (biases_meas hk S) hj hi).symm
  rw [hm] at h
  rw [← integral_indicator hE,← integral_indicator hE,← integral_condExp hl,
    integral_congr_ae h,integral_condExp hl]

theorem finite_projections (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (hS : ∀ i ∈ S, 0 ≤ i) (n : ℕ) :
    μ[signs X S | observed (past X n)] =ᵐ[μ] μ[biases H S | observed (past X n)] := by
  have hl := observed_le hx n
  refine ae_eq_condExp_of_forall_setIntegral_eq hl (biases_int hx hk S)
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  exact (setIntegral_condExp hl (signs_int hx S) hs).trans (cylinder_integral hx hk hS n hs)

/-- Conditional on the entire raw past the product of any distinct future
signs has conditional expectation equal to the corresponding bias product. -/
theorem raw_future (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (hS : ∀ i ∈ S, 0 ≤ i) :
    μ[signs X S | pastField X] =ᵐ[μ] biases H S := by
  let ℱ : Filtration ℕ m₀ := ⟨fun n => observed (past X n),past_mono X,observed_le hx⟩
  have he := ae_all_iff.mpr (finite_projections hx hk hS)
  have h : μ[signs X S | pastField X] =ᵐ[μ] μ[biases H S | pastField X] := by
    filter_upwards [tendsto_ae_condExp (μ:=μ) (ℱ:=ℱ) (signs X S),
      tendsto_ae_condExp (μ:=μ) (ℱ:=ℱ) (biases H S),he] with ω h₁ h₂ he'
    exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall he')) h₂
  rwa [condExp_of_stronglyMeasurable (past_le hx) ((biases_meas hk S).mono hk.1)
    (biases_int hx hk S)] at h

theorem known_sign (X : ℤ → Ω → Bool) (i : ℤ) (hi : i < 0) :
    Measurable[pastField X] (fun ω => (pm (X i ω):ℝ)) := by
  let n := (-i).toNat
  let j : Fin n := ⟨0,by unfold n;omega⟩
  have he : (fun ω => (pm (X i ω):ℝ)) = fun ω => (pm (past X n ω j):ℝ) := by
    funext ω
    simp [j,past,n,sample,max_eq_left (show 0 ≤ -i by omega)]
  rw [he]
  exact (observed_measurable (past X n) (fun w => (pm (w j):ℝ))).mono
    (le_iSup (fun a => observed (past X a)) n) le_rfl

/-- The cut is between −1 and 0. Known sites contribute signs and the
remaining sites contribute their conditional biases. -/
theorem raw_cut (hx : realizes μ X P) (hk : splitMoment μ m X H) (S : Finset ℤ) :
    μ[signs X S | pastField X] =ᵐ[μ] signs X {i ∈ S | i < 0} * biases H {i ∈ S | 0 ≤ i} := by
  let U := {i ∈ S | i < 0}
  let V := {i ∈ S | 0 ≤ i}
  have he : signs X S = signs X U * signs X V := by
    funext ω
    simpa only [U,V,signs,Pi.mul_apply,not_lt] using
      (prod_filter_mul_prod_filter_not (s:=S) (fun i => i < 0) (fun i => (pm (X i ω):ℝ))).symm
  have hm : Measurable[pastField X] (signs X U) :=
    U.measurable_prod fun i hi => known_sign X i (mem_filter.mp hi).2
  have hi := signs_int hx S
  rw [he] at hi ⊢
  exact (condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hi
    (signs_int hx V)).trans (EventuallyEq.rfl.mul (raw_future hx hk
      (show ∀ i ∈ V, 0 ≤ i from fun i hi => (mem_filter.mp hi).2)))

end
end BernoulliComponents
end

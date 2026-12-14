module

public import BernoulliComponents.Patterns
public import BernoulliComponents.Product
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Recurrence from unthresholded amplitudes under division -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {M k : ℕ} {S : Finset ℕ} {α τ Δ t : ℝ}
variable {x : ℕ → Ω → ℝ} {B : Ω → ℝ}

theorem entropy_chord (ht : |t| ≤ 1) :
    1 - Real.binEntropy ((1+t)/2) / Real.log 2 ≤ |t| := by
  have h := Real.strictConcave_binEntropy.concaveOn.2
    (show (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by norm_num)
    (sub_nonneg.mpr ht) (abs_nonneg t) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,Real.binEntropy_two_inv,Real.binEntropy_one,
    show (1-|t|)*(2:ℝ)⁻¹ + |t| * 1=(1+|t|)/2 by ring] at h
  have he : Real.binEntropy ((1+t)/2)=Real.binEntropy ((1+|t|)/2) := by
    rcases le_total 0 t with he|he
    · rw [abs_of_nonneg he]
    rw [abs_of_nonpos he,show (1+-t)/2=1-(1+t)/2 by ring,Real.binEntropy_one_sub]
  rw [he,sub_le_comm,le_div_iff₀ log_two_pos]
  linarith

/-- The entropy deficit itself is a lower bound on mean absolute amplitude. -/
theorem absolute_deficit (H : Ω → ℝ) (hh : Measurable H) (hb : ∀ ω, |H ω| ≤ 1)
    (he : Δ=1-(∫ ω, Real.binEntropy ((1+H ω)/2) ∂μ)/Real.log 2) :
    Δ ≤ ∫ ω, |H ω| ∂μ := by
  have hi := Integrable.of_bound (μ:=μ) hh.aestronglyMeasurable 1
    (.of_forall (fun ω => by rw [Real.norm_eq_abs];exact hb ω))
  have hg : Integrable (fun ω => Real.binEntropy ((1+H ω)/2)) μ := by
    refine Integrable.of_bound ?_ (Real.log 2) ?_
    · exact (Real.binEntropy_continuous.measurable.comp
        ((measurable_const.add hh).div_const 2)).aestronglyMeasurable
    refine .of_forall (fun ω => ?_)
    have h := abs_le.mp (hb ω)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.binEntropy_nonneg (by linarith) (by linarith))]
    exact Real.binEntropy_le_log_two
  rw [he,← integral_div]
  have h := integral_mono ((integrable_const (1:ℝ)).sub (hg.div_const (Real.log 2))) hi.abs
    (fun ω => entropy_chord (hb ω))
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const (1:ℝ)) (hg.div_const (Real.log 2))] at h
  simpa using h

theorem bounded_real {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ ω, f ω ∈ Set.Icc 0 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1];exact (hb ω).2)

omit [IsProbabilityMeasure μ] in
/-- A weighted pair-count inequality. For clock applications B is M times
the indicator of J divisible by M. No independence of the visits is needed. -/
theorem weighted_visits (hB : Integrable B μ) (h₀ : ∀ ω, 0 ≤ B ω) (h₁ : ∫ ω, B ω ∂μ=1)
    (hx : ∀ i, Measurable (x i)) (hb : ∀ i ω, x i ω ∈ Set.Icc 0 1)
    (ha : ∀ i ∈ S, α ≤ ∫ ω, x i ω*B ω ∂μ)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i < j →
      (∫ ω, x i ω*x j ω*B ω ∂μ) ≤ (M:ℝ)/(j-i:ℕ)*τ) (k : ℕ) :
    k*(S.card*α)-(k:ℝ)*(k+1)/2 ≤ price S M*τ := by
  have hi (i) : Integrable (fun ω => x i ω*B ω) μ :=
    hB.bdd_mul (hx i).aestronglyMeasurable (c:=1) (.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb _ _).1];exact (hb _ _).2)
  have hj (i j) : Integrable (fun ω => x i ω*x j ω*B ω) μ := by
    simp_rw [mul_assoc]
    exact (hi j).bdd_mul (hx i).aestronglyMeasurable (c:=1) (.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb _ _).1];exact (hb _ _).2)
  have hf : Integrable (fun ω => ∑ i ∈ S, x i ω*B ω) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hg (i) : Integrable (fun ω => ∑ j ∈ S with i<j, x i ω*x j ω*B ω) μ :=
    integrable_finsetSum _ (fun j _ => hj i j)
  let c := (k:ℝ)*(k+1)/2
  have hh (ω) : k*(∑ i ∈ S, x i ω*B ω)-c*B ω ≤
      ∑ i ∈ S, ∑ j ∈ S with i<j, x i ω*x j ω*B ω := by
    have h := mul_le_mul_of_nonneg_right (fractional (fun i => x i ω) (fun i => hb i ω) S k) (h₀ ω)
    simpa only [pairs,sub_mul,mul_assoc,sum_mul,c] using h
  have h := integral_mono ((hf.const_mul (k:ℝ)).sub (hB.const_mul c))
    (integrable_finsetSum S fun i _ => hg i) hh
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hf.const_mul _) (hB.const_mul _),integral_const_mul,integral_const_mul,
    h₁,mul_one,integral_finsetSum S (fun i _ => hi i),integral_finsetSum S (fun i _ => hg i)] at h
  have ha' := sum_le_sum ha
  rw [sum_const,nsmul_eq_mul] at ha'
  refine (sub_le_sub ?_ le_rfl).trans (h.trans ?_)
  · exact mul_le_mul_of_nonneg_left ha' (by positivity)
  rw [price,pairs,sum_mul]
  apply sum_le_sum
  intro i hii
  rw [integral_finsetSum _ (fun j _ => hj i j),sum_mul]
  exact sum_le_sum fun j hj' => hp i hii j (mem_filter.mp hj').1 (mem_filter.mp hj').2

end
end BernoulliComponents
end

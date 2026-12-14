module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Spectrum

/-! # From squared atoms to four-corner averages -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

open MeasureTheory
open scoped ComplexConjugate
variable {I A : Type} [Fintype I] {w : I → ℝ} {z : I → A → ℂ} {R : I → I → ℝ}

variable {J Ω : Type} [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {v : J → ℝ} {F : I → J → Ω → ℝ}
  {mA : MeasurableSpace A} [MeasurableSingletonClass A] {σ : Measure A}

theorem four_corners (w : I → ℝ) (v : J → ℝ) (F : I → J → Ω → ℝ) (ω : Ω) :
    rectangle w v F ω =
      ∑ a, ∑ b, ∑ j, ∑ l, w a*w b*v j*v l*(F a j ω*F a l ω*F b j ω*F b l ω) := by
  simp only [rectangle,Fintype.sum_prod_type,rowDot,pow_two,sum_mul,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl
    fun j _ => sum_congr rfl fun l _ => ?_
  ring

omit [Fintype I] in
theorem row_mem (v : J → ℝ) (hF : ∀ i j, Measurable (F i j))
    (hb : ∀ i j ω, |F i j ω| ≤ 1) (u : I × I) :
    MemLp (rowDot v F u) 2 μ := by
  refine memLp_finsetSum _ (fun j _ => ?_)
  apply MemLp.const_mul
  apply memLp_of_bounded (a:=-1) (b:=1)
  · refine .of_forall (fun ω => abs_le.mp ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb _ _ _)).trans (hb _ _ _)
  exact ((hF _ _).mul (hF _ _)).aestronglyMeasurable

theorem variance_bound {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, f ω ∂μ)^2 ≤ ∫ ω, f ω^2 ∂μ := by
  let a := ∫ ω, f ω ∂μ
  have hi : Integrable (fun ω => f ω^2) μ := by
    simp_rw [pow_two]
    exact hf.integrable_mul hf
  have hj := (hf.integrable (by norm_num)).const_mul (2*a)
  have h : 0 ≤ ∫ ω, f ω^2-2*a*f ω+a^2 ∂μ :=
    integral_nonneg (fun ω => by dsimp;nlinarith [sq_nonneg (f ω-a)])
  have hr : Integrable (fun ω => f ω^2-2*a*f ω) μ := hi.sub hj
  rw [integral_add hr (integrable_const _),integral_sub hi hj,integral_const_mul,integral_const] at h
  simp only [probReal_univ,one_smul,a] at h
  linarith

/-- Averaging the two rows in a common column, then squaring and integrating,
dominates the squared component correlation. -/
theorem energy_le_rectangle (hw : law w) (hv : law v) (hF : ∀ i j, Measurable (F i j))
    (hb : ∀ i j ω, |F i j ω| ≤ 1)
    (hc : ∀ i l j, (∫ ω, F i j ω*F l j ω ∂μ) = R i l) :
    energy w R ≤ ∫ ω, rectangle w v F ω ∂μ := by
  have hi (u : I × I) : Integrable (fun ω => w u.1*w u.2 * rowDot v F u ω^2) μ := by
    have h := row_mem (μ:=μ) v hF hb u
    simp_rw [pow_two]
    exact (h.integrable_mul h).const_mul _
  have hj (i l : I) (j : J) : Integrable (fun ω => v j*(F i j ω*F l j ω)) μ := by
    apply Integrable.const_mul
    exact Integrable.of_bound ((hF _ _).mul (hF _ _)).aestronglyMeasurable 1
      (.of_forall (fun ω => by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hb _ _ _)).trans (hb _ _ _)))
  unfold energy
  unfold rectangle
  rw [integral_finsetSum _ (fun u _ => hi u)]
  apply sum_le_sum
  intro u _
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw.1 _) (hw.1 _))
  apply le_trans _ (variance_bound (row_mem v hF hb u))
  unfold rowDot
  rw [integral_finsetSum _ (fun j _ => hj _ _ j)]
  simp_rw [integral_const_mul,hc,← sum_mul,hv.2,one_mul]
  exact le_rfl

/-- The rectangle sees the sum of all squared atomic masses of a component.
Rows and columns may use different laws, at any finite scale. -/
theorem spectral_rectangle (hs : spectral σ z R) (hw : law w) (hv : law v)
    (hF : ∀ i j, Measurable (F i j)) (hb : ∀ i j ω, |F i j ω| ≤ 1)
    (hc : ∀ i l j, (∫ ω, F i j ω*F l j ω ∂μ) = R i l) :
    Summable (fun x => (σ.real {x})^2) ∧
    ∑' x, (σ.real {x})^2 ≤ ∫ ω, rectangle w v F ω ∂μ := by
  have h := summable_of_sum_le (fun _ => sq_nonneg _) (all_atoms hs hw)
  exact ⟨h,(h.tsum_le_of_sum_le (all_atoms hs hw)).trans (energy_le_rectangle hw hv hF hb hc)⟩

end
end BernoulliComponents
end

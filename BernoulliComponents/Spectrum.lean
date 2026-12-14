module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Product

/-! # A spectral lower bound retaining all atoms -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

open MeasureTheory
open scoped ComplexConjugate
variable {I A : Type} [Fintype I] {w : I → ℝ} {z : I → A → ℂ} {R : I → I → ℝ}

theorem peak_expansion (w : I → ℝ) (z : I → A → ℂ) (x y : A) :
    peak w z x y = ∑ u : I × I, ((((w u.1 * w u.2:ℝ):ℂ) *
      crossPhase z u.swap x) * crossPhase z u y).re := by
  apply Complex.ofReal_injective
  have he : (peak w z x y:ℂ) =
      ∑ u : I × I, (((w u.1*w u.2:ℝ):ℂ)*crossPhase z u.swap x)*crossPhase z u y := by
    unfold peak crossPhase
    rw [← Complex.mul_conj,map_sum,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply,Prod.swap_prod_mk,Complex.ofReal_mul]
    ring
  have h := congrArg Complex.re he
  rw [Complex.ofReal_re,Complex.re_sum] at h
  exact congrArg Complex.ofReal h

theorem peak_same (hw : law w) (hz : ∀ i x, ‖z i x‖=1) (x : A) : peak w z x x=1 := by
  have h (i : I) : conj (z i x)*z i x=1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz]
    norm_num
  simp [peak,h,← Complex.ofReal_sum,hw.2]

variable {mA : MeasurableSpace A} {σ : Measure A} [IsFiniteMeasure σ]

omit [IsFiniteMeasure σ] in
theorem phase_average (hs : spectral σ z R) (a : I × I → ℂ) :
    Integrable (fun y => ∑ u : I × I, (a u*crossPhase z u y).re) σ ∧
    (∫ y, ∑ u : I × I, (a u*crossPhase z u y).re ∂σ) =
      ∑ u : I × I, (a u*(R u.1 u.2:ℂ)).re := by
  have hi (u : I × I) : Integrable (fun y => (a u*crossPhase z u y).re) σ :=
    ((hs.2.1 u).const_mul (a u)).re
  refine ⟨integrable_finsetSum _ (fun u _ => hi u),?_⟩
  rw [integral_finsetSum _ (fun u _ => hi u)]
  apply sum_congr rfl
  intro u _
  have h := integral_re ((hs.2.1 u).const_mul (a u))
  rw [integral_const_mul,hs.2.2] at h
  exact h

omit [IsFiniteMeasure σ] in
theorem peak_average (hs : spectral σ z R) (w : I → ℝ) (x : A) :
    Integrable (peak w z x) σ ∧
    (∫ y, peak w z x y ∂σ) =
      ∑ u : I × I, ((((w u.1*w u.2*R u.1 u.2:ℝ):ℂ))*crossPhase z u x).re := by
  have h := phase_average hs (fun u => ((w u.1*w u.2:ℝ):ℂ)*crossPhase z u.swap x)
  have he := funext (peak_expansion w z x)
  rw [he]
  refine ⟨h.1,h.2.trans ?_⟩
  apply sum_congr rfl
  intro u _
  have hh : crossPhase z u.swap x = conj (crossPhase z u x) := by
    simp [crossPhase,mul_comm]
  rw [hh]
  simp [Complex.mul_re]
  ring

omit [IsFiniteMeasure σ] in
theorem spectral_identity (hs : spectral σ z R) (w : I → ℝ) :
    Integrable (fun x => ∫ y, peak w z x y ∂σ) σ ∧
    (∫ x, ∫ y, peak w z x y ∂σ ∂σ) = energy w R := by
  simp_rw [(peak_average hs w _).2]
  have h := phase_average hs (fun u => ((w u.1*w u.2*R u.1 u.2:ℝ):ℂ))
  refine ⟨h.1,h.2.trans ?_⟩
  apply sum_congr rfl
  intro u _
  rw [← Complex.ofReal_mul,Complex.ofReal_re]
  ring

omit [IsFiniteMeasure σ] in
/-- The averaged squared correlations dominate the sum of squared atom
masses over every finite set of frequencies, without a limiting argument. -/
theorem all_atoms [MeasurableSingletonClass A] (hs : spectral σ z R) (hw : law w)
    (E : Finset A) : ∑ x ∈ E, (σ.real {x})^2 ≤ energy w R := by
  obtain ⟨hi,he⟩ := spectral_identity hs w
  rw [← he]
  apply le_trans _ (setIntegral_le_integral (s:=(E:Set A)) hi
    (.of_forall (fun _ => integral_nonneg (fun _ => Complex.normSq_nonneg _))))
  rw [setIntegral_finset E hi.integrableOn]
  apply sum_le_sum
  intro x _
  rw [smul_eq_mul,pow_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hg := (peak_average hs w x).1
  apply le_trans _ (setIntegral_le_integral (s:=(({x}:Finset A):Set A)) hg
    (.of_forall (fun _ => Complex.normSq_nonneg _)))
  rw [setIntegral_finset {x} hg.integrableOn]
  simp [peak_same hw hs.1]

end
end BernoulliComponents
end

module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Recurrence

/-! # A lag-independent lower bound with a smaller configuration -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {S : Finset ℕ} {M r : ℕ} {Δ α τ : ℝ}
variable {x B : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem one_difference (hd : divisionData μ x B α τ) (hs : admissible S M)
    (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (h : i<j) :
    (∫ ω, x i ω*x j ω*B M ω ∂μ) ≤ (M:ℝ)/(j-i:ℕ)*τ := by
  obtain ⟨hm,hb,hB,hdiv,_,he⟩ := hd
  have hp := Nat.sub_pos_of_lt h
  obtain ⟨hd₁,hd₂⟩ := hs.2 i hi j hj h
  have ht := he _ _ hp hd₁
  rw [Nat.add_sub_of_le h.le] at ht
  have hb' (a) (ω) : ‖x a ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb _ _).1];exact (hb _ _).2
  have hi' : Integrable (fun ω => x i ω*x j ω*B (j-i) ω) μ := by
    simp_rw [mul_assoc]
    exact ((hB _ hp).1.bdd_mul (hm j).aestronglyMeasurable
      (.of_forall (hb' j))).bdd_mul (hm i).aestronglyMeasurable (.of_forall (hb' i))
  rw [← ht,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi'.const_mul _) ?_
  · exact .of_forall (fun ω => mul_nonneg (mul_nonneg (hb _ _).1 (hb _ _).1) ((hB _ hs.1).2.1 _))
  apply Eventually.of_forall
  intro ω
  dsimp
  rw [mul_left_comm ((M:ℝ)/(j-i:ℕ))]
  exact mul_le_mul_of_nonneg_left (hdiv _ _ hs.1 hp hd₂ ω) (mul_nonneg (hb _ _).1 (hb _ _).1)

omit [IsProbabilityMeasure μ] in
/-- Threshold-free recurrence with all integer tangents and exact pair prices. -/
theorem quantitative (hd : divisionData μ x B α τ) (hs : admissible S M)
    (hα : Δ ≤ α) (m : ℕ) :
    m*(S.card*Δ)-(m:ℝ)*(m+1)/2 ≤ price S M*τ := by
  obtain ⟨hB,h₀,h₁⟩ := hd.2.2.1 _ hs.1
  exact weighted_visits hB h₀ h₁ hd.1 hd.2.1
    (fun i _ => hα.trans_eq (hd.2.2.2.2.1 _ i hs.1).symm) (one_difference hd hs) m

omit [IsProbabilityMeasure μ] in
/-- Any k with k Δ strictly greater than one suffices. -/
theorem strict_bound (hd : divisionData μ x B α τ) (hs : admissible S M)
    (hα : Δ ≤ α) (hk : 1 < S.card*Δ) :
    0 < (S.card*Δ-1)/price S M ∧ (S.card*Δ-1)/price S M ≤ τ := by
  have h := quantitative hd hs hα 1
  norm_num at h
  have hp : 0 < price S M := lt_of_le_of_ne (price_nonneg _ _) (by
    intro he
    rw [← he,zero_mul] at h
    linarith)
  exact ⟨div_pos (by linarith) hp,(div_le_iff₀ hp).mpr (by linarith)⟩

/-- A positive floor depending only on the entropy deficit, uniform over
all lags, spaces, and division models on the given sample type. -/
theorem uniform_floor (hΔ : 0 < Δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (μ : Measure Ω) (x B : ℕ → Ω → ℝ) (α τ : ℝ),
      divisionData μ x B α τ → Δ ≤ α → ε ≤ τ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/Δ)
  obtain ⟨S,hS,hs⟩ := patterns k
  have hh : 1 < S.card*Δ := hS ▸ (div_lt_iff₀ hΔ).mp hk
  refine ⟨(S.card*Δ-1)/(price S (modulus S)+1),div_pos (by linarith)
    (by linarith [price_nonneg S (modulus S)]),?_⟩
  intro μ x B α τ hd ha
  have hv := strict_bound hd hs ha hh
  have hp := price_nonneg S (modulus S)
  have hp' : 0 < price S (modulus S) := by
    rcases hp.eq_or_lt with e|e
    · rw [← e,div_zero] at hv
      exact (lt_irrefl _ hv.1).elim
    exact e
  exact (div_le_div_of_nonneg_left (by linarith) hp' (by linarith)).trans hv.2

end
end BernoulliComponents
end

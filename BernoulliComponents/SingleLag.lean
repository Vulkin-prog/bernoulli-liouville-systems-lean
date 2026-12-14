module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Uniform

/-! # Uniform finite-past tests under explicit structural and division inputs -/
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

/-- A fixed advantage works for every lag and every gap. The required
length of past may depend on both. The kernel, entropy and arithmetic
inputs are explicit assumptions. -/
theorem uniform_prediction {Δ : ℝ} (hp : stationary P) (hx : realizes μ X P)
    (hk : splitMoment μ m X H) (hl : lagInputs μ H Δ) (hd : 0 < Δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r k : ℕ) (hr : 0 < r),
      ∀ᶠ n in atTop, 1/2+ε < success P (pairRule hr) k n := by
  obtain ⟨ε,hε,he⟩ := uniform_floor (m₀:=m₀) hd
  refine ⟨min ε Δ/4,div_pos (lt_min hε hd) (by norm_num),?_⟩
  intro r k hr
  obtain ⟨B,hB⟩ := hl.2 r k hr
  have h₁ := absolute_deficit (H k) ((hk.2.1 k).mono (hk.1.trans (past_le hx)) le_rfl)
    (hk.2.2.1 k) (hl.1 k)
  have h₂ := he _ _ _ _ _ hB h₁
  apply (pair_limit hp hx hk hr k).eventually
  apply lt_mem_nhds
  split
  · linarith [min_le_left ε Δ]
  linarith [min_le_right ε Δ]

end
end BernoulliComponents
end

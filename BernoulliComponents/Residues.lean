module

public import BernoulliComponents.Clock

/-! # Independence by division and a scalar discrepancy test -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {c : ℕ → ℕ → ℝ} {α : ℝ} {g : ℕ → Ω → ℝ} {f : ℕ → ℕ → Ω → ℝ}

/-- The only constraints on the normalized conditional means under
nonunit dilation are conservation of the total and division of a common
factor. All unit classes are tested against the class of 1. -/
theorem residue_induction
    (ht : ∀ q, 0 < q → (∑ a ∈ range q, c q a)=q*α)
    (hd : ∀ q a d, 0 < q → 0 < d → d ∣ q → d ∣ a → c q a=c (q/d) (a/d))
    (hu : ∀ q a, 0 < q → a.Coprime q → c q a=c q 1) (q a : ℕ) (hq : 0 < q) :
    c q a=α := by
  induction q using Nat.strong_induction_on generalizing a with
  | ind q ih =>
    have he (x) : c q x - α = if x.Coprime q then c q 1-α else 0 := by
      by_cases hx : x.Coprime q
      · simp [hx,hu _ _ hq hx]
      have hg := Nat.gcd_dvd_right x q
      have hp : 0 < x.gcd q := Nat.gcd_pos_of_pos_right _ hq
      have hn : 1 < x.gcd q := by
        rw [Nat.coprime_iff_gcd_eq_one] at hx
        omega
      rw [ite_eq_right hx,hd _ _ _ hq hp hg (Nat.gcd_dvd_left _ _)]
      exact sub_eq_zero.mpr (ih _ (Nat.div_lt_self hq hn) _
        (Nat.div_pos (Nat.le_of_dvd hq hg) hp))
    have hn : ∃ x ∈ range q, x.Coprime q := by
      by_cases h : q=1
      · exact ⟨0,mem_range.mpr hq,by simp [h]⟩
      exact ⟨1,mem_range.mpr (by omega),Nat.coprime_one_left _⟩
    have hn' : (0:ℝ) < #{x ∈ range q | x.Coprime q} := by
      obtain ⟨x,hx,hc⟩ := hn
      exact_mod_cast (card_pos.mpr (show {x ∈ range q | x.Coprime q}.Nonempty from
        ⟨x,mem_filter.mpr ⟨hx,hc⟩⟩))
    have ht' : (∑ x ∈ range q, (c q x - α))=0 := by
      rw [sum_sub_distrib,ht _ hq]
      simp [nsmul_eq_mul]
    rw [sum_congr (s₂:=range q) rfl (fun x _ => he x)] at ht'
    rw [← sum_filter,sum_const,nsmul_eq_mul] at ht'
    have hh := (mul_eq_zero.mp ht').resolve_left hn'.ne'
    exact sub_eq_zero.mp (by rw [he,hh,ite_self])

omit [IsProbabilityMeasure μ] in
/-- Independence of every finite residue from any bounded mark satisfying
the division moment identities against a Haar clock. Here f q a is the
mark times q times the indicator of class a and g p the centered indicator
of divisibility by p. -/
theorem clock_independent
    (ht : ∀ q, 0 < q → (∑ a ∈ range q, c q a)=q*α)
    (hd : ∀ q a d, 0 < q → 0 < d → d ∣ q → d ∣ a → c q a=c (q/d) (a/d))
    (hf : ∀ q a, MemLp (f q a) 2 μ)
    (hg : ∀ p, Nat.Prime p → MemLp (g p) 2 μ)
    (hv : ∀ p, Nat.Prime p → ∀ l, Nat.Prime l →
      (∫ ω, g p ω*g l ω ∂μ) ≤ if p=l then 1/(p:ℝ) else 0)
    (hm : ∀ q a, 0 < q → a.Coprime q → ∀ p, Nat.Prime p → p ≡ a [MOD q] →
      (∫ ω, f q a ω*g p ω ∂μ)=(c q 1-c q a)*(1/(p:ℝ)))
    (q a : ℕ) (hq : 0 < q) : c q a=α := by
  apply residue_induction ht hd _ q a hq
  intro r b hr hb
  let _ : NeZero r := ⟨hr.ne'⟩
  exact (sub_eq_zero.mp (zero_discrepancy hb (hf r b) hg hv (hm _ _ hr hb))).symm

end
end BernoulliComponents
end

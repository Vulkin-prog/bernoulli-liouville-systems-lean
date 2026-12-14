module

public import BernoulliComponents.Product

/-! # Why only two words can be ambiguous in the periodic example -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
@[expose] public section

variable {r n k t m : ℕ} {a b d : ℝ}

theorem global_flip (x y : ℕ → Bool) (n : ℕ)
    (h : ∀ i < n, (x i ^^ x (i+1)) = (y i ^^ y (i+1))) :
    ∃ c : Bool, ∀ i ≤ n, y i = (x i ^^ c) := by
  refine ⟨x 0 ^^ y 0,?_⟩
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have he := h i hi
    rw [ih (by omega)] at he
    have ht : ∀ a b c f : Bool, (a ^^ b) = ((a ^^ c) ^^ f) → f=(b ^^ c) := by decide
    exact ht _ _ _ _ he

/-- Local compatibility of two different phase hypotheses for the cyclic
template +,+,−,random forces opposite phases and a global negation. -/
theorem phase_test :
    ∀ j k : Fin 4, ∀ c : Bool, j ≠ k →
      (∀ i : Fin 4, (j.val+i.val)%4 ≠ 3 → (k.val+i.val)%4 ≠ 3 →
        decide ((k.val+i.val)%4=2) = (decide ((j.val+i.val)%4=2) ^^ c)) →
      (j.val+2)%4=k.val ∧ c=true := by decide

/-- For an adjacent-product past of length at least three, ambiguity of
the phase forces every random input site in the past to be negative. -/
theorem ambiguous (x y : ℕ → Bool) (j k : Fin 4) (hn : 3 ≤ n) (hd : j ≠ k)
    (hx : ∀ i ≤ n, (j.val+i)%4 ≠ 3 → x i=decide ((j.val+i)%4=2))
    (hy : ∀ i ≤ n, (k.val+i)%4 ≠ 3 → y i=decide ((k.val+i)%4=2))
    (he : ∀ i < n, (x i ^^ x (i+1)) = (y i ^^ y (i+1))) :
    (j.val+2)%4=k.val ∧ ∀ i ≤ n, x i=decide (2 ≤ (j.val+i)%4) := by
  obtain ⟨c,hc⟩ := global_flip x y n he
  have hp : (j.val+2)%4=k.val ∧ c=true := by
    apply phase_test j k c hd
    intro a h₁ h₂
    have ha : a.val ≤ n := by omega
    rw [← hx _ ha h₁,← hy _ ha h₂,hc _ ha]
  refine ⟨hp.1,?_⟩
  intro i hi
  by_cases h : (j.val+i)%4=3
  · have hh : (k.val+i)%4=1 := by omega
    have hv := hy i hi (by omega)
    rw [hc _ hi,hp.2,hh] at hv
    simpa [h] using hv
  rw [hx i hi h]
  congr 1
  exact propext (by omega)

/-- Cancellation within a two-phase ambiguous word loses the smaller of
the absolute signed masses when the optimal signs disagree. -/
theorem overlap_cost (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (|a|+|-b|-|a-b|)/2=min a b := by
  rw [abs_of_nonneg ha,abs_neg,abs_of_nonneg hb]
  rcases le_total a b with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

end
end BernoulliComponents
end

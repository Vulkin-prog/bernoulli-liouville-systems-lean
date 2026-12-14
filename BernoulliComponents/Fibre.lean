module

public import BernoulliComponents.BasisData

/-! # Finite laws, flat lower bounds and uniform fibres -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {F : C → A} {tag : C → B} {p T : C → ℝ} {a : ℝ}

theorem image_average (F : C → A) (p : C → ℝ) (g : A → ℝ) :
    ∑ y, imageLaw F p y*g y = ∑ x, p x*g (F x) := by
  simp only [imageLaw,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul]

theorem image_law (F : C → A) (hp : law p) : law (imageLaw F p) := by
  constructor
  · intro y
    apply sum_nonneg
    intro x _
    split <;> simp [hp.1]
  simpa [hp.2] using image_average F p (fun _ => 1)

/-- The unique representative with a specified tag is a lossless inverse. -/
theorem fibre_sum (hb : uniformFibres F tag) (g : C → ℝ) (y : A) :
    imageLaw F g y =
      ∑ b, g ((Equiv.ofBijective (fun x => (F x,tag x)) hb).symm (y,b)) := by
  let e := Equiv.ofBijective (fun x => (F x,tag x)) hb
  have he (v : A × B) : F (e.symm v) = v.1 := congrArg Prod.fst (e.apply_symm_apply v)
  unfold imageLaw
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  simp only [he]
  rw [sum_eq_single y]
  · simp [e]
  · intro z _ hzy
    simp [hzy]
  simp

/-- A fair input has a fair image, in the stronger form of lower domination. -/
theorem image_covers [Nonempty B] (hb : uniformFibres F tag) (hp : covers p a) :
    covers (imageLaw F p) a := by
  let e := Equiv.ofBijective (fun x => (F x,tag x)) hb
  intro y
  have hc : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [fibre_sum hb,mul_sum,mul_sum]
  have hi := sum_le_sum (s:=univ) (fun b _ => hp (e.symm (y,b)))
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul] at hi
  simpa only [e,mul_assoc,mul_left_comm,mul_comm] using hi

end
end BernoulliComponents
end

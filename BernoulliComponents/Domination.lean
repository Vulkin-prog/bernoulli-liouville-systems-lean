module

public import BernoulliComponents.Fibre

/-! # Pulling a flat lower bound through a finite observation -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
@[expose] public section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {F : C → A} {tag : C → B} {p T : C → ℝ} {a b d V : ℝ}

variable [Nonempty B]

theorem minorant (hb : uniformFibres F tag) (hT : ∀ x, 0 ≤ T x) (t : ℝ) :
    ∃ g : A → ℝ, (∀ y, 0 ≤ g y) ∧ (∀ x, g (F x) ≤ T x) ∧
      (∑ y, (t-g y)^2) ≤ ∑ x, (t-T x)^2 := by
  let e := Equiv.ofBijective (fun x => (F x,tag x)) hb
  have he (y) := exists_min_image (univ : Finset B) (fun b => T (e.symm (y,b))) univ_nonempty
  choose v hv hf using he
  refine ⟨fun y => T (e.symm (y,v y)),fun _ => hT _,?_,?_⟩
  · intro x
    have hh := hf (F x) (tag x) (mem_univ _)
    change T _ ≤ T (e.symm (e x)) at hh
    rwa [e.symm_apply_apply] at hh
  rw [← Equiv.sum_comp e.symm (fun x => (t-T x)^2),Fintype.sum_prod_type]
  exact sum_le_sum fun y _ => single_le_sum (f:=fun b => (t-T (e.symm (y,b)))^2)
    (fun _ _ => sq_nonneg _) (hv y)

theorem charge (hp : law p) (hc : covers (imageLaw F p) a)
    (g : A → ℝ) (hg : ∀ y, 0 ≤ g y) (hu : ∀ x, g (F x) ≤ T x) :
    a * (∑ y, g y) ≤ (Fintype.card A:ℝ) * (∑ x, p x*T x) := by
  have hh : ∑ y, imageLaw F p y*g y ≤ ∑ x, p x*T x := by
    rw [image_average]
    exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hu x) (hp.1 x))
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc y) (hg y)

/-- One lower bound on the output gives a quantitative constraint on each
nonnegative input statistic, using its variance under the uniform law. -/
theorem fibre_estimate [Nonempty A] (hb : uniformFibres F tag) (hp : law p)
    (hc : covers (imageLaw F p) a) (hT : ∀ x, 0 ≤ T x)
    {t : ℝ} (ht : 0 < t) (hd : d ≤ a)
    (he : ∑ x, p x*T x=t*d)
    (hv : ∑ x, (t-T x)^2=(Fintype.card C:ℝ)*t*V) :
    t*(a-d)^2 ≤ a^2*(Fintype.card B:ℝ)*V := by
  obtain ⟨g,hg,hu,hl⟩ := minorant hb hT t
  have hn := charge hp hc g hg hu
  rw [he] at hn
  have ha : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h₁ : (Fintype.card A:ℝ)*t*(a-d) ≤ a*∑ y, (t-g y) := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    linarith
  have h₂ := pow_le_pow_left₀ (mul_nonneg (mul_pos ha ht).le (sub_nonneg.mpr hd)) h₁ 2
  rw [mul_pow a] at h₂
  have h₃ := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun y => t-g y)
  rw [card_univ] at h₃
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left
    (h₃.trans (mul_le_mul_of_nonneg_left hl ha.le)) (sq_nonneg _))
  rw [hv,Fintype.card_congr (Equiv.ofBijective _ hb),Fintype.card_prod,Nat.cast_mul] at h₄
  apply (mul_le_mul_iff_right₀ (show 0 < (Fintype.card A:ℝ)^2*t by positivity)).mp
  convert h₄ using 1 <;> ring

end
end BernoulliComponents
end

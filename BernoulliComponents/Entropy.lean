module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Mass

/-! # A finite entropy sandwich valid at zero atoms -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {F : C → A} {tag : C → B} {p T : C → ℝ} {a b d V : ℝ}

theorem probability_le (hp : law p) (x : C) : p x ≤ 1 := by
  rw [← hp.2]
  exact single_le_sum (f:=p) (fun y _ => hp.1 y) (mem_univ x)

theorem entropy_nonneg (hp : law p) : 0 ≤ entropy p :=
  sum_nonneg fun x _ => Real.negMulLog_nonneg (hp.1 x) (probability_le hp x)

theorem below_tangent (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < a → 0 < b) :
    Real.negMulLog a ≤ -a*Real.log b + (b-a) := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    simpa
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hh h) h)) h.le
  rw [Real.log_div (hh h).ne' h.ne',mul_sub a _ 1,mul_div_cancel₀ _ h.ne'] at he
  rw [Real.negMulLog_def]
  linarith

theorem entropy_le_cross {q : C → ℝ} (hp : law p) (hq : law q)
    (hs : ∀ x, 0 < p x → 0 < q x) :
    entropy p ≤ ∑ x, -p x*Real.log (q x) := by
  have he := sum_le_sum (s:=univ) (fun x _ => below_tangent (hp.1 x) (hq.1 x) (hs x))
  rw [sum_add_distrib,sum_sub_distrib,hp.2,hq.2,sub_self,add_zero] at he
  exact he

theorem entropy_le_log [Nonempty C] (hp : law p) : entropy p ≤ Real.log (Fintype.card C) := by
  have hc : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hq : law (fun _ : C => (Fintype.card C:ℝ)⁻¹) :=
    ⟨fun _ => by positivity,by simp [nsmul_eq_mul,hc.ne']⟩
  apply (entropy_le_cross hp hq (fun _ _ => by positivity)).trans_eq
  rw [← sum_mul,sum_neg_distrib,hp.2,Real.log_inv]
  ring

omit [Fintype A] in
theorem entry_le (F : C → A) (hp : law p) (x : C) :
    p x ≤ imageLaw F p (F x) := by
  have hn (y : C) (_ : y ∈ univ) : (0:ℝ) ≤ if F y=F x then p y else 0 := by
    split <;> simp [hp.1]
  simpa [imageLaw] using single_le_sum hn (mem_univ x)

theorem image_entropy (F : C → A) (p : C → ℝ) :
    entropy (imageLaw F p) = ∑ x, -p x*Real.log (imageLaw F p (F x)) := by
  have hh := image_average F p (fun y => -Real.log (imageLaw F p y))
  simpa only [entropy,Real.negMulLog_def,neg_mul,mul_neg] using hh

/-- A deterministic observation never increases entropy. -/
theorem entropy_observe (F : C → A) (hp : law p) :
    entropy (imageLaw F p) ≤ entropy p := by
  rw [image_entropy]
  apply sum_le_sum
  intro x _
  rw [Real.negMulLog_def]
  rcases (hp.1 x).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonpos_left (Real.log_le_log h (entry_le F hp x)) (by linarith)

theorem independent_product (hb : uniformFibres F tag) {q : A → ℝ} {w : B → ℝ}
    (hq : law q) (hw : law w) : law (fun x => q (F x)*w (tag x)) := by
  refine ⟨fun x => mul_nonneg (hq.1 _) (hw.1 _),?_⟩
  let e := Equiv.ofBijective (fun x => (F x,tag x)) hb
  have hh := Equiv.sum_comp e (fun v => q v.1*w v.2)
  rw [Fintype.sum_prod_type] at hh
  change (∑ i, q (e i).1*w (e i).2) = 1
  simpa only [← mul_sum,hw.2,mul_one,hq.2] using hh

/-- Entropy is subadditive under a lossless pair of observations. -/
theorem entropy_pair (hb : uniformFibres F tag) (hp : law p) :
    entropy p ≤ entropy (imageLaw F p) + entropy (imageLaw tag p) := by
  have hv := independent_product hb (image_law F hp) (image_law tag hp)
  have he (x) (hx : 0 < p x) : 0 < imageLaw F p (F x)*imageLaw tag p (tag x) :=
    mul_pos (hx.trans_le (entry_le F hp _)) (hx.trans_le (entry_le tag hp _))
  apply (entropy_le_cross hp hv he).trans_eq
  rw [image_entropy,image_entropy,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases (hp.1 x).eq_or_lt with h|h
  · simp [← h]
  rw [Real.log_mul (h.trans_le (entry_le F hp x)).ne' (h.trans_le (entry_le tag hp x)).ne',mul_add]

end
end BernoulliComponents
end

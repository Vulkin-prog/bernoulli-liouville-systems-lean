module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Pinsker

/-! # Loss of information from merging pasts -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {p q : B × C → ℝ} {F : B → A} {Y : C → ℝ}

theorem row_sum (p : B × C → ℝ) (b : B) : marginal p b = ∑ c, p (b,c) := by
  unfold marginal imageLaw
  rw [Fintype.sum_prod_type,sum_eq_single b]
  · simp
  · intro x _ h
    simp [h]
  simp

theorem coarse_marginal (F : B → A) (p : B × C → ℝ) :
    marginal (merge F p) = imageLaw F (marginal p) := by
  unfold marginal merge
  rw [image_image,image_image]
  rfl

theorem zero_row (hp : law p) {b : B} (h : marginal p b=0) (c : C) : p (b,c)=0 := by
  have he : p (b,c) ≤ marginal p b := entry_le Prod.fst hp (b,c)
  exact le_antisymm (he.trans h.le) (hp.1 _)

theorem sum_ratio (p : B × C → ℝ) (F : B → A) (g : A → ℝ)
    (hz : ∀ a, marginal (merge F p) a = 0 → g a=0) :
    (∑ b, marginal p b/marginal (merge F p) (F b) * g (F b)) = ∑ a, g a := by
  have h := image_average F (marginal p) (fun a => g a/marginal (merge F p) a)
  rw [← coarse_marginal] at h
  calc
    _ = ∑ b, marginal p b * (g (F b)/marginal (merge F p) (F b)) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [← h]
      apply sum_congr rfl
      intro a _
      by_cases ha : marginal (merge F p) a=0
      · simp [ha,hz a ha]
      rw [mul_div_cancel₀ _ ha]

theorem fitted_law (hp : law p) (F : B → A) : law (fitted F p) := by
  have hm : law (merge F p) := image_law _ hp
  constructor
  · intro x
    exact mul_nonneg (div_nonneg ((image_law Prod.fst hp).1 _) ((image_law Prod.fst hm).1 _))
      (hm.1 _)
  rw [Fintype.sum_prod_type]
  simp only [fitted,← mul_sum,← row_sum]
  rw [sum_ratio p F (marginal (merge F p)) (fun _ h => h)]
  exact (image_law _ hm).2

theorem fit_absolute (hp : law p) (F : B → A) (x : B × C) (hx : 0 < p x) :
    0 < fitted F p x := by
  have h₁ : 0 < marginal p x.1 := hx.trans_le (entry_le _ hp x)
  have h₂ : 0 < merge F p (F x.1,x.2) := hx.trans_le (entry_le _ hp x)
  have h₃ : 0 < marginal (merge F p) (F x.1) :=
    h₂.trans_le (entry_le Prod.fst (image_law _ hp) (F x.1,x.2))
  exact mul_pos (div_pos h₁ h₃) h₂

theorem cross_term (hp : law p) (F : B → A) (x : B × C) :
    -p x*Real.log (fitted F p x) =
      -p x*Real.log (marginal p x.1) -
      (-p x*Real.log (marginal (merge F p) (F x.1))) +
      (-p x*Real.log (merge F p (F x.1,x.2))) := by
  rcases (hp.1 x).eq_or_lt with h|h
  · simp [← h]
  have h₁ : 0 < marginal p x.1 := h.trans_le (entry_le _ hp x)
  have h₂ : 0 < merge F p (F x.1,x.2) := h.trans_le (entry_le _ hp x)
  have h₃ : 0 < marginal (merge F p) (F x.1) :=
    h₂.trans_le (entry_le Prod.fst (image_law _ hp) (F x.1,x.2))
  rw [fitted,Real.log_mul (div_pos h₁ h₃).ne' h₂.ne',Real.log_div h₁.ne' h₃.ne']
  ring

/-- Conditional mutual information controls the entire probability table. -/
theorem table_pinsker (hp : law p) (F : B → A) :
    (∑ x, |p x-fitted F p x|)^2 ≤ 2*cost F p := by
  apply (pinsker hp (fitted_law hp F) (fit_absolute hp F)).trans_eq
  simp_rw [cross_term hp F]
  rw [sum_add_distrib,sum_sub_distrib]
  have hm := image_entropy (fun x : B × C => (F x.1,x.2)) p
  have h₁ := image_entropy Prod.fst p
  have h₂ := image_entropy (fun x : B × C => F x.1) p
  have hh : marginal (merge F p) = imageLaw (fun x : B × C => F x.1) p := by
    rw [coarse_marginal,marginal,image_image];rfl
  unfold cost
  rw [hh] at *
  unfold merge marginal
  rw [← hm,← h₁,← h₂]
  ring

end
end BernoulliComponents
end

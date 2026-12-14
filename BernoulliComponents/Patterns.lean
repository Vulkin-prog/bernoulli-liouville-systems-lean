module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Residues

/-! # Divisible patterns and fractional pair counting -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

variable {S : Finset ℕ} {M : ℕ}

theorem fit_modulus (S : Finset ℕ) (h : ∀ i ∈ S, ∀ j ∈ S, i < j → j-i ∣ i) :
    admissible S (modulus S) := by
  constructor
  · rw [Nat.pos_iff_ne_zero,modulus,Finset.lcm_ne_zero_iff]
    intro x hx
    exact (Nat.sub_pos_of_lt (mem_filter.mp hx).2).ne'
  intro i hi j hj hij
  exact ⟨h i hi j hj hij,dvd_lcm (b:=(i,j)) (mem_filter.mpr
    ⟨mem_product.mpr ⟨hi,hj⟩,hij⟩)⟩

theorem longer (h : admissible S M) :
    (extendSet S M).card = S.card+1 ∧ admissible (extendSet S M) (modulus (extendSet S M)) := by
  have hm := h.1
  constructor
  · have hn : 0 ∉ S.image (fun i => M+i) := by simp [hm.ne']
    rw [extendSet,card_insert_of_notMem hn,card_image_of_injective _ (add_right_injective M)]
  apply fit_modulus
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl|hi
  · exact dvd_zero _
  rcases mem_insert.mp hj with rfl|hj
  · omega
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  obtain ⟨hi',hm'⟩ := h.2 _ hu _ hv (by omega)
  rw [Nat.add_sub_add_left]
  exact dvd_add hm' hi'

/-- Existence of patterns of arbitrary size, including the empty pattern. -/
theorem patterns (k : ℕ) : ∃ S : Finset ℕ, S.card=k ∧ admissible S (modulus S) := by
  induction k with
  | zero => exact ⟨∅,rfl,fit_modulus _ (by simp)⟩
  | succ k ih =>
    obtain ⟨S,hs,h⟩ := ih
    exact ⟨_,(longer h).1.trans (by rw [hs]),(longer h).2⟩

theorem pairs_insert (f : ℕ → ℕ → ℝ) (ha : ∀ x ∈ S, k < x) :
    pairs (insert k S) f = (∑ j ∈ S, f k j) + pairs S f := by
  have hn : k ∉ S := fun h => (lt_irrefl _ (ha _ h))
  rw [pairs,sum_insert hn,filter_insert,ite_eq_right (lt_irrefl k),
    filter_true_of_mem ha,pairs]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [filter_insert,ite_eq_right (not_lt_of_ge (ha i hi).le)]

/-- The full family of affine lower bounds for the number of pairs holds
for fractional visits in [0,1], without a threshold or randomization. -/
theorem fractional (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 1) (S : Finset ℕ) (m : ℕ) :
    m*(∑ i ∈ S, x i) - (m:ℝ)*(m+1)/2 ≤ pairs S (fun i j => x i*x j) := by
  induction S using Finset.induction_on_min generalizing m with
  | empty => simp [pairs];positivity
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => lt_irrefl _ (ha _ h)
    rw [pairs_insert _ ha,sum_insert hn,← mul_sum]
    cases m with
    | zero =>
      have hh := ih 0
      have hx' := mul_nonneg (hx a).1 (sum_nonneg (s:=S) (fun i _ => (hx i).1))
      norm_num at hh ⊢
      linarith
    | succ m =>
      have h₁ := mul_le_mul_of_nonneg_left (ih m) (hx a).1
      have h₂ := mul_le_mul_of_nonneg_left (ih (m+1)) (sub_nonneg.mpr (hx a).2)
      push_cast at h₂ ⊢
      linarith

theorem price_nonneg (S : Finset ℕ) (M : ℕ) : 0 ≤ price S M := by
  unfold price pairs
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

end
end BernoulliComponents
end

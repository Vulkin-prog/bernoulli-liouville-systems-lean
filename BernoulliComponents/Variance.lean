module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Stationary

/-! # Variance of a word count under the fair law -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

variable {A : Type} [Fintype A]

theorem hit_first (a : A) : ∑ b, (hit a b-1) = 0 := by
  rw [sum_sub_distrib]
  simp [hit]

theorem hit_second (a : A) :
    ∑ b, (hit a b-1)^2 = (Fintype.card A:ℝ)*(Fintype.card A-1:ℝ) := by
  have he (b) : (hit a b-1)^2 =
      (if b=a then (Fintype.card A:ℝ)^2-2*Fintype.card A else 0)+1 := by
    unfold hit
    split <;> ring
  simp only [he,sum_add_distrib]
  simp
  ring

theorem hit_diagonal (a : A) (i : Fin t) :
    ∑ v : Fin t → A, (hit a (v i)-1)^2 =
      (Fintype.card (Fin t → A):ℝ)*(Fintype.card A-1:ℝ) := by
  let e := Equiv.funSplitAt i A
  have he (z) : (e.symm z) i=z.1 := congrArg Prod.fst (e.apply_symm_apply z)
  rw [← Equiv.sum_comp e.symm (fun v => (hit a (v i)-1)^2),Fintype.sum_prod_type,
    Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,sum_comm]
  simp only [he,hit_second,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem hit_orthogonal (a : A) {i j : Fin t} (hne : j ≠ i) :
    ∑ v : Fin t → A, (hit a (v i)-1)*(hit a (v j)-1) = 0 := by
  let e := Equiv.funSplitAt i A
  have he (z) : (e.symm z) i=z.1 := congrArg Prod.fst (e.apply_symm_apply z)
  have he' (z) : (e.symm z) j=z.2 ⟨j,hne⟩ :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply z)) ⟨j,hne⟩
  rw [← Equiv.sum_comp e.symm (fun v => (hit a (v i)-1)*(hit a (v j)-1)),
    Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro u _
  simp only [he,he',← sum_mul,hit_first,zero_mul]

theorem hit_variance (a : A) (t : ℕ) :
    ∑ v : Fin t → A, ((t:ℝ)-∑ i, hit a (v i))^2 =
      (Fintype.card (Fin t → A):ℝ)*t*(Fintype.card A-1:ℝ) := by
  have he (v : Fin t → A) : ((t:ℝ)-∑ i, hit a (v i))^2 =
      ∑ i, ∑ j, (hit a (v i)-1)*(hit a (v j)-1) := by
    rw [← sum_mul_sum,sum_sub_distrib]
    simp
    ring
  simp_rw [he]
  rw [sum_comm]
  have hu (i : Fin t) :
      ∑ v : Fin t → A, ∑ j, (hit a (v i)-1)*(hit a (v j)-1) =
        (Fintype.card (Fin t → A):ℝ)*(Fintype.card A-1:ℝ) := by
    rw [sum_comm,sum_eq_single i]
    · simpa only [sq] using hit_diagonal a i
    · exact fun j _ h => hit_orthogonal a h
    simp
  simp only [hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end BernoulliComponents
end

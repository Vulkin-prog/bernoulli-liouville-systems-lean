module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Variance

/-! # Statistics on disjoint words and the boundary cost -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

theorem statistic_mean {P : Process} (hp : stationary P) (w : Word k) (t r : ℕ) :
    ∑ x, P (t*k+r) x * statistic w t r x = (t:ℝ)*((2:ℝ)^k * P k w) := by
  have he (i) (hi : i+k ≤ t*k+r) :
      ∑ x, P (t*k+r) x * hit w (segment i hi x) = (2:ℝ)^k*P k w := by
    rw [← image_average (segment i hi) _ (hit w),hp.2]
    simp [hit,mul_comm]
  simp only [statistic,mul_sum]
  rw [sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]

theorem statistic_positive (w : Word k) (t r : ℕ) (x : Word (t*k+r)) :
    0 ≤ statistic w t r x := by
  apply sum_nonneg
  intro i _
  unfold hit
  split <;> positivity

/-- Under the fair law the variance factor is exactly 2^k−1, regardless of
the trailing r bits. -/
theorem statistic_variance (w : Word k) (t r : ℕ) :
    ∑ x, ((t:ℝ)-statistic w t r x)^2 =
      (Fintype.card (Word (t*k+r)):ℝ)*t*((2:ℝ)^k-1) := by
  let c : Word (t*k) ≃ (Fin t → Word k) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin t) (Fin k) Bool)
  let e : Word (t*k+r) ≃ (Fin t → Word k) × Word r :=
    (Fin.appendEquiv _ _).symm.trans (Equiv.prodCongr c (Equiv.refl _))
  have he (x : Word (t*k+r)) : statistic w t r x = ∑ i : Fin t, hit w ((e x).1 i) := by
    apply sum_congr rfl
    intro i _
    congr 1
    funext j
    change x ⟨k*i.val+j.val,_⟩=x ⟨j.val+k*i.val,_⟩
    exact congrArg x (Fin.ext (Nat.add_comm _ _))
  simp_rw [he]
  rw [Equiv.sum_comp e (fun y => ((t:ℝ)-∑ i, hit w (y.1 i))^2)]
  rw [Fintype.sum_prod_type,sum_comm,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  simp only [hit_variance,sum_const,card_univ,nsmul_eq_mul,word_card,Nat.cast_pow,Nat.cast_ofNat]
  ring

/-- Quantitative reverse estimate. An output lower bound on words of length
t*k controls every input word of length k. -/
theorem read_back {P : Process} (hp : stationary P) (g : Word r → Bool) (w : Word k)
    (ht : 0 < t) (ha : a ≤ least (output g P) (t*k)) (hw : (2:ℝ)^k * P k w ≤ a) :
    (t:ℝ)*(a-2^k*P k w)^2 ≤ a^2*2^r*(2^k-1) := by
  have hh := fibre_estimate (uniform_sliding g (t*k)) (hp.1 _)
    ((least_iff _ _ _).mp ha) (statistic_positive w t r) (by exact_mod_cast ht : (0:ℝ)<t)
    hw (statistic_mean hp w t r) (statistic_variance w t r)
  simpa only [word_card,Nat.cast_pow,Nat.cast_ofNat] using hh

end
end BernoulliComponents
end

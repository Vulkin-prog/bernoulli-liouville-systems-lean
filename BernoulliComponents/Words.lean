module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Domination

/-! # Sliding rules permutative at the right endpoint -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

theorem word_card (n : ℕ) : Fintype.card (Word n) = 2^n := by simp [Word]

theorem parity_sign (D : Finset (Fin r)) (x : Word r) : pm (parity D x) = ∏ j ∈ D, pm (x j) := by
  have he : (∏ j ∈ D, pm (x j))^2 = 1 := by
    have hh (i) : pm (x i)^2=1 := by unfold pm; split <;> norm_num
    rw [← prod_pow]
    simp [hh]
  have h : (∏ j ∈ D, pm (x j)) = 1 ∨ (∏ j ∈ D, pm (x j)) = -1 := by
    have hv : ((∏ j ∈ D, pm (x j))-1)*((∏ j ∈ D, pm (x j))+1) = 0 := by
      linear_combination he
    rcases mul_eq_zero.mp hv with u|u
    · exact Or.inl (by omega)
    exact Or.inr (by omega)
  unfold parity
  rcases h with h|h <;> rw [h] <;> norm_num [pm]

/-- Every nonempty product of signs is obtained by taking the final
coordinate and multiplying by an arbitrary subset of earlier coordinates. -/
theorem sliding_product (D : Finset (Fin r)) (x : Word (n+r)) (i : Fin n) :
    pm (sliding (parity D) n x i) =
      pm (x ⟨i.val+r,Nat.add_lt_add_right i.isLt r⟩) * ∏ j ∈ D, pm (x ⟨i.val+j.val,Nat.add_lt_add i.isLt j.isLt⟩) := by
  have he (a b : Bool) : pm (a ^^ b) = pm a * pm b := by cases a <;> cases b <;> norm_num [pm]
  rw [sliding,he,parity_sign]
  rfl

theorem decode (g : Word r → Bool) (n : ℕ) {x y : Word (n+r)}
    (he : sliding g n x = sliding g n y) (hs : start r n x = start r n y) :
    x=y := by
  funext i
  obtain ⟨j,hj⟩ := i
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j < r
    · have hh := congrFun hs ⟨j,h⟩
      simpa [start,segment] using hh
    let u : Fin n := ⟨j-r,by omega⟩
    have hu : u.val+r=j := Nat.sub_add_cancel (by omega)
    have hw : segment u.val (k:=r) (by omega) x = segment u.val (k:=r) (by omega) y := by
      funext a
      exact ih (u.val+a.val) (by omega) (by omega)
    have hh := congrFun he u
    simp only [sliding,hw,Bool.xor_left_inj] at hh
    simpa only [hu] using hh

/-- The output and the first r signs are in exact bijection with the input.
This works for nonlinear rules as well as products. -/
theorem uniform_sliding (g : Word r → Bool) (n : ℕ) :
    uniformFibres (sliding g n) (start r n) := by
  rw [uniformFibres,Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y he
    exact decode g n (Prod.mk.inj he).1 (Prod.mk.inj he).2
  rw [Fintype.card_prod,word_card,word_card,word_card,pow_add]

/-- There are 2^r lifts of every length-n output. -/
theorem lift_count (g : Word r → Bool) (n : ℕ) (y : Word n) :
    #{x : Word (n+r) | sliding g n x=y} = 2^r := by
  have he := fibre_sum (uniform_sliding g n) (fun _ => 1) y
  simp only [imageLaw,sum_boole,sum_const,card_univ,word_card,nsmul_eq_mul,mul_one] at he
  exact_mod_cast he

end
end BernoulliComponents
end

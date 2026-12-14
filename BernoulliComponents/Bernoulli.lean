module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Rate

/-! # Maximal Bernoulli summands of stationary word laws -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

variable {P Q : Process}

theorem flat_law {A : Type} [Fintype A] [Nonempty A] : law (uniform : A → ℝ) := by
  have hh : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact ⟨fun _ => by unfold uniform;positivity,by simp [uniform,nsmul_eq_mul,hh]⟩

theorem fair_fibre {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty B]
    {F : C → A} {tag : C → B} (hb : uniformFibres F tag) :
    imageLaw F uniform = uniform := by
  have hh : (Fintype.card B:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext y
  rw [fibre_sum hb]
  simp [uniform,nsmul_eq_mul,Fintype.card_congr (Equiv.ofBijective _ hb),
    mul_inv_rev,hh]

theorem fair_restrict (i k r : ℕ) :
    imageLaw (segment i (show i+k ≤ i+k+r by omega)) (fair (i+k+r)) = fair k := by
  let e' := (Fin.appendEquiv i k (α:=Bool)).symm.trans (Equiv.prodComm _ _)
  have he : uniformFibres (segment i (show i+k ≤ i+k by omega))
      (segment 0 (show 0+i ≤ i+k by omega)) := by
    have hh : (fun x => (segment i (show i+k ≤ i+k by omega) x,
        segment 0 (show 0+i ≤ i+k by omega) x)) = e' := by
      funext x
      apply Prod.ext
      · rfl
      · funext j
        simp [segment,e']
        rfl
    rw [uniformFibres,hh]
    exact e'.bijective
  have ht := fair_fibre (joined (i+k) r)
  have hw := fair_fibre he
  have hu : segment i (show i+k ≤ i+k+r by omega) =
      segment i (show i+k ≤ i+k by omega) ∘ segment 0 (show 0+(i+k)≤ i+k+r by omega) := by
    funext x j
    simp [segment]
  unfold fair
  rw [hu,← image_image,ht,hw]

theorem fair_stationary : stationary fair := by
  refine ⟨fun _ => flat_law,?_⟩
  intro n k i hi
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact fair_restrict i k r

theorem cover_iff (P : Process) (a : ℝ) (n : ℕ) :
    covers (P n) a ↔ ∀ w, a*fair n w ≤ P n w := by
  have hh : (0:ℝ)< Fintype.card (Word n) := by exact_mod_cast Fintype.card_pos
  simp only [covers,fair,uniform,← div_eq_mul_inv,div_le_iff₀ hh,mul_comm]

/-- Cylinder domination gives an exact decomposition with stationary residual. -/
theorem split_fair (hp : stationary P) (ha : a ≤ fairMass P) (hh : a < 1) :
    ∃ Q, stationary Q ∧ P = mix a fair Q := by
  let Q : Process := fun n w => (P n w - a * fair n w)/(1-a)
  have hl := sub_pos.mpr hh
  have he (n) := (cover_iff _ _ _).mp ((maximal hp _).mp ha n)
  refine ⟨Q,⟨fun n => ⟨fun w => div_nonneg (sub_nonneg.mpr (he n w)) hl.le,?_⟩,?_⟩,?_⟩
  · unfold Q
    simp only [div_eq_mul_inv]
    rw [← sum_mul,sum_sub_distrib,← mul_sum,(hp.1 _).2,(fair_stationary.1 _).2,mul_one,
      mul_inv_cancel₀ hl.ne']
  · intro n k i hi
    funext w
    have hu := congrFun (hp.2 n k i hi) w
    have ht := congrFun (fair_stationary.2 n k i hi) w
    unfold imageLaw at hu ht ⊢
    unfold Q
    simp only [div_eq_mul_inv]
    rw [← hu,← ht,mul_sum,← sum_sub_distrib,sum_mul]
    exact sum_congr rfl fun x _ => by split <;> simp
  funext n w
  simp only [mix,Q,mul_div_cancel₀ _ hl.ne']
  ring

/-- The fair atom in any decomposition obeying the standard affine rules is
the limit of the rarest normalized frequencies. -/
theorem atom_mass {β : Process → ℝ} (hb : atomRules β) (hp : stationary P) :
    β P = fairMass P := by
  obtain ⟨h₁,h₂,h₃⟩ := hb
  have hP := h₂ P hp
  have hu : β P ≤ fairMass P :=
    (maximal hp _).mpr fun n => (cover_iff _ _ _).mpr (hP.2 n)
  have hh : fairMass P ≤ 1 := by
    let x : Word 0 := fun _ => true
    have he := (maximal hp (fairMass P)).mp le_rfl 0 x
    simpa [Word] using he.trans (mul_le_mul_of_nonneg_left (probability_le (hp.1 _) x)
      (Nat.cast_nonneg _))
  apply le_antisymm hu
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  have hl := ha'.trans_le hh
  obtain ⟨Q,hq,he⟩ := split_fair hp ha'.le hl
  have he' := h₃ a (hP.1.trans ha.le) hl Q hq
  rw [h₁,← he] at he'
  have := mul_nonneg (sub_pos.mpr hl).le (h₂ Q hq).1
  linarith

end
end BernoulliComponents
end

module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Decision

/-! # Raw and filtered observations of a fixed future block -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

variable {P : Process}

theorem rename_entropy {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ}
    (hp : law p) {f : A → B} (hf : Function.Bijective f) :
    entropy (imageLaw f p)=entropy p := by
  apply (entropy_observe f hp).antisymm
  let e := Equiv.ofBijective f hf
  have h := entropy_observe e.symm (image_law f hp)
  rw [image_image] at h
  have he : e.symm ∘ f=id := funext fun x => e.symm_apply_apply x
  have hi : imageLaw id p=p := by funext a;simp [imageLaw]
  rw [he,hi] at h
  exact h

theorem block_merge (g : Word r → Bool) (P : Process) (n k : ℕ) :
    merge (sliding g n) (rawLaw g P n k)=blockLaw (output g P) n k := by
  unfold merge rawLaw blockLaw output
  rw [image_image,image_image]
  congr 1
  funext x
  exact Prod.ext (congrFun (window_consistency g 0 (show 0+n≤n+k by omega)) x).symm rfl

theorem raw_decode (g : Word r → Bool) (n k : ℕ) :
    Function.Bijective (rawBlock g n k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    have h₁ := congrArg Prod.fst h
    apply decode g (n+k)
    · apply (joined n k).1
      have he := window_consistency g 0 (show 0+n≤n+k by omega)
      have h₂ := congrArg Prod.snd h
      refine Prod.ext ?_ h₂
      exact (congrFun he x).trans ((congrArg (sliding g n) h₁).trans (congrFun he y).symm)
    funext i
    have h₂ := congrFun h₁ ⟨i.val,by omega⟩
    simpa [rawBlock,segment,start] using h₂
  rw [Fintype.card_prod,word_card,word_card,word_card,← pow_add,add_right_comm]

theorem raw_marginal (hp : stationary P) (g : Word r → Bool) (n k : ℕ) :
    marginal (rawLaw g P n k)=P (n+r) := by
  rw [marginal,rawLaw,image_image]
  exact hp.2 _ _ 0 (by omega)

theorem law_raw (hp : stationary P) (g : Word r → Bool) (n k : ℕ) :
    law (rawLaw g P n k) := image_law _ (hp.1 _)

/-- The information gap is exactly the drop in the unknown boundary entropy. -/
theorem exact_drop (hp : stationary P) (g : Word r → Bool) (n k : ℕ) :
    cost (sliding g n) (rawLaw g P n k)=loss g P n-loss g P (n+k) := by
  have he : entropy (rawLaw g P n k)=entropy (P (n+k+r)) :=
    rename_entropy (hp.1 _) (raw_decode g n k)
  have hd : entropy (blockLaw (output g P) n k)=entropy (output g P (n+k)) :=
    rename_entropy ((output_stationary hp g).1 _) (joined n k)
  rw [cost,coarse_marginal,raw_marginal hp,he,block_merge,hd]
  unfold loss output
  ring

theorem loss_bounds (hp : stationary P) (g : Word r → Bool) (n : ℕ) :
    0 ≤ loss g P n ∧ loss g P n ≤ r * Real.log 2 := by
  obtain ⟨h₁,h₂⟩ := boundary hp g n
  unfold bits at h₁ h₂
  rw [div_le_iff₀ log_two_pos,add_mul,div_mul_cancel₀ _ log_two_pos.ne'] at h₂
  exact ⟨sub_nonneg.mpr (entropy_observe _ (hp.1 _)),by unfold loss;linarith⟩

/-- Loss is monotone even if the output is highly non-Markovian. -/
theorem loss_decreases (hp : stationary P) (g : Word r → Bool) :
    Antitone (loss g P) := by
  intro n m hnm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  have h := table_pinsker (law_raw hp g n k) (sliding g n)
  rw [exact_drop hp] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (by norm_num))

end
end BernoulliComponents
end

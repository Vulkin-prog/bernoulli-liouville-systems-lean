module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Entropy

/-! # Entropy rates of all right-permutative binary observations -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

open Filter
open scoped Topology
variable {P : Process}

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem word_entropy_le {p : Word n → ℝ} (hp : law p) :
    entropy p ≤ n*Real.log 2 := by
  simpa only [word_card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using entropy_le_log hp

theorem joined (m n : ℕ) :
    uniformFibres (segment 0 (show 0+m ≤ m+n by omega))
      (segment m (show m+n ≤ m+n by omega)) := by
  let e : Word (m+n) ≃ Word m × Word n := (Fin.appendEquiv _ _).symm
  have he : (fun x => (segment 0 (show 0+m ≤ m+n by omega) x,
      segment m (show m+n ≤ m+n by omega) x))=e := by
    funext x
    apply Prod.ext
    · funext i
      simp [segment,e]
      rfl
    · rfl
  rw [uniformFibres,he]
  exact e.bijective

theorem subadditive (hp : stationary P) : Subadditive (bits P) := by
  intro m n
  have hh := entropy_pair (joined m n) (hp.1 _)
  rw [hp.2,hp.2] at hh
  unfold bits
  rw [← add_div]
  exact div_le_div_of_nonneg_right hh log_two_pos.le

theorem bits_range (hp : stationary P) (n : ℕ) : 0 ≤ bits P n ∧ bits P n ≤ n :=
  ⟨div_nonneg (entropy_nonneg (hp.1 n)) log_two_pos.le,
    (div_le_iff₀ log_two_pos).mpr (word_entropy_le (hp.1 n))⟩

theorem bits_increase (hp : stationary P) (n r : ℕ) : bits P n ≤ bits P (n+r) := by
  have h := entropy_observe (segment 0 (show 0+n≤n+r by omega)) (hp.1 (n+r))
  rw [hp.2] at h
  exact div_le_div_of_nonneg_right h log_two_pos.le

/-- The entropy-rate limit exists for every stationary word family. -/
theorem rate_limit (hp : stationary P) :
    Tendsto (fun n : ℕ => bits P n/(n:ℝ)) atTop (𝓝 (rate P)) := by
  have hh : BddBelow (Set.range fun n : ℕ => bits P n/(n:ℝ)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (bits_range hp _).1 (Nat.cast_nonneg _)
  have he := (subadditive hp).tendsto_lim hh
  rw [rate,he.limUnder_eq]
  exact he

/-- The entropy cost of the missing boundary is at most r bits. -/
theorem boundary (hp : stationary P) (g : Word r → Bool) (n : ℕ) :
    bits (output g P) n ≤ bits P (n+r) ∧ bits P (n+r) ≤ bits (output g P) n+r := by
  have h := entropy_pair (uniform_sliding g n) (hp.1 _)
  have ht := word_entropy_le (image_law (start r n) (hp.1 _))
  constructor
  · exact div_le_div_of_nonneg_right (entropy_observe _ (hp.1 _)) log_two_pos.le
  unfold bits output
  rw [div_le_iff₀ log_two_pos,add_mul,div_mul_cancel₀ _ log_two_pos.ne']
  exact h.trans (add_le_add le_rfl ht)

theorem bits_sandwich (hp : stationary P) (g : Word r → Bool) (n : ℕ) :
    bits P n-r ≤ bits (output g P) n ∧ bits (output g P) n ≤ bits P n+r := by
  obtain ⟨h₁,h₂⟩ := boundary hp g n
  constructor
  · linarith [bits_increase hp n r]
  exact h₁.trans (((subadditive hp) n r).trans (add_le_add le_rfl (bits_range hp r).2))

/-- The filter preserves the entropy rate in bits, for arbitrary stationary
binary inputs and arbitrary nonlinear boundary rules. -/
theorem rate_invariant (hp : stationary P) (g : Word r → Bool) :
    rate (output g P) = rate P := by
  have hl := rate_limit hp
  have hu := rate_limit (output_stationary hp g)
  have hz := tendsto_natCast_atTop_atTop.const_div_atTop (r:ℝ)
  have h₁ := hl.sub hz
  have h₂ := hl.add hz
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto' hu h₂
    intro n
    simpa only [add_div] using div_le_div_of_nonneg_right (bits_sandwich hp g n).2
      (Nat.cast_nonneg (α:=ℝ) n)
  apply le_of_tendsto_of_tendsto' h₁ hu
  intro n
  simpa only [sub_div] using div_le_div_of_nonneg_right (bits_sandwich hp g n).1
    (Nat.cast_nonneg (α:=ℝ) n)

end
end BernoulliComponents
end

module

public import BernoulliComponents.Counts

/-! # Recovery of the dominated Bernoulli mass from the output -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
@[expose] public section

variable {r n k t m : ℕ} {a b d : ℝ}

open Filter
open scoped Topology
variable {P : Process}

/-- Finite reverse estimate expressed using only least word probabilities. -/
theorem rarest (hp : stationary P) (g : Word r → Bool) (k : ℕ) (ht : 0 < t)
    (ha : a ≤ least (output g P) (t*k)) (hw : least P k ≤ a) :
    (t:ℝ)*(a-least P k)^2 ≤ a^2*2^r*(2^k-1) := by
  obtain ⟨w,_,he⟩ := exists_min_image (univ : Finset (Word k)) (fun w => (2:ℝ)^k*P k w)
    univ_nonempty
  have hh : least P k=(2:ℝ)^k*P k w :=
    le_antisymm (inf'_le _ (mem_univ w)) (le_inf' _ _ he)
  rw [hh] at hw ⊢
  exact read_back hp g w ht ha hw

/-- All cylinder lower bounds are reflected by the observation. No ergodic
decomposition theorem or entropy identity is used. -/
theorem all_lengths (hp : stationary P) (g : Word r → Bool)
    (ha : ∀ n, covers (output g P n) a) : ∀ k, covers (P k) a := by
  intro k
  apply (least_iff _ _ _).mp
  by_contra! h
  have he : 0 < (a-least P k)^2 := by exact sq_pos_of_pos (sub_pos.mpr h)
  obtain ⟨m,hm⟩ := exists_nat_gt (a^2*2^r*(2^k-1)/(a-least P k)^2)
  have ht := rarest hp g k (Nat.succ_pos m) ((least_iff _ _ _).mpr (ha _)) h.le
  have hu := (div_lt_iff₀ he).mp hm
  push_cast at ht
  linarith

/-- Invariance under every binary right-permutative rule, including nonlinear ones. -/
theorem mass_invariant (hp : stationary P) (g : Word r → Bool) :
    fairMass (output g P) = fairMass P :=
  le_antisymm ((maximal hp _).mpr (all_lengths hp g
    ((maximal (output_stationary hp g) _).mp le_rfl))) (output_lower hp g)

/-- Rarest normalized product words recover the input's entire dominated
fair mass. -/
theorem product_mass (hp : stationary P) (D : Finset (Fin r)) :
    Tendsto (least (output (parity D) P)) atTop (𝓝 (fairMass P)) := by
  rw [← mass_invariant hp (parity D)]
  exact mass_limit (output_stationary hp _)

end
end BernoulliComponents
end

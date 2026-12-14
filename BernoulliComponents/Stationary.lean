module

public import BernoulliComponents.BasisData
public import BernoulliComponents.Words

/-! # Stationary word laws and their smallest normalized frequencies -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

variable {r n k t m : ℕ} {a b d : ℝ}

open Filter
open scoped Topology

variable {P : Process}

theorem image_image {U V W : Type} [Fintype U] [Fintype V] (f : U → V) (g : V → W)
    (p : U → ℝ) : imageLaw g (imageLaw f p)=imageLaw (g ∘ f) p := by
  funext z
  have hh := image_average f p (fun y => if g y=z then 1 else 0)
  simpa [imageLaw] using hh

theorem window_consistency (g : Word r → Bool) (i : ℕ) (hi : i+k ≤ n) :
    segment i hi ∘ sliding g n =
      sliding g k ∘ segment i (show i+(k+r) ≤ n+r by omega) := by
  funext x j
  simp only [Function.comp_apply,sliding,segment]
  simp [Nat.add_assoc]
  congr 1
  funext a
  simp [segment,Nat.add_assoc]

/-- Stationarity is preserved by any of the sliding observations. -/
theorem output_stationary (hp : stationary P) (g : Word r → Bool) :
    stationary (output g P) := by
  refine ⟨fun n => image_law _ (hp.1 _),?_⟩
  intro n k i hi
  unfold output
  rw [image_image,window_consistency,← image_image,hp.2]

theorem least_iff (P : Process) (n : ℕ) (a : ℝ) :
    a ≤ least P n ↔ covers (P n) a := by
  simp [least,covers,le_inf'_iff]

theorem restrict_left (hp : stationary P) (n r : ℕ) (ha : covers (P (n+r)) a) :
    covers (P n) a := by
  let e : Word (n+r) ≃ Word n × Word r := (Fin.appendEquiv n r).symm
  have he : uniformFibres (segment 0 (show 0+n ≤ n+r by omega))
      (fun x => (e x).2) := by
    have hh : (fun x => (segment 0 (show 0+n ≤ n+r by omega) x,(e x).2)) = e := by
      funext x
      simp [e,Fin.appendEquiv_symm_apply]
      funext a
      simp [segment]
      rfl
    rw [uniformFibres,hh]
    exact e.bijective
  simpa only [hp.2] using image_covers he ha

/-- Refinement of cylinders makes the smallest normalized frequency decrease. -/
theorem least_decreasing (hp : stationary P) : Antitone (least P) := by
  intro m n hm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact (least_iff _ _ _).mpr (restrict_left hp m r ((least_iff P _ _).mp le_rfl))

theorem least_nonnegative (hp : stationary P) (n : ℕ) : 0 ≤ least P n :=
  (least_iff _ _ _).mpr (fun w => mul_nonneg (Nat.cast_nonneg _) ((hp.1 n).1 w))

theorem least_lower (hp : stationary P) : BddBelow (Set.range (least P)) :=
  ⟨0,by rintro _ ⟨i,rfl⟩;exact least_nonnegative hp i⟩

/-- The limit in the Bernoulli mass formula, with domination defined on all words. -/
theorem mass_limit (hp : stationary P) : Tendsto (least P) atTop (𝓝 (fairMass P)) :=
  tendsto_atTop_ciInf (least_decreasing hp) (least_lower hp)

/-- Maximality, including attainment. -/
theorem maximal (hp : stationary P) (a : ℝ) :
    a ≤ fairMass P ↔ ∀ n, covers (P n) a := by
  constructor
  · exact fun h n => (least_iff P n a).mp (h.trans (ciInf_le (least_lower hp) n))
  exact fun h => le_ciInf (fun n => (least_iff _ _ _).mpr (h n))

theorem output_lower (hp : stationary P) (g : Word r → Bool) :
    fairMass P ≤ fairMass (output g P) := by
  apply (maximal (output_stationary hp g) _).mpr
  intro n
  exact image_covers (uniform_sliding g n) ((maximal hp _).mp le_rfl _)

end
end BernoulliComponents
end

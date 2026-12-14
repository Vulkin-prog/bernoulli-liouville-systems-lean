module

public import BernoulliComponents.BasisData
public import BernoulliComponents.ConditionalGap

/-! # Contiguous observations of a two-sided sign process -/
open Finset
open scoped Classical
noncomputable section
namespace BernoulliComponents
public section

open Filter MeasureTheory
open scoped Topology ENNReal
variable {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {r n k t : ℕ} {P : Process} {X : ℤ → Ω → Bool} {g : Word r → Bool}

theorem signal_word (X : ℤ → Ω → Bool) (g : Word r → Bool) (i : ℤ) (n : ℕ) :
    sliding g n ∘ sample X (i-r) (n+r) = sample (signal g X) i n := by
  funext ω j
  simp only [Function.comp_apply,sliding,sample,signal]
  have he : i-r+(↑(j.val+r):ℤ)=i+j.val := by omega
  rw [he]
  congr 2
  funext a
  simp only [segment,sample]
  congr 1
  omega

theorem past_filter (X : ℤ → Ω → Bool) (g : Word r → Bool) (n : ℕ) :
    sliding g n ∘ past X (n+r)=past (signal g X) n := by
  unfold past
  rw [show -((n+r:ℕ):ℤ)=-(n:ℤ)-r by omega,signal_word]

omit [IsProbabilityMeasure μ] in
theorem signal_law (hx : realizes μ X P) (g : Word r → Bool) :
    realizes μ (signal g X) (output g P) := by
  constructor
  · intro i
    have hs : Measurable (sample X (i-r) r) := Measurable.of_eval fun _ => hx.1 _
    exact (measurable_of_finite (fun x : Bool × Word r => x.1 ^^ g x.2)).comp
      ((hx.1 i).prodMk hs)
  intro i n
  rw [← signal_word]
  exact represents_map (hx.2 _ _) _

omit [IsProbabilityMeasure μ] in
theorem observed_le (hx : realizes μ X P) (n : ℕ) : observed (past X n) ≤ m₀ := by
  have h : Measurable (past X n) := Measurable.of_eval fun _ => hx.1 _
  rintro _ ⟨s,_,rfl⟩
  exact h (MeasurableSet.of_discrete (s:=s))

theorem past_mono (X : ℤ → Ω → Bool) : Monotone (fun n => observed (past X n)) := by
  intro n t h
  let f := segment (t-n) (show t-n+n ≤ t by omega)
  have he : past X n=f ∘ past X t := by
    funext ω j
    simp only [f,segment,Function.comp_apply,past,sample]
    congr 1
    omega
  rintro _ ⟨s,_,rfl⟩
  exact ⟨f ⁻¹' s,trivial,by rw [he];rfl⟩

theorem full_past (X : ℤ → Ω → Bool) (r : ℕ) :
    (⨆ n : ℕ, observed (past X (n+r)))=pastField X :=
  le_antisymm (iSup_le fun _ => le_iSup (fun j => observed (past X j)) _)
    (iSup_le fun i => le_iSup_of_le i (past_mono X (Nat.le_add_right i r)))

omit [IsProbabilityMeasure μ] in
theorem raw_model (hx : realizes μ X P) (g : Word r → Bool) (n k : ℕ) :
    represents μ (fun ω => (past X (n+r) ω,sample (signal g X) 0 k ω)) (rawLaw g P n k) := by
  let pastAt := sample X (-((n+r:ℕ):ℤ)) (n+k+r)
  have he : rawBlock g n k ∘ pastAt = fun ω => (past X (n+r) ω,sample (signal g X) 0 k ω) := by
    funext ω
    apply Prod.ext
    · funext j
      simp [pastAt,rawBlock,segment,past,sample]
    change segment n (show n+k ≤ n+k by omega)
      ((sliding g (n+k) ∘ sample X (-((n+r:ℕ):ℤ)) (n+k+r)) ω)=_
    rw [show -((n+r:ℕ):ℤ)=-(n:ℤ)-r by omega,signal_word]
    funext j
    simp [segment,sample]
  rw [← he]
  exact represents_map (hx.2 _ _) _

omit [IsProbabilityMeasure μ] in
theorem output_model (hx : realizes μ X P) (g : Word r → Bool) (n k : ℕ) :
    represents μ (fun ω => (past (signal g X) n ω,sample (signal g X) 0 k ω))
      (blockLaw (output g P) n k) := by
  rw [← block_merge,← past_filter]
  exact merge_model (raw_model hx g n k) _

end
end BernoulliComponents
end

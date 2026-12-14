module

public import BernoulliComponents

/-! # Proofs of the advertised statements -/

open Finset Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace BernoulliComponents
@[expose] public section
variable {r n k t : ℕ} {a b d : ℝ}

/-- Every nonempty product of signs is obtained by taking the final
coordinate and multiplying by an arbitrary subset of earlier coordinates. -/
theorem Results.sliding_product  (D : Finset (Fin r)) (x : Word (n+r)) (i : Fin n) :
    pm (sliding (parity D) n x i) =
      pm (x ⟨i.val+r,Nat.add_lt_add_right i.isLt r⟩) * ∏ j ∈ D, pm (x ⟨i.val+j.val,Nat.add_lt_add i.isLt j.isLt⟩) :=
  BernoulliComponents.sliding_product D x i

/-- The output and the first r signs are in exact bijection with the input.
This works for nonlinear rules as well as products. -/
theorem Results.uniform_sliding  (g : Word r → Bool) (n : ℕ) :
    uniformFibres (sliding g n) (start r n) :=
  BernoulliComponents.uniform_sliding g n

/-- There are 2^r lifts of every length-n output. -/
theorem Results.lift_count  (g : Word r → Bool) (n : ℕ) (y : Word n) :
    #{x : Word (n+r) | sliding g n x=y} = 2^r :=
  BernoulliComponents.lift_count g n y

/-- Stationarity is preserved by any of the sliding observations. -/
theorem Results.output_stationary {P : Process}  (hp : stationary P) (g : Word r → Bool) :
    stationary (output g P) :=
  BernoulliComponents.output_stationary hp g

/-- Refinement of cylinders makes the smallest normalized frequency decrease. -/
theorem Results.least_decreasing {P : Process}  (hp : stationary P) : Antitone (least P) :=
  BernoulliComponents.least_decreasing hp

/-- The limit in the Bernoulli mass formula, with domination defined on all words. -/
theorem Results.mass_limit {P : Process}  (hp : stationary P) : Tendsto (least P) atTop (𝓝 (fairMass P)) :=
  BernoulliComponents.mass_limit hp

/-- Maximality, including attainment. -/
theorem Results.maximal {P : Process}  (hp : stationary P) (a : ℝ) :
    a ≤ fairMass P ↔ ∀ n, covers (P n) a :=
  BernoulliComponents.maximal hp a

/-- Variance identity for the normalized word count on disjoint intervals. -/
theorem Results.statistic_variance  (w : Word k) (t r : ℕ) :
    ∑ x, ((t:ℝ)-statistic w t r x)^2 =
      (Fintype.card (Word (t*k+r)):ℝ)*t*((2:ℝ)^k-1) :=
  BernoulliComponents.statistic_variance w t r

/-- Finite reverse estimate expressed using only least word probabilities. -/
theorem Results.rarest {P : Process}  (hp : stationary P) (g : Word r → Bool) (k : ℕ) (ht : 0 < t)
    (ha : a ≤ least (output g P) (t*k)) (hw : least P k ≤ a) :
    (t:ℝ)*(a-least P k)^2 ≤ a^2*2^r*(2^k-1) :=
  BernoulliComponents.rarest hp g k ht ha hw

/-- All cylinder lower bounds are reflected by the observation. No ergodic
decomposition theorem or entropy identity is used. -/
theorem Results.all_lengths {P : Process}  (hp : stationary P) (g : Word r → Bool)
    (ha : ∀ n, covers (output g P n) a) : ∀ k, covers (P k) a :=
  BernoulliComponents.all_lengths hp g ha

/-- Invariance under every binary right-permutative rule, including nonlinear ones. -/
theorem Results.mass_invariant {P : Process}  (hp : stationary P) (g : Word r → Bool) :
    fairMass (output g P) = fairMass P :=
  BernoulliComponents.mass_invariant hp g

/-- Rarest normalized product words recover the input's entire dominated
fair mass. -/
theorem Results.product_mass {P : Process}  (hp : stationary P) (D : Finset (Fin r)) :
    Tendsto (least (output (parity D) P)) atTop (𝓝 (fairMass P)) :=
  BernoulliComponents.product_mass hp D

/-- Stationarity of the uniform word family. -/
theorem Results.fair_stationary  : stationary fair :=
  BernoulliComponents.fair_stationary

/-- Cylinder domination gives an exact decomposition with stationary residual. -/
theorem Results.split_fair {P : Process}  (hp : stationary P) (ha : a ≤ fairMass P) (hh : a < 1) :
    ∃ Q, stationary Q ∧ P = mix a fair Q :=
  BernoulliComponents.split_fair hp ha hh

/-- The fair atom in any decomposition obeying the standard affine rules is
the limit of the rarest normalized frequencies. -/
theorem Results.atom_mass {P : Process}  {β : Process → ℝ} (hb : atomRules β) (hp : stationary P) :
    β P = fairMass P :=
  BernoulliComponents.atom_mass hb hp

/-- A deterministic observation never increases entropy. -/
theorem Results.entropy_observe {A C : Type} [Fintype A] [Fintype C] {p : C → ℝ} (F : C → A) (hp : law p) :
    entropy (imageLaw F p) ≤ entropy p :=
  BernoulliComponents.entropy_observe F hp

/-- The entropy cost of the missing boundary is at most r bits. -/
theorem Results.boundary {P : Process}  (hp : stationary P) (g : Word r → Bool) (n : ℕ) :
    bits (output g P) n ≤ bits P (n+r) ∧ bits P (n+r) ≤ bits (output g P) n+r :=
  BernoulliComponents.boundary hp g n

/-- The entropy-rate limit exists for every stationary word family. -/
theorem Results.rate_limit {P : Process}  (hp : stationary P) :
    Tendsto (fun n : ℕ => bits P n/(n:ℝ)) atTop (𝓝 (rate P)) :=
  BernoulliComponents.rate_limit hp

/-- The filter preserves the entropy rate in bits, for arbitrary stationary
binary inputs and arbitrary nonlinear boundary rules. -/
theorem Results.rate_invariant {P : Process}  (hp : stationary P) (g : Word r → Bool) :
    rate (output g P) = rate P :=
  BernoulliComponents.rate_invariant hp g

/-- A global rational upper bound with fourth-order contact at one. -/
theorem Results.log_majorant  (hx : 0 < a) : Real.log a ≤ (a-1)*(a+5)/(2*(2*a+1)) :=
  BernoulliComponents.log_majorant hx

/-- Sharp Pinsker inequality in nats. Absolute continuity is required
only on the positive atoms of the first law. -/
theorem Results.pinsker  {A : Type} [Fintype A] {p q : A → ℝ}
    (hp : law p) (hq : law q) (hs : ∀ i, 0 < p i → 0 < q i) :
    (∑ i, |p i-q i|)^2 ≤ 2*((∑ i, -p i*Real.log (q i))-entropy p) :=
  BernoulliComponents.pinsker hp hq hs

/-- Conditional mutual information controls the entire probability table. -/
theorem Results.table_pinsker {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {p : B × C → ℝ} (hp : law p) (F : B → A) :
    (∑ x, |p x-fitted F p x|)^2 ≤ 2*cost F p :=
  BernoulliComponents.table_pinsker hp F

/-- The maximum is attained for every table, including empty observation rows. -/
theorem Results.attainment {B C : Type} [Fintype B] [Fintype C] (p : B × C → ℝ) (Y : C → ℝ) :
    accuracy p Y (chooseSign p Y) = best p Y :=
  BernoulliComponents.attainment p Y

/-- Information cannot hurt the best decision. -/
theorem Results.decision_order {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (p : B × C → ℝ) (F : B → A) (Y : C → ℝ) :
    best (merge F p) Y ≤ best p Y :=
  BernoulliComponents.decision_order p F Y

/-- Information loss in nats controls squared loss in Bayes accuracy. -/
theorem Results.accuracy_cost {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {p : B × C → ℝ} {Y : C → ℝ} (hp : law p) (F : B → A) (hy : ∀ c, |Y c| ≤ 1) :
    2*(best p Y-best (merge F p) Y)^2 ≤ cost F p :=
  BernoulliComponents.accuracy_cost hp F hy

/-- The information gap is exactly the drop in the unknown boundary entropy. -/
theorem Results.exact_drop {P : Process}  (hp : stationary P) (g : Word r → Bool) (n k : ℕ) :
    cost (sliding g n) (rawLaw g P n k)=loss g P n-loss g P (n+k) :=
  BernoulliComponents.exact_drop hp g n k

/-- Loss is monotone even if the output is highly non-Markovian. -/
theorem Results.loss_decreases {P : Process}  (hp : stationary P) (g : Word r → Bool) :
    Antitone (loss g P) :=
  BernoulliComponents.loss_decreases hp g

/-- A bound on the sum over all past lengths of the squared mean L¹ error
in approximating the raw conditional future by its output-past counterpart. -/
theorem Results.distance_series {P : Process}  (hp : stationary P) (g : Word r → Bool) (k : ℕ) :
    Summable (fun n => distance g P k n ^ 2) ∧
    ∑' n, distance g P k n ^ 2 ≤ 2*k*(r*Real.log 2) :=
  BernoulliComponents.distance_series hp g k

/-- Uniformly over bounded, even length-dependent, responses, the square
losses in Bayes success are summable with an explicit total. -/
theorem Results.gain_series {P : Process} {Y : ℕ → Word k → ℝ} (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1) :
    Summable (fun n => gain g P (Y n) n ^ 2) ∧
    ∑' n, gain g P (Y n) n ^ 2 ≤ k*(r*Real.log 2)/2 :=
  BernoulliComponents.gain_series hp g hy

/-- A finite set of lengths on which the discrepancy reaches ε can never
contain more than k r log(2)/(2 ε²) elements. -/
theorem Results.bad_lengths {P : Process} {Y : ℕ → Word k → ℝ} (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1)
    (s : Finset ℕ) (ha : 0 < a) (hs : ∀ n ∈ s, a ≤ gain g P (Y n) n) :
    (s.card:ℝ) ≤ k*(r*Real.log 2)/2/a^2 :=
  BernoulliComponents.bad_lengths hp g hy s ha hs

/-- Transfer of a limiting prediction formula without a rate hypothesis. -/
theorem Results.transfer {P : Process} {Y : ℕ → Word k → ℝ} (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1)
    (hr : Tendsto (fun n => best (rawLaw g P n k) (Y n)) atTop (𝓝 a)) :
    Tendsto (fun n => best (blockLaw (output g P) n k) (Y n)) atTop (𝓝 a) :=
  BernoulliComponents.transfer hp g hy hr

/-- The Bayes formula written as an integral of an absolute conditional mean. -/
theorem Results.bayes {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {B C : Type} [Fintype B] [Fintype C] {p : B × C → ℝ} {U : Ω → B} {V : Ω → C} (hp : law p) (hu : represents μ (fun ω => (U ω,V ω)) p)
    (hl : observed U ≤ m₀) (Y : C → ℝ) :
    best p Y=(1+∫ ω, |μ[(Y ∘ V) | observed U] ω| ∂μ)/2 :=
  BernoulliComponents.bayes hp hu hl Y

/-- The entire raw past and the entire filtered past give almost surely
identical conditional predictions for every bounded future-block response.
Taking all word indicators identifies the two conditional distributions. -/
theorem Results.same_prediction {P : Process} {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} (hp : stationary P) (hx : realizes μ X P)
    (g : Word r → Bool) {Y : Word k → ℝ} (hy : ∀ c, |Y c| ≤ 1) :
    μ[response X g Y | pastField X] =ᵐ[μ] μ[response X g Y | pastField (signal g X)] :=
  BernoulliComponents.same_prediction hp hx g hy

/-- Optimal finite-past success converges to the formula computed from the
raw past, even though only outputs enter the finite decision. -/
theorem Results.prediction_limit {P : Process} {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} (hp : stationary P) (hx : realizes μ X P)
    (g : Word r → Bool) {Y : Word k → ℝ} (hy : ∀ c, |Y c| ≤ 1) :
    Tendsto (fun n => best (blockLaw (output g P) n k) Y) atTop
      (𝓝 ((1+∫ ω, |μ[response X g Y | pastField X] ω| ∂μ)/2)) :=
  BernoulliComponents.prediction_limit hp hx g hy

/-- The specialization to the last output, at a prediction gap of k+1. -/
theorem Results.predict_sign {P : Process} {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} (hp : stationary P) (hx : realizes μ X P) (g : Word r → Bool) (k : ℕ) :
    Tendsto (fun n => best (blockLaw (output g P) n (k+1)) (lastSign k)) atTop
      (𝓝 ((1+∫ ω, |μ[(fun w => (pm (signal g X k w):ℝ)) | pastField X] ω| ∂μ)/2)) :=
  BernoulliComponents.predict_sign hp hx g k

/-- Conditional on the entire raw past the product of any distinct future
signs has conditional expectation equal to the corresponding bias product. -/
theorem Results.raw_future {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} {S : Finset ℤ} (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (hS : ∀ i ∈ S, 0 ≤ i) :
    μ[signs X S | pastField X] =ᵐ[μ] biases H S :=
  BernoulliComponents.raw_future hx hk hS

/-- The cut is between −1 and 0. Known sites contribute signs and the
remaining sites contribute their conditional biases. -/
theorem Results.raw_cut {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hx : realizes μ X P) (hk : splitMoment μ m X H) (S : Finset ℤ) :
    μ[signs X S | pastField X] =ᵐ[μ] signs X {i ∈ S | i < 0} * biases H {i ∈ S | 0 ≤ i} :=
  BernoulliComponents.raw_cut hx hk S

/-- The conditional prediction formula, pulled back to the sign system. -/
theorem Results.predicted_product {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (D : Finset (Fin r)) (k : ℕ) :
    μ[signs X (sites D k) | pastField (signal (parity D) X)] =ᵐ[μ]
      signs X {i ∈ sites D k | i < 0} * biases H {i ∈ sites D k | 0 ≤ i} :=
  BernoulliComponents.predicted_product hp hx hk D k

/-- The limiting success for every nonempty finite product, including
singletons, when the structural input holds. -/
theorem Results.product_limit {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (D : Finset (Fin r)) (k : ℕ) :
    Tendsto (success P (parity D) k) atTop
      (𝓝 ((1+∫ ω, |biases H {i ∈ sites D k | 0 ≤ i} ω| ∂μ)/2)) :=
  BernoulliComponents.product_limit hp hx hk D k

/-- All nonempty products have the same one-step success under the kernel. -/
theorem Results.one_step {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (D : Finset (Fin r)) :
    Tendsto (success P (parity D) 0) atTop (𝓝 ((1+∫ ω, |H 0 ω| ∂μ)/2)) :=
  BernoulliComponents.one_step hp hx hk D

/-- The two branches of the single-lag formula. The gap is k+1 and all
amplitude indices are in coordinates relative to the cut. -/
theorem Results.pair_limit {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (hr : 0 < r) (k : ℕ) :
    Tendsto (success P (pairRule hr) k) atTop
      (𝓝 ((1 + if r ≤ k then ∫ ω, |H ((k:ℤ)-r) ω * H k ω| ∂μ
        else ∫ ω, |H k ω| ∂μ)/2)) :=
  BernoulliComponents.pair_limit hp hx hk hr k

/-- Prime harmonic mass diverges on each reduced progression. -/
theorem Results.divergent {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ¬Summable (primeWeight q a) :=
  BernoulliComponents.divergent ha

/-- No bound can hold on all finite sets of the indicated primes. -/
theorem Results.unbounded_prime_mass {q a : ℕ} [NeZero q] (ha : a.Coprime q) (b : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≡ a [MOD q]) ∧ b < ∑ p ∈ S, 1/(p:ℝ) :=
  BernoulliComponents.unbounded_prime_mass ha b

/-- If the covariance with every prime-divisibility test in one reduced
class is a fixed discrepancy divided by p, then the discrepancy vanishes. -/
theorem Results.zero_discrepancy {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {q a : ℕ} {g : ℕ → Ω → ℝ} {f : Ω → ℝ} [NeZero q] (ha : a.Coprime q) (hf : MemLp f 2 μ)
    (hg : ∀ p, Nat.Prime p → MemLp (g p) 2 μ)
    (hv : ∀ p, Nat.Prime p → ∀ l, Nat.Prime l →
      (∫ ω, g p ω*g l ω ∂μ) ≤ if p=l then 1/(p:ℝ) else 0)
    (hm : ∀ p, Nat.Prime p → p ≡ a [MOD q] → (∫ ω, f ω*g p ω ∂μ)=d*(1/(p:ℝ))) :
    d=0 :=
  BernoulliComponents.zero_discrepancy ha hf hg hv hm

/-- The only constraints on the normalized conditional means under
nonunit dilation are conservation of the total and division of a common
factor. All unit classes are tested against the class of 1. -/
theorem Results.residue_induction {c : ℕ → ℕ → ℝ} {α : ℝ}
    (ht : ∀ q, 0 < q → (∑ a ∈ range q, c q a)=q*α)
    (hd : ∀ q a d, 0 < q → 0 < d → d ∣ q → d ∣ a → c q a=c (q/d) (a/d))
    (hu : ∀ q a, 0 < q → a.Coprime q → c q a=c q 1) (q a : ℕ) (hq : 0 < q) :
    c q a=α :=
  BernoulliComponents.residue_induction ht hd hu q a hq

/-- Independence of every finite residue from any bounded mark satisfying
the division moment identities against a Haar clock. Here f q a is the
mark times q times the indicator of class a and g p the centered indicator
of divisibility by p. -/
theorem Results.clock_independent {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {c : ℕ → ℕ → ℝ} {α : ℝ} {g : ℕ → Ω → ℝ} {f : ℕ → ℕ → Ω → ℝ}
    (ht : ∀ q, 0 < q → (∑ a ∈ range q, c q a)=q*α)
    (hd : ∀ q a d, 0 < q → 0 < d → d ∣ q → d ∣ a → c q a=c (q/d) (a/d))
    (hf : ∀ q a, MemLp (f q a) 2 μ)
    (hg : ∀ p, Nat.Prime p → MemLp (g p) 2 μ)
    (hv : ∀ p, Nat.Prime p → ∀ l, Nat.Prime l →
      (∫ ω, g p ω*g l ω ∂μ) ≤ if p=l then 1/(p:ℝ) else 0)
    (hm : ∀ q a, 0 < q → a.Coprime q → ∀ p, Nat.Prime p → p ≡ a [MOD q] →
      (∫ ω, f q a ω*g p ω ∂μ)=(c q 1-c q a)*(1/(p:ℝ)))
    (q a : ℕ) (hq : 0 < q) : c q a=α :=
  BernoulliComponents.clock_independent ht hd hf hg hv hm q a hq

/-- Existence of patterns of arbitrary size, including the empty pattern. -/
theorem Results.patterns  (k : ℕ) : ∃ S : Finset ℕ, S.card=k ∧ admissible S (modulus S) :=
  BernoulliComponents.patterns k

/-- The full family of affine lower bounds for the number of pairs holds
for fractional visits in [0,1], without a threshold or randomization. -/
theorem Results.fractional  (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 1) (S : Finset ℕ) (m : ℕ) :
    m*(∑ i ∈ S, x i) - (m:ℝ)*(m+1)/2 ≤ pairs S (fun i j => x i*x j) :=
  BernoulliComponents.fractional x hx S m

/-- The entropy deficit itself is a lower bound on mean absolute amplitude. -/
theorem Results.absolute_deficit {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {Δ : ℝ} (H : Ω → ℝ) (hh : Measurable H) (hb : ∀ ω, |H ω| ≤ 1)
    (he : Δ=1-(∫ ω, Real.binEntropy ((1+H ω)/2) ∂μ)/Real.log 2) :
    Δ ≤ ∫ ω, |H ω| ∂μ :=
  BernoulliComponents.absolute_deficit H hh hb he

/-- Threshold-free recurrence with all integer tangents and exact pair prices. -/
theorem Results.quantitative {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {S : Finset ℕ} {M : ℕ} {Δ α τ : ℝ} {x B : ℕ → Ω → ℝ} (hd : divisionData μ x B α τ) (hs : admissible S M)
    (hα : Δ ≤ α) (m : ℕ) :
    m*(S.card*Δ)-(m:ℝ)*(m+1)/2 ≤ price S M*τ :=
  BernoulliComponents.quantitative hd hs hα m

/-- Any k with k Δ strictly greater than one suffices. -/
theorem Results.strict_bound {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {S : Finset ℕ} {M : ℕ} {Δ α τ : ℝ} {x B : ℕ → Ω → ℝ} (hd : divisionData μ x B α τ) (hs : admissible S M)
    (hα : Δ ≤ α) (hk : 1 < S.card*Δ) :
    0 < (S.card*Δ-1)/price S M ∧ (S.card*Δ-1)/price S M ≤ τ :=
  BernoulliComponents.strict_bound hd hs hα hk

/-- A fixed advantage works for every lag and every gap. The required
length of past may depend on both. The kernel, entropy and arithmetic
inputs are explicit assumptions. -/
theorem Results.uniform_prediction {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} {Δ : ℝ} (hp : stationary P) (hx : realizes μ X P)
    (hk : splitMoment μ m X H) (hl : lagInputs μ H Δ) (hd : 0 < Δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r k : ℕ) (hr : 0 < r),
      ∀ᶠ n in atTop, 1/2+ε < success P (pairRule hr) k n :=
  BernoulliComponents.uniform_prediction hp hx hk hl hd

/-- The averaged squared correlations dominate the sum of squared atom
masses over every finite set of frequencies, without a limiting argument. -/
theorem Results.all_atoms {I A : Type} [Fintype I] {w : I → ℝ} {z : I → A → ℂ} {R : I → I → ℝ} {mA : MeasurableSpace A} {σ : Measure A} [MeasurableSingletonClass A] (hs : spectral σ z R) (hw : law w)
    (E : Finset A) : ∑ x ∈ E, (σ.real {x})^2 ≤ energy w R :=
  BernoulliComponents.all_atoms hs hw E

/-- The row formula is the independent four-corner average. -/
theorem Results.four_corners {I J Ω : Type} [Fintype I] [Fintype J] (w : I → ℝ) (v : J → ℝ) (F : I → J → Ω → ℝ) (ω : Ω) :
    rectangle w v F ω =
      ∑ a, ∑ b, ∑ j, ∑ l, w a*w b*v j*v l*(F a j ω*F a l ω*F b j ω*F b l ω) :=
  BernoulliComponents.four_corners w v F ω

/-- Averaging the two rows in a common column, then squaring and integrating,
dominates the squared component correlation. -/
theorem Results.energy_le_rectangle {I J Ω : Type} [Fintype I] [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {w : I → ℝ} {v : J → ℝ} {F : I → J → Ω → ℝ} {R : I → I → ℝ} (hw : law w) (hv : law v) (hF : ∀ i j, Measurable (F i j))
    (hb : ∀ i j ω, |F i j ω| ≤ 1)
    (hc : ∀ i l j, (∫ ω, F i j ω*F l j ω ∂μ) = R i l) :
    energy w R ≤ ∫ ω, rectangle w v F ω ∂μ :=
  BernoulliComponents.energy_le_rectangle hw hv hF hb hc

/-- The rectangle sees the sum of all squared atomic masses of a component.
Rows and columns may use different laws, at any finite scale. -/
theorem Results.spectral_rectangle {I J Ω : Type} [Fintype I] [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {w : I → ℝ} {v : J → ℝ} {F : I → J → Ω → ℝ} {R : I → I → ℝ} {A : Type} {z : I → A → ℂ} {mA : MeasurableSpace A} [MeasurableSingletonClass A] {σ : Measure A} (hs : spectral σ z R) (hw : law w) (hv : law v)
    (hF : ∀ i j, Measurable (F i j)) (hb : ∀ i j ω, |F i j ω| ≤ 1)
    (hc : ∀ i l j, (∫ ω, F i j ω*F l j ω ∂μ) = R i l) :
    Summable (fun x => (σ.real {x})^2) ∧
    ∑' x, (σ.real {x})^2 ≤ ∫ ω, rectangle w v F ω ∂μ :=
  BernoulliComponents.spectral_rectangle hs hw hv hF hb hc

/-- Local compatibility of two different phase hypotheses for the cyclic
template +,+,−,random forces opposite phases and a global negation. -/
theorem Results.phase_test  :
    ∀ j k : Fin 4, ∀ c : Bool, j ≠ k →
      (∀ i : Fin 4, (j.val+i.val)%4 ≠ 3 → (k.val+i.val)%4 ≠ 3 →
        decide ((k.val+i.val)%4=2) = (decide ((j.val+i.val)%4=2) ^^ c)) →
      (j.val+2)%4=k.val ∧ c=true :=
  BernoulliComponents.phase_test

/-- For an adjacent-product past of length at least three, ambiguity of
the phase forces every random input site in the past to be negative. -/
theorem Results.ambiguous  (x y : ℕ → Bool) (j k : Fin 4) (hn : 3 ≤ n) (hd : j ≠ k)
    (hx : ∀ i ≤ n, (j.val+i)%4 ≠ 3 → x i=decide ((j.val+i)%4=2))
    (hy : ∀ i ≤ n, (k.val+i)%4 ≠ 3 → y i=decide ((k.val+i)%4=2))
    (he : ∀ i < n, (x i ^^ x (i+1)) = (y i ^^ y (i+1))) :
    (j.val+2)%4=k.val ∧ ∀ i ≤ n, x i=decide (2 ≤ (j.val+i)%4) :=
  BernoulliComponents.ambiguous x y j k hn hd hx hy he

/-- Cancellation within a two-phase ambiguous word loses the smaller of
the absolute signed masses when the optimal signs disagree. -/
theorem Results.overlap_cost  (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (|a|+|-b|-|a-b|)/2=min a b :=
  BernoulliComponents.overlap_cost ha hb

end
end BernoulliComponents
end

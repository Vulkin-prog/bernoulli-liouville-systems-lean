module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Probability.Martingale.Convergence

/-!
# Bernoulli mass, filtered prediction and prime tests

The independent statement file uses Mathlib only.
-/

open Finset Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace BernoulliComponents
@[expose] public section
variable {r n k t : ℕ} {a b d : ℝ}

/-- Nonnegative probability weights. -/
def law {A : Type} [Fintype A] (p : A → ℝ) :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- At least a times the uniform probability of every singleton. -/
def covers {A : Type} [Fintype A] (p : A → ℝ) (a : ℝ) :=
  ∀ x, a ≤ (Fintype.card A:ℝ)*p x

/-- Pushforward by a deterministic finite observation. -/
def imageLaw {A C : Type} [Fintype C] (F : C → A) (p : C → ℝ) (y : A) :=
  ∑ x, if F x = y then p x else 0

/-- Input is uniquely specified by output and an arbitrary boundary tag. -/
def uniformFibres {A B C : Type} (F : C → A) (tag : C → B) :=
  Function.Bijective (fun x => (F x, tag x))

/-- Boolean words, with true encoding the negative sign. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- A contiguous subword starting at i. -/
def segment {n k : ℕ} (i : ℕ) (hi : i+k ≤ n) (x : Word n) : Word k :=
  fun j => x ⟨i+j.val,(Nat.add_lt_add_left j.isLt i).trans_le hi⟩

/-- The sliding rule takes the new bit XOR an arbitrary function of the r
preceding bits. In a product filter the function is a parity. -/
def sliding {r : ℕ} (g : Word r → Bool) (n : ℕ) (x : Word (n+r)) : Word n :=
  fun i => x ⟨i.val+r,Nat.add_lt_add_right i.isLt r⟩ ^^ g (segment i.val (Nat.add_le_add_right i.isLt.le r) x)

/-- Boundary data to be specified independently of the output. -/
def start (r n : ℕ) (x : Word (n+r)) : Word r :=
  segment 0 ((Nat.zero_add r).le.trans (Nat.le_add_left r n)) x

/-- A sign attached to a bit. -/
def pm (x : Bool) : ℤ := if x then -1 else 1

/-- The arbitrary earlier sites selected in a product whose last site is r. -/
def parity {r : ℕ} (D : Finset (Fin r)) (x : Word r) : Bool :=
  decide (∏ j ∈ D, pm (x j) = -1)

/-- Finite-dimensional probabilities of all contiguous words. -/
abbrev Process := (n : ℕ) → Word n → ℝ

/-- Every contiguous restriction of length k has the same k-word law. -/
def stationary (P : Process) :=
  (∀ n, law (P n)) ∧ ∀ n k i (hi : i+k ≤ n), imageLaw (segment i hi) (P n) = P k

/-- Word law seen through the length-(r+1) sliding rule. -/
def output {r : ℕ} (g : Word r → Bool) (P : Process) : Process :=
  fun n => imageLaw (sliding g n) (P (n+r))

/-- The normalized probability of the rarest n-word. -/
def least (P : Process) (n : ℕ) :=
  (univ : Finset (Word n)).inf' univ_nonempty (fun w => (2:ℝ)^n*P n w)

/-- Maximal mass of the fair law dominated on all finite cylinders. -/
def fairMass (P : Process) := ⨅ n, least P n

/-- Number of matches of a single symbol, scaled to have mean one. -/
def hit {A : Type} [Fintype A] (a b : A) : ℝ :=
  if b=a then Fintype.card A else 0

/-- Count a particular k-word on t consecutive disjoint blocks, ignoring r
extra letters. Each occurrence has weight 2^k. -/
def statistic {k : ℕ} (w : Word k) (t r : ℕ) (x : Word (t*k+r)) :=
  ∑ i : Fin t, hit w (segment (k*i.val) ((Nat.mul_succ k i.val).symm.le.trans
    ((Nat.mul_le_mul_left k i.isLt).trans ((Nat.mul_comm k t).le.trans (Nat.le_add_right _ r)))) x)

/-- Probability of each symbol under the uniform law. -/
def uniform {A : Type} [Fintype A] (_ : A) := (Fintype.card A:ℝ)⁻¹

/-- Fair independent binary signs. -/
def fair : Process := fun _ => uniform

/-- Mixture at the level of all cylinder probabilities. -/
def mix (a : ℝ) (P Q : Process) : Process :=
  fun n w => a * P n w + (1-a)* Q n w

/-- An atom functional is affine on stationary mixtures, has value one on
the fair process, and its contribution is present on every cylinder.
These are the only decomposition facts needed. -/
def atomRules (b : Process → ℝ) :=
  b fair = 1 ∧
  (∀ P, stationary P → 0 ≤ b P ∧ ∀ n w, b P * fair n w ≤ P n w) ∧
  ∀ a : ℝ, 0 ≤ a → a < 1 → ∀ Q, stationary Q →
    b (mix a fair Q) = a*b fair + (1-a)*b Q

/-- Shannon entropy in nats. -/
def entropy {A : Type} [Fintype A] (p : A → ℝ) := ∑ x, Real.negMulLog (p x)

/-- Block entropy in bits. -/
def bits (P : Process) (n : ℕ) := entropy (P n)/Real.log 2

/-- Entropy rate in bits per site. -/
def rate (P : Process) := limUnder atTop (fun n : ℕ => bits P n/(n:ℝ))

/-- Error of a rational majorant of the natural logarithm. -/
def logGap (u : ℝ) := (u-1)*(u+5)/(2*(2*u+1)) - Real.log u

/-- Marginal of the observations. -/
def marginal {B C : Type} [Fintype B] [Fintype C] (p : B × C → ℝ) :=
  imageLaw Prod.fst p

/-- Retain the future coordinate and merge pasts according to F. -/
def merge {A B C : Type} [Fintype B] [Fintype C] (F : B → A) (p : B × C → ℝ) :=
  imageLaw (fun z : B × C => (F z.1,z.2)) p

/-- Comparison law with the same fine marginal and the conditional future
probabilities estimated from the coarser observations. -/
def fitted {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (F : B → A)
    (p : B × C → ℝ) (z : B × C) :=
  marginal p z.1 / marginal (merge F p) (F z.1) * merge F p (F z.1,z.2)

/-- Conditional entropy of the future given the coarse observation minus
conditional entropy given the fine observation, in natural units. -/
def cost {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (F : B → A)
    (p : B × C → ℝ) :=
  entropy (merge F p) - entropy (marginal (merge F p)) - (entropy p - entropy (marginal p))

/-- Expected accuracy for a sign-valued response Y and a sign decision h.
The affine form also scores randomized decisions by their mean h. -/
def accuracy {B C : Type} [Fintype B] [Fintype C] (p : B × C → ℝ)
    (Y : C → ℝ) (h : B → ℝ) :=
  (1+∑ z, p z*(h z.1 * Y z.2))/2

/-- Bayes accuracy of the response using the first coordinate. -/
def best {B C : Type} [Fintype B] [Fintype C] (p : B × C → ℝ)
    (Y : C → ℝ) :=
  (1+∑ b, |∑ c, p (b,c)*Y c|)/2

/-- A deterministic tie-breaking rule. -/
def chooseSign {B C : Type} [Fintype C] (p : B × C → ℝ)
    (Y : C → ℝ) (b : B) : ℝ := if 0 ≤ ∑ c, p (b,c)*Y c then 1 else -1

/-- Split a word at n after the left endpoint. -/
def splitAt (n k : ℕ) (x : Word (n+k)) : Word n × Word k :=
  (segment 0 ((Nat.zero_add n).le.trans (Nat.le_add_right n k)) x, segment n le_rfl x)

/-- Keep the raw past up to the cut and observe the next k outputs. -/
def rawBlock {r : ℕ} (g : Word r → Bool) (n k : ℕ) (x : Word (n+k+r)) :
    Word (n+r) × Word k :=
  (segment 0 ((Nat.zero_add (n+r)).le.trans (Nat.add_le_add_right (Nat.le_add_right n k) r)) x,
    segment n le_rfl (sliding g (n+k) x))

/-- The joint law with n+r raw sites, followed by k output sites. -/
def rawLaw {r : ℕ} (g : Word r → Bool) (P : Process) (n k : ℕ) :=
  imageLaw (rawBlock g n k) (P (n+k+r))

/-- Observe n past outputs and k future outputs. -/
def blockLaw (P : Process) (n k : ℕ) :=
  imageLaw (splitAt n k) (P (n+k))

/-- Entropy of the unrecovered boundary conditional on n output symbols, in nats. -/
def loss {r : ℕ} (g : Word r → Bool) (P : Process) (n : ℕ) :=
  entropy (P (n+r)) - entropy (output g P n)

/-- The advantage of observing n+r raw signs over observing n outputs for
a response of the next k outputs. -/
def gain {r k : ℕ} (g : Word r → Bool) (P : Process) (Y : Word k → ℝ) (n : ℕ) :=
  best (rawLaw g P n k) Y - best (blockLaw (output g P) n k) Y

/-- Mean L¹ distance between the fine and coarse conditional block laws.
Multiplying by the fine marginal clears all row denominators. -/
def distance {r : ℕ} (g : Word r → Bool) (P : Process) (k n : ℕ) :=
  ∑ z, |rawLaw g P n k z-fitted (sliding g n) (rawLaw g P n k) z|

/-- A random variable X with finite law p, tested against every function. -/
def represents {Ω A : Type} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) (X : Ω → A) (p : A → ℝ) :=
  ∀ f : A → ℝ, Integrable (fun ω => f (X ω)) μ ∧ (∫ ω, f (X ω) ∂μ) = ∑ x, p x*f x

/-- Conditional mean in a finite probability table, extended by zero on null rows. -/
def rowMean {B C : Type} [Fintype B] [Fintype C] (p : B × C → ℝ) (Y : C → ℝ) (b : B) :=
  (∑ c, p (b,c)*Y c)/marginal p b

/-- The sigma field generated by observing U. -/
abbrev observed {Ω B : Type} (U : Ω → B) := MeasurableSpace.comap U ⊤

/-- Chronological sample of k sites, starting at i. -/
def sample {Ω : Type} (X : ℤ → Ω → Bool) (i : ℤ) (k : ℕ) (ω : Ω) : Word k :=
  fun j => X (i+j.val) ω

/-- Realize stationary word probabilities at every origin. -/
def realizes {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℤ → Ω → Bool)
    (P : Process) :=
  (∀ i, Measurable (X i)) ∧ ∀ i n, represents μ (sample X i n) (P n)

/-- An output indexed by its rightmost input site. -/
def signal {Ω : Type} {r : ℕ} (g : Word r → Bool) (X : ℤ → Ω → Bool)
    (i : ℤ) (ω : Ω) := X i ω ^^ g (sample X (i-r) r ω)

/-- Observations ending at time −1. -/
abbrev past {Ω : Type} (X : ℤ → Ω → Bool) (n : ℕ) := sample X (-(n:ℤ)) n

/-- The sigma field of the entire strict past. -/
abbrev pastField {Ω : Type} (X : ℤ → Ω → Bool) :=
  ⨆ n, observed (past X n)

/-- The response to a length-k output block starting at time 0. -/
def response {Ω : Type} {r k : ℕ} (X : ℤ → Ω → Bool) (g : Word r → Bool)
    (Y : Word k → ℝ) := Y ∘ sample (signal g X) 0 k

/-- Sign of the last output in the future block. -/
def lastSign (k : ℕ) (w : Word (k+1)) : ℝ := pm (w (Fin.last k))

/-- The signed monomial on a set of distinct integer sites. -/
def signs {Ω : Type} (X : ℤ → Ω → Bool) (S : Finset ℤ) (ω : Ω) : ℝ :=
  ∏ i ∈ S, (pm (X i ω):ℝ)

/-- Its amplitude counterpart. -/
def biases {Ω : Type} (H : ℤ → Ω → ℝ) (S : Finset ℤ) (ω : Ω) :=
  ∏ i ∈ S, H i ω

/-- The part of the intrinsic product-kernel assumption needed here, in
moment form. Conditional on m, a past event and all distinct future
signs factor. The environment is visible in the raw past. -/
def splitMoment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : ℤ → Ω → Bool) (H : ℤ → Ω → ℝ) :=
  m ≤ pastField X ∧ (∀ i, Measurable[m] (H i)) ∧ (∀ i ω, |H i ω| ≤ 1) ∧
  ∀ (n : ℕ) (E : Set Ω), MeasurableSet[observed (past X n)] E →
    ∀ (S : Finset ℤ), (∀ i ∈ S, 0 ≤ i) →
    μ[E.indicator (signs X S) | m] =ᵐ[μ] μ[E.indicator (fun _ => (1:ℝ)) | m] * biases H S

/-- A product filter with r earlier positions available, aimed at time k
with the last observable output at time −1. -/
def sites {r : ℕ} (D : Finset (Fin r)) (k : ℕ) : Finset ℤ :=
  insert (k:ℤ) (D.image fun i => (k:ℤ)-r+i.val)

/-- The pair at positive separation r. A negative lag is the same unordered pair. -/
def pairRule {r : ℕ} (hr : 0<r) : Word r → Bool := parity {⟨0,hr⟩}

/-- Optimal finite-past accuracy at gap k+1 for a fixed filter. -/
def success {r : ℕ} (P : Process) (g : Word r → Bool) (k n : ℕ) :=
  best (blockLaw (output g P) n (k+1)) (lastSign k)

/-- Dyadic shell with a prescribed prime residue class. -/
def shell (q a n : ℕ) :=
  {p ∈ Ioc (2^n) (2^(n+1)) | Nat.Prime p ∧ p ≡ a [MOD q]}

/-- Harmonic mass in one shell. -/
def primeWeight (q a n : ℕ) := ∑ p ∈ shell q a n, 1/(p:ℝ)

/-- Every positive difference divides the earlier endpoint and M. -/
def admissible (S : Finset ℕ) (M : ℕ) :=
  0 < M ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → j-i ∣ i ∧ j-i ∣ M

/-- Modulus with one copy of each necessary prime power. -/
def modulus (S : Finset ℕ) :=
  ((S ×ˢ S).filter (fun z => z.1<z.2)).lcm (fun z => z.2-z.1)

/-- The next pattern is obtained by translation and adjoining the origin. -/
def extendSet (S : Finset ℕ) (M : ℕ) := insert 0 (S.image fun i => M+i)

/-- Sum over the unordered pairs of sites in increasing order. -/
def pairs (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S with i < j, f i j

/-- Cost of pulling a simultaneous hit on one divisible difference back
to a pair at the desired lag, summed over all pairs. -/
def price (S : Finset ℕ) (M : ℕ) := pairs S (fun i j => (M:ℝ)/(j-i:ℕ))

/-- The arithmetic moment conditions used for one lag. In the clock
application x i is the amplitude at h i, B d is d times the indicator
of divisibility by d, α the one-site mean and τ the two-site mean. -/
def divisionData {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (x B : ℕ → Ω → ℝ) (α τ : ℝ) :=
  (∀ i, Measurable (x i)) ∧ (∀ i ω, x i ω ∈ Set.Icc 0 1) ∧
  (∀ d, 0<d → Integrable (B d) μ ∧ (∀ ω, 0 ≤ B d ω) ∧ (∫ ω, B d ω ∂μ)=1) ∧
  (∀ M d, 0<M → 0<d → d ∣ M → ∀ ω, B M ω ≤ (M:ℝ)/d*B d ω) ∧
  (∀ M i, 0<M → (∫ ω, x i ω*B M ω ∂μ)=α) ∧
  (∀ d i, 0<d → d ∣ i → (∫ ω, x i ω*x (i+d) ω*B d ω ∂μ)=τ)

/-- Absolute amplitudes on a progression indexed relative to a cut. -/
def lagSamples {Ω : Type} (H : ℤ → Ω → ℝ) (r k i : ℕ) (ω : Ω) :=
  |H ((k:ℤ)-r+r*i) ω|

/-- The clock data at each lag may live in a translated coordinate system.
The entropy identity uses the convention of bits per site. -/
def lagInputs {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℤ → Ω → ℝ) (Δ : ℝ) :=
  (∀ k : ℕ, Δ=1-(∫ ω, Real.binEntropy ((1+H k ω)/2) ∂μ)/Real.log 2) ∧
  ∀ (r k : ℕ), 0<r → ∃ B : ℕ → Ω → ℝ, divisionData μ (lagSamples H r k) B
    (∫ ω, |H k ω| ∂μ) (∫ ω, |H ((k:ℤ)-r) ω*H k ω| ∂μ)

/-- Squared norm of the weighted phase sum connecting two frequencies. -/
def peak {I A : Type} [Fintype I] (w : I → ℝ) (z : I → A → ℂ) (x y : A) :=
  Complex.normSq (∑ i, (w i:ℂ) * (conj (z i x) * z i y))

/-- Phase difference of rows on the spectral space. -/
def crossPhase {I A : Type} (z : I → A → ℂ) (u : I × I) (x : A) :=
  z u.1 x * conj (z u.2 x)

/-- Contribution of the averaged pair correlation matrix. -/
def energy {I : Type} [Fintype I] (w : I → ℝ) (R : I → I → ℝ) :=
  ∑ u : I × I, w u.1 * w u.2 * (R u.1 u.2)^2

/-- A real covariance matrix represented by unimodular phase functions
on a finite positive spectral measure. -/
def spectral {I A : Type} [MeasurableSpace A] (σ : Measure A)
    (z : I → A → ℂ) (R : I → I → ℝ) :=
  (∀ i x, ‖z i x‖=1) ∧
  (∀ u, Integrable (crossPhase z u) σ) ∧
  ∀ u : I × I, (∫ x, crossPhase z u x ∂σ)=(R u.1 u.2:ℂ)

/-- Inner product of two rows averaged over columns. -/
def rowDot {I J Ω : Type} [Fintype J] (v : J → ℝ) (F : I → J → Ω → ℝ)
    (u : I × I) (ω : Ω) := ∑ j, v j*(F u.1 j ω*F u.2 j ω)

/-- Pointwise rectangle with independent row and column weights. -/
def rectangle {I J Ω : Type} [Fintype I] [Fintype J] (w : I → ℝ) (v : J → ℝ)
    (F : I → J → Ω → ℝ) (ω : Ω) :=
  ∑ u : I × I, w u.1 * w u.2 * rowDot v F u ω ^ 2

/-- Every nonempty product of signs is obtained by taking the final
coordinate and multiplying by an arbitrary subset of earlier coordinates. -/
theorem Results.sliding_product  (D : Finset (Fin r)) (x : Word (n+r)) (i : Fin n) :
    pm (sliding (parity D) n x i) =
      pm (x ⟨i.val+r,Nat.add_lt_add_right i.isLt r⟩) * ∏ j ∈ D, pm (x ⟨i.val+j.val,Nat.add_lt_add i.isLt j.isLt⟩) := by sorry

/-- The output and the first r signs are in exact bijection with the input.
This works for nonlinear rules as well as products. -/
theorem Results.uniform_sliding  (g : Word r → Bool) (n : ℕ) :
    uniformFibres (sliding g n) (start r n) := by sorry

/-- There are 2^r lifts of every length-n output. -/
theorem Results.lift_count  (g : Word r → Bool) (n : ℕ) (y : Word n) :
    #{x : Word (n+r) | sliding g n x=y} = 2^r := by sorry

/-- Stationarity is preserved by any of the sliding observations. -/
theorem Results.output_stationary {P : Process}  (hp : stationary P) (g : Word r → Bool) :
    stationary (output g P) := by sorry

/-- Refinement of cylinders makes the smallest normalized frequency decrease. -/
theorem Results.least_decreasing {P : Process}  (hp : stationary P) : Antitone (least P) := by sorry

/-- The limit in the Bernoulli mass formula, with domination defined on all words. -/
theorem Results.mass_limit {P : Process}  (hp : stationary P) : Tendsto (least P) atTop (𝓝 (fairMass P)) := by sorry

/-- Maximality, including attainment. -/
theorem Results.maximal {P : Process}  (hp : stationary P) (a : ℝ) :
    a ≤ fairMass P ↔ ∀ n, covers (P n) a := by sorry

/-- Variance identity for the normalized word count on disjoint intervals. -/
theorem Results.statistic_variance  (w : Word k) (t r : ℕ) :
    ∑ x, ((t:ℝ)-statistic w t r x)^2 =
      (Fintype.card (Word (t*k+r)):ℝ)*t*((2:ℝ)^k-1) := by sorry

/-- Finite reverse estimate expressed using only least word probabilities. -/
theorem Results.rarest {P : Process}  (hp : stationary P) (g : Word r → Bool) (k : ℕ) (ht : 0 < t)
    (ha : a ≤ least (output g P) (t*k)) (hw : least P k ≤ a) :
    (t:ℝ)*(a-least P k)^2 ≤ a^2*2^r*(2^k-1) := by sorry

/-- All cylinder lower bounds are reflected by the observation. No ergodic
decomposition theorem or entropy identity is used. -/
theorem Results.all_lengths {P : Process}  (hp : stationary P) (g : Word r → Bool)
    (ha : ∀ n, covers (output g P n) a) : ∀ k, covers (P k) a := by sorry

/-- Invariance under every binary right-permutative rule, including nonlinear ones. -/
theorem Results.mass_invariant {P : Process}  (hp : stationary P) (g : Word r → Bool) :
    fairMass (output g P) = fairMass P := by sorry

/-- Rarest normalized product words recover the input's entire dominated
fair mass. -/
theorem Results.product_mass {P : Process}  (hp : stationary P) (D : Finset (Fin r)) :
    Tendsto (least (output (parity D) P)) atTop (𝓝 (fairMass P)) := by sorry

/-- Stationarity of the uniform word family. -/
theorem Results.fair_stationary  : stationary fair := by sorry

/-- Cylinder domination gives an exact decomposition with stationary residual. -/
theorem Results.split_fair {P : Process}  (hp : stationary P) (ha : a ≤ fairMass P) (hh : a < 1) :
    ∃ Q, stationary Q ∧ P = mix a fair Q := by sorry

/-- The fair atom in any decomposition obeying the standard affine rules is
the limit of the rarest normalized frequencies. -/
theorem Results.atom_mass {P : Process}  {β : Process → ℝ} (hb : atomRules β) (hp : stationary P) :
    β P = fairMass P := by sorry

/-- A deterministic observation never increases entropy. -/
theorem Results.entropy_observe {A C : Type} [Fintype A] [Fintype C] {p : C → ℝ} (F : C → A) (hp : law p) :
    entropy (imageLaw F p) ≤ entropy p := by sorry

/-- The entropy cost of the missing boundary is at most r bits. -/
theorem Results.boundary {P : Process}  (hp : stationary P) (g : Word r → Bool) (n : ℕ) :
    bits (output g P) n ≤ bits P (n+r) ∧ bits P (n+r) ≤ bits (output g P) n+r := by sorry

/-- The entropy-rate limit exists for every stationary word family. -/
theorem Results.rate_limit {P : Process}  (hp : stationary P) :
    Tendsto (fun n : ℕ => bits P n/(n:ℝ)) atTop (𝓝 (rate P)) := by sorry

/-- The filter preserves the entropy rate in bits, for arbitrary stationary
binary inputs and arbitrary nonlinear boundary rules. -/
theorem Results.rate_invariant {P : Process}  (hp : stationary P) (g : Word r → Bool) :
    rate (output g P) = rate P := by sorry

/-- A global rational upper bound with fourth-order contact at one. -/
theorem Results.log_majorant  (hx : 0 < a) : Real.log a ≤ (a-1)*(a+5)/(2*(2*a+1)) := by sorry

/-- Sharp Pinsker inequality in nats. Absolute continuity is required
only on the positive atoms of the first law. -/
theorem Results.pinsker  {A : Type} [Fintype A] {p q : A → ℝ}
    (hp : law p) (hq : law q) (hs : ∀ i, 0 < p i → 0 < q i) :
    (∑ i, |p i-q i|)^2 ≤ 2*((∑ i, -p i*Real.log (q i))-entropy p) := by sorry

/-- Conditional mutual information controls the entire probability table. -/
theorem Results.table_pinsker {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {p : B × C → ℝ} (hp : law p) (F : B → A) :
    (∑ x, |p x-fitted F p x|)^2 ≤ 2*cost F p := by sorry

/-- The maximum is attained for every table, including empty observation rows. -/
theorem Results.attainment {B C : Type} [Fintype B] [Fintype C] (p : B × C → ℝ) (Y : C → ℝ) :
    accuracy p Y (chooseSign p Y) = best p Y := by sorry

/-- Information cannot hurt the best decision. -/
theorem Results.decision_order {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (p : B × C → ℝ) (F : B → A) (Y : C → ℝ) :
    best (merge F p) Y ≤ best p Y := by sorry

/-- Information loss in nats controls squared loss in Bayes accuracy. -/
theorem Results.accuracy_cost {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {p : B × C → ℝ} {Y : C → ℝ} (hp : law p) (F : B → A) (hy : ∀ c, |Y c| ≤ 1) :
    2*(best p Y-best (merge F p) Y)^2 ≤ cost F p := by sorry

/-- The information gap is exactly the drop in the unknown boundary entropy. -/
theorem Results.exact_drop {P : Process}  (hp : stationary P) (g : Word r → Bool) (n k : ℕ) :
    cost (sliding g n) (rawLaw g P n k)=loss g P n-loss g P (n+k) := by sorry

/-- Loss is monotone even if the output is highly non-Markovian. -/
theorem Results.loss_decreases {P : Process}  (hp : stationary P) (g : Word r → Bool) :
    Antitone (loss g P) := by sorry

/-- A bound on the sum over all past lengths of the squared mean L¹ error
in approximating the raw conditional future by its output-past counterpart. -/
theorem Results.distance_series {P : Process}  (hp : stationary P) (g : Word r → Bool) (k : ℕ) :
    Summable (fun n => distance g P k n ^ 2) ∧
    ∑' n, distance g P k n ^ 2 ≤ 2*k*(r*Real.log 2) := by sorry

/-- Uniformly over bounded, even length-dependent, responses, the square
losses in Bayes success are summable with an explicit total. -/
theorem Results.gain_series {P : Process} {Y : ℕ → Word k → ℝ} (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1) :
    Summable (fun n => gain g P (Y n) n ^ 2) ∧
    ∑' n, gain g P (Y n) n ^ 2 ≤ k*(r*Real.log 2)/2 := by sorry

/-- A finite set of lengths on which the discrepancy reaches ε can never
contain more than k r log(2)/(2 ε²) elements. -/
theorem Results.bad_lengths {P : Process} {Y : ℕ → Word k → ℝ} (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1)
    (s : Finset ℕ) (ha : 0 < a) (hs : ∀ n ∈ s, a ≤ gain g P (Y n) n) :
    (s.card:ℝ) ≤ k*(r*Real.log 2)/2/a^2 := by sorry

/-- Transfer of a limiting prediction formula without a rate hypothesis. -/
theorem Results.transfer {P : Process} {Y : ℕ → Word k → ℝ} (hp : stationary P) (g : Word r → Bool) (hy : ∀ n c, |Y n c| ≤ 1)
    (hr : Tendsto (fun n => best (rawLaw g P n k) (Y n)) atTop (𝓝 a)) :
    Tendsto (fun n => best (blockLaw (output g P) n k) (Y n)) atTop (𝓝 a) := by sorry

/-- The Bayes formula written as an integral of an absolute conditional mean. -/
theorem Results.bayes {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {B C : Type} [Fintype B] [Fintype C] {p : B × C → ℝ} {U : Ω → B} {V : Ω → C} (hp : law p) (hu : represents μ (fun ω => (U ω,V ω)) p)
    (hl : observed U ≤ m₀) (Y : C → ℝ) :
    best p Y=(1+∫ ω, |μ[(Y ∘ V) | observed U] ω| ∂μ)/2 := by sorry

/-- The entire raw past and the entire filtered past give almost surely
identical conditional predictions for every bounded future-block response.
Taking all word indicators identifies the two conditional distributions. -/
theorem Results.same_prediction {P : Process} {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} (hp : stationary P) (hx : realizes μ X P)
    (g : Word r → Bool) {Y : Word k → ℝ} (hy : ∀ c, |Y c| ≤ 1) :
    μ[response X g Y | pastField X] =ᵐ[μ] μ[response X g Y | pastField (signal g X)] := by sorry

/-- Optimal finite-past success converges to the formula computed from the
raw past, even though only outputs enter the finite decision. -/
theorem Results.prediction_limit {P : Process} {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} (hp : stationary P) (hx : realizes μ X P)
    (g : Word r → Bool) {Y : Word k → ℝ} (hy : ∀ c, |Y c| ≤ 1) :
    Tendsto (fun n => best (blockLaw (output g P) n k) Y) atTop
      (𝓝 ((1+∫ ω, |μ[response X g Y | pastField X] ω| ∂μ)/2)) := by sorry

/-- The specialization to the last output, at a prediction gap of k+1. -/
theorem Results.predict_sign {P : Process} {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} (hp : stationary P) (hx : realizes μ X P) (g : Word r → Bool) (k : ℕ) :
    Tendsto (fun n => best (blockLaw (output g P) n (k+1)) (lastSign k)) atTop
      (𝓝 ((1+∫ ω, |μ[(fun w => (pm (signal g X k w):ℝ)) | pastField X] ω| ∂μ)/2)) := by sorry

/-- Conditional on the entire raw past the product of any distinct future
signs has conditional expectation equal to the corresponding bias product. -/
theorem Results.raw_future {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} {S : Finset ℤ} (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (hS : ∀ i ∈ S, 0 ≤ i) :
    μ[signs X S | pastField X] =ᵐ[μ] biases H S := by sorry

/-- The cut is between −1 and 0. Known sites contribute signs and the
remaining sites contribute their conditional biases. -/
theorem Results.raw_cut {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hx : realizes μ X P) (hk : splitMoment μ m X H) (S : Finset ℤ) :
    μ[signs X S | pastField X] =ᵐ[μ] signs X {i ∈ S | i < 0} * biases H {i ∈ S | 0 ≤ i} := by sorry

/-- The conditional prediction formula, pulled back to the sign system. -/
theorem Results.predicted_product {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (D : Finset (Fin r)) (k : ℕ) :
    μ[signs X (sites D k) | pastField (signal (parity D) X)] =ᵐ[μ]
      signs X {i ∈ sites D k | i < 0} * biases H {i ∈ sites D k | 0 ≤ i} := by sorry

/-- The limiting success for every nonempty finite product, including
singletons, when the structural input holds. -/
theorem Results.product_limit {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (D : Finset (Fin r)) (k : ℕ) :
    Tendsto (success P (parity D) k) atTop
      (𝓝 ((1+∫ ω, |biases H {i ∈ sites D k | 0 ≤ i} ω| ∂μ)/2)) := by sorry

/-- All nonempty products have the same one-step success under the kernel. -/
theorem Results.one_step {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (D : Finset (Fin r)) :
    Tendsto (success P (parity D) 0) atTop (𝓝 ((1+∫ ω, |H 0 ω| ∂μ)/2)) := by sorry

/-- The two branches of the single-lag formula. The gap is k+1 and all
amplitude indices are in coordinates relative to the cut. -/
theorem Results.pair_limit {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} (hp : stationary P) (hx : realizes μ X P) (hk : splitMoment μ m X H)
    (hr : 0 < r) (k : ℕ) :
    Tendsto (success P (pairRule hr) k) atTop
      (𝓝 ((1 + if r ≤ k then ∫ ω, |H ((k:ℤ)-r) ω * H k ω| ∂μ
        else ∫ ω, |H k ω| ∂μ)/2)) := by sorry

/-- Prime harmonic mass diverges on each reduced progression. -/
theorem Results.divergent {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ¬Summable (primeWeight q a) := by sorry

/-- No bound can hold on all finite sets of the indicated primes. -/
theorem Results.unbounded_prime_mass {q a : ℕ} [NeZero q] (ha : a.Coprime q) (b : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≡ a [MOD q]) ∧ b < ∑ p ∈ S, 1/(p:ℝ) := by sorry

/-- If the covariance with every prime-divisibility test in one reduced
class is a fixed discrepancy divided by p, then the discrepancy vanishes. -/
theorem Results.zero_discrepancy {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {q a : ℕ} {g : ℕ → Ω → ℝ} {f : Ω → ℝ} [NeZero q] (ha : a.Coprime q) (hf : MemLp f 2 μ)
    (hg : ∀ p, Nat.Prime p → MemLp (g p) 2 μ)
    (hv : ∀ p, Nat.Prime p → ∀ l, Nat.Prime l →
      (∫ ω, g p ω*g l ω ∂μ) ≤ if p=l then 1/(p:ℝ) else 0)
    (hm : ∀ p, Nat.Prime p → p ≡ a [MOD q] → (∫ ω, f ω*g p ω ∂μ)=d*(1/(p:ℝ))) :
    d=0 := by sorry

/-- The only constraints on the normalized conditional means under
nonunit dilation are conservation of the total and division of a common
factor. All unit classes are tested against the class of 1. -/
theorem Results.residue_induction {c : ℕ → ℕ → ℝ} {α : ℝ}
    (ht : ∀ q, 0 < q → (∑ a ∈ range q, c q a)=q*α)
    (hd : ∀ q a d, 0 < q → 0 < d → d ∣ q → d ∣ a → c q a=c (q/d) (a/d))
    (hu : ∀ q a, 0 < q → a.Coprime q → c q a=c q 1) (q a : ℕ) (hq : 0 < q) :
    c q a=α := by sorry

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
    (q a : ℕ) (hq : 0 < q) : c q a=α := by sorry

/-- Existence of patterns of arbitrary size, including the empty pattern. -/
theorem Results.patterns  (k : ℕ) : ∃ S : Finset ℕ, S.card=k ∧ admissible S (modulus S) := by sorry

/-- The full family of affine lower bounds for the number of pairs holds
for fractional visits in [0,1], without a threshold or randomization. -/
theorem Results.fractional  (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 1) (S : Finset ℕ) (m : ℕ) :
    m*(∑ i ∈ S, x i) - (m:ℝ)*(m+1)/2 ≤ pairs S (fun i j => x i*x j) := by sorry

/-- The entropy deficit itself is a lower bound on mean absolute amplitude. -/
theorem Results.absolute_deficit {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {Δ : ℝ} (H : Ω → ℝ) (hh : Measurable H) (hb : ∀ ω, |H ω| ≤ 1)
    (he : Δ=1-(∫ ω, Real.binEntropy ((1+H ω)/2) ∂μ)/Real.log 2) :
    Δ ≤ ∫ ω, |H ω| ∂μ := by sorry

/-- Threshold-free recurrence with all integer tangents and exact pair prices. -/
theorem Results.quantitative {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {S : Finset ℕ} {M : ℕ} {Δ α τ : ℝ} {x B : ℕ → Ω → ℝ} (hd : divisionData μ x B α τ) (hs : admissible S M)
    (hα : Δ ≤ α) (m : ℕ) :
    m*(S.card*Δ)-(m:ℝ)*(m+1)/2 ≤ price S M*τ := by sorry

/-- Any k with k Δ strictly greater than one suffices. -/
theorem Results.strict_bound {Ω : Type} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {S : Finset ℕ} {M : ℕ} {Δ α τ : ℝ} {x B : ℕ → Ω → ℝ} (hd : divisionData μ x B α τ) (hs : admissible S M)
    (hα : Δ ≤ α) (hk : 1 < S.card*Δ) :
    0 < (S.card*Δ-1)/price S M ∧ (S.card*Δ-1)/price S M ≤ τ := by sorry

/-- A fixed advantage works for every lag and every gap. The required
length of past may depend on both. The kernel, entropy and arithmetic
inputs are explicit assumptions. -/
theorem Results.uniform_prediction {P : Process} {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → Bool} {H : ℤ → Ω → ℝ} {Δ : ℝ} (hp : stationary P) (hx : realizes μ X P)
    (hk : splitMoment μ m X H) (hl : lagInputs μ H Δ) (hd : 0 < Δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r k : ℕ) (hr : 0 < r),
      ∀ᶠ n in atTop, 1/2+ε < success P (pairRule hr) k n := by sorry

/-- The averaged squared correlations dominate the sum of squared atom
masses over every finite set of frequencies, without a limiting argument. -/
theorem Results.all_atoms {I A : Type} [Fintype I] {w : I → ℝ} {z : I → A → ℂ} {R : I → I → ℝ} {mA : MeasurableSpace A} {σ : Measure A} [MeasurableSingletonClass A] (hs : spectral σ z R) (hw : law w)
    (E : Finset A) : ∑ x ∈ E, (σ.real {x})^2 ≤ energy w R := by sorry

/-- The row formula is the independent four-corner average. -/
theorem Results.four_corners {I J Ω : Type} [Fintype I] [Fintype J] (w : I → ℝ) (v : J → ℝ) (F : I → J → Ω → ℝ) (ω : Ω) :
    rectangle w v F ω =
      ∑ a, ∑ b, ∑ j, ∑ l, w a*w b*v j*v l*(F a j ω*F a l ω*F b j ω*F b l ω) := by sorry

/-- Averaging the two rows in a common column, then squaring and integrating,
dominates the squared component correlation. -/
theorem Results.energy_le_rectangle {I J Ω : Type} [Fintype I] [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {w : I → ℝ} {v : J → ℝ} {F : I → J → Ω → ℝ} {R : I → I → ℝ} (hw : law w) (hv : law v) (hF : ∀ i j, Measurable (F i j))
    (hb : ∀ i j ω, |F i j ω| ≤ 1)
    (hc : ∀ i l j, (∫ ω, F i j ω*F l j ω ∂μ) = R i l) :
    energy w R ≤ ∫ ω, rectangle w v F ω ∂μ := by sorry

/-- The rectangle sees the sum of all squared atomic masses of a component.
Rows and columns may use different laws, at any finite scale. -/
theorem Results.spectral_rectangle {I J Ω : Type} [Fintype I] [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {w : I → ℝ} {v : J → ℝ} {F : I → J → Ω → ℝ} {R : I → I → ℝ} {A : Type} {z : I → A → ℂ} {mA : MeasurableSpace A} [MeasurableSingletonClass A] {σ : Measure A} (hs : spectral σ z R) (hw : law w) (hv : law v)
    (hF : ∀ i j, Measurable (F i j)) (hb : ∀ i j ω, |F i j ω| ≤ 1)
    (hc : ∀ i l j, (∫ ω, F i j ω*F l j ω ∂μ) = R i l) :
    Summable (fun x => (σ.real {x})^2) ∧
    ∑' x, (σ.real {x})^2 ≤ ∫ ω, rectangle w v F ω ∂μ := by sorry

/-- Local compatibility of two different phase hypotheses for the cyclic
template +,+,−,random forces opposite phases and a global negation. -/
theorem Results.phase_test  :
    ∀ j k : Fin 4, ∀ c : Bool, j ≠ k →
      (∀ i : Fin 4, (j.val+i.val)%4 ≠ 3 → (k.val+i.val)%4 ≠ 3 →
        decide ((k.val+i.val)%4=2) = (decide ((j.val+i.val)%4=2) ^^ c)) →
      (j.val+2)%4=k.val ∧ c=true := by sorry

/-- For an adjacent-product past of length at least three, ambiguity of
the phase forces every random input site in the past to be negative. -/
theorem Results.ambiguous  (x y : ℕ → Bool) (j k : Fin 4) (hn : 3 ≤ n) (hd : j ≠ k)
    (hx : ∀ i ≤ n, (j.val+i)%4 ≠ 3 → x i=decide ((j.val+i)%4=2))
    (hy : ∀ i ≤ n, (k.val+i)%4 ≠ 3 → y i=decide ((k.val+i)%4=2))
    (he : ∀ i < n, (x i ^^ x (i+1)) = (y i ^^ y (i+1))) :
    (j.val+2)%4=k.val ∧ ∀ i ≤ n, x i=decide (2 ≤ (j.val+i)%4) := by sorry

/-- Cancellation within a two-phase ambiguous word loses the smaller of
the absolute signed masses when the optimal signs disagree. -/
theorem Results.overlap_cost  (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (|a|+|-b|-|a-b|)/2=min a b := by sorry

end
end BernoulliComponents
end

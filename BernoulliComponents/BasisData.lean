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

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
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

end
end BernoulliComponents
end

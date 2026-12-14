# Proof coverage and research log

The [source concordance](concordance.md) fixes all 13 numbered statements to [Zenodo 24578887](https://doi.org/10.5281/zenodo.24578887). The two branches of prediction use gap $N=k+1$ and positive lag $r=|h|$. The signal is indexed by the rightmost sign in the product. Translating the entire picture to put the cut between $-1$ and $0$ makes the amplitude indices $k-r$ and $k$.

## Changes proposed for a future edition

* Prove equality of the conditional future laws by a finite entropy identity. It gives a summable square bound even for nonlinear right-permutative binary rules. The [proof and example](finite-pasts.md) distinguish the finite comparison from the excess entropy relative to the infinite optimum. The explicit finite-past loss formula in Example 3.2 explains both printed fractions and extends them to all lengths at least three.
* Use absolute amplitudes directly in the uniform recurrence argument. The [recurrence note](recurrence.md) gives the proof, the choices of parameters, a streamlined independence argument and an exhaustive search in reciprocal coordinates. Its denominator is the sum of the individual division costs. The numerical optima concern that particular class of constructions. They carry no claim of optimality for the dynamical problem.
* Recover dominated fair mass by a finite variance argument. If $d_k(X)\le a\le d_{tk}(Y)$ then
  $t(a-d_k(X))^2\le a^2 2^r(2^k-1)$.
  Count matches of a least-probable word on $t$ disjoint blocks with weight $2^k$ per match. The uniform mean is $t$ and the variance is $t(2^k-1)$. The minimum over the $2^r$ possible boundary values has squared deviation bounded by the sum of all their squared deviations. Its input expectation is bounded using only stationarity. The bound follows by Cauchy–Schwarz. The conclusion on cylinder domination needs neither entropy nor ergodic decomposition.
* Retain all spectral atoms in the lower bound for the rectangle. On one component let $R_{ij}$ be the expected product in any common column of rows $i,j$. For row weights $w_i$ and any column law, Jensen gives a lower bound $\sum_{i,j}w_iw_j R_{ij}^2$. In the spectral representation this equals
  $$
  \int\!\!\int\left|\sum_i w_i\overline{z_i(x)}z_i(y)\right|^2\,d\sigma(y)\,d\sigma(x).
  $$
  The phases have modulus one. Keeping the finite atomic diagonal and then taking a supremum gives $\sum_x\sigma(\{x\})^2$. The paper keeps only the square of the largest atom. This argument gives a strict improvement when there are at least two atoms. For prime rows take $z_i(x)=e(p_i x)$. The calculation in `spectral_rectangle` allows arbitrary finite laws on the two sides. Integrating it over the ergodic components is an external step.

No contradiction with a printed formula has been established. These are proposed refinements. A claim of priority would require a literature review.

## Exact scope by source statement

| Source | Lean result and remaining work |
|---|---|
| Theorem 1.1 | `pair_limit` gives both limits on stationary two-sided realizations with `splitMoment`. `uniform_prediction` also assumes `lagInputs`. It proves eventual strict advantage for each lag and gap with one common positive margin. The arithmetic derivation of the inputs and the equivalent nilfactor test are open. |
| Theorem 1.2 | `mass_limit` and `atom_mass` give the rarest-word expression, with `atomRules` for a proposed decomposition weight. No proof that the only possible atom is fair, or of the spectral characterizations. |
| Theorem 2.1 | The needed mixed moments and past visibility are stated as `splitMoment`. They are not deduced from logarithmic averaging. The entropy representation is an input to `lagInputs`. |
| Proposition 2.2 | The finite-order conditional law needs the nilfactor projection argument below. No finite-order independence is inferred from the table computations. |
| Lemma 2.3 | Open. Requires the prescribed-class progression measure, invariant vertical actions at each step, and a valid passage from nilsystems to factors. |
| Proposition 3.1 | `same_prediction` proves equality almost surely for every bounded block response on any stationary realization. `predicted_product` and `product_limit` deduce the asserted product formulas under the mixed-moment input. The long-gap nilprojection identification remains external. |
| Lemma 3.3 | `clock_independent` proves the independence step given the total, common-divisor and prime covariance identities. `patterns`, `quantitative` and `strict_bound` give stronger counting under `divisionData`. The realization of these moment identities by the profinite system is open. |
| Proposition 4.1 | `maximal`, `mass_limit`, `mass_invariant` and `rate_invariant` are unconditional for stationary word laws. `atom_mass` identifies the quantity for any weight satisfying the displayed decomposition properties. A measure-theoretic construction of the ergodic decomposition is outside this development. |
| Theorem 5.1 | Open. The quartic bound and its conditioning by $1-b$ need the mask and transfer argument. The related [quartic formalization](https://github.com/Vulkin-prog/quartic-liouville-below-half-lean) proves finite inequalities under explicit hypotheses. It does not establish this application. |
| Lemma 5.2 | Open. The pointwise and $L^p$ maximal frequency limits would require the componentwise spectral and uniform Wiener–Wintner arguments. |
| Lemma 5.3 | Open. The vertical reduction of the discrete projection and the four-site identity are independent of the matrix estimate here. |
| Theorem 6.1 | `four_corners` and `spectral_rectangle` give a stronger lower bound for each component given its spectral representation and stationary correlations. The reverse inequality in the vanishing criterion needs further prime estimates. The identification with the quartic observable is open. |
| Proposition 6.2 | Open. Requires a joint limiting law, fixed-scale and two-scale comparisons for all masks, and the uniform passage to the two-parameter limit. |

## Verification boundaries

The hypotheses `realizes` express all contiguous distributions against all real-valued tests on a finite alphabet, at every integer origin. The condition `stationary` is a property of the corresponding cylinder array. Conditional expectations are Mathlib conditional expectations on the underlying probability space. Values on null rows in `rowMean` are set by real division by zero and never influence the expectations.

The logarithmic system, its Host–Kra factors and the progression-space disintegration constitute shared dependencies for several sections. Substituting a fresh axiom asserting these objects would make the scope misleading. They have therefore been left visible as inputs or as open items. The named comparison targets from the [challenge](../Challenge.lean) are the precise statements verified, including all their binders. The [finite counts](optimal.json) and the [worked example](example.json) use Python integer or rational arithmetic. They are corroboration outside the kernel.

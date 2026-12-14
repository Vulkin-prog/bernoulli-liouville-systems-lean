# Uniform prediction with a smaller denominator and optimal coefficients for two to nine sites

The aim is a larger guaranteed advantage. The quantity made smaller is the denominator. All claims below are relative to the time and division identities of the paper. The identification of a Liouville system with such data is separate.

## From one-site information to recurrence

Write $\Delta=1-h_\mu(T)$ in bits and $u=\mathbb E|H|$. The chords of binary entropy on the two half intervals give $u\ge\Delta$, as proved by `entropy_chord` and `absolute_deficit`. Use the actual heights $x_i=|H_{hi}|$ in place of hits above a chosen threshold. Write $\tau=\mathbb E|H_0 H_h|$ and $B_d=d\,1_{d\mid J}$. The assumptions `divisionData` are normalized for these weights.

The independence of one-site marks from the clock can be verified on prime tests. For a mark $W$ preserved by division, put $c(q,a)=q\mathbb E[W1_{J\equiv a\bmod q}]$. For a reduced class $a$ use the test $f=qW1_{J\equiv a\bmod q}$ and $g_p=1_{p\mid J}-1/p$. For $p\equiv a\bmod q$, division gives $\int f g_p=(c(q,1)-c(q,a))/p$. The centered prime tests are orthogonal under Haar and have variance at most $1/p$. Expanding the square of $f-(c(q,1)-c(q,a))\sum_{p\in S} g_p$ proves the required Bessel estimate. The prime reciprocal sum diverges by dyadic summation of Mathlib's theorem in progressions. Consequently the reduced classes have the same mark. For a nonunit class, division by $d=(q,a)$ gives $c(q,a)=c(q/d,a/d)$. Induction on $q$ determines all nonunit values. Conservation of the total over the $q$ classes then determines the common unit value. This avoids a transitivity argument and inclusion-exclusion. See `clock_independent` for the exact covariances assumed at the start of the argument.

Take $k$ distinct nonnegative sites $a_1<\dots<a_k$. Each positive difference $d=a_j-a_i$ must divide $a_i$ and $M$. With this divisibility, a shift through $h a_i$ preserves the event $d\mid J$. Division gives $\mathbb E[B_d x_{a_i}x_{a_j}]=\tau$. Since $B_M\le (M/d)B_d$, the same product weighted by $B_M$ has mean at most $M\tau/d$.

For every integer $m\ge0$ and all $y_i\in[0,1]$ one has
$$
 \sum_{i<j}y_i y_j\ \ge\ m\sum_i y_i-\frac{m(m+1)}2 .
$$
On vertices this is $\binom z2-mz+m(m+1)/2=(z-m)(z-m-1)/2\ge0$. The expression is affine separately in each variable. The Lean proof `fractional` interpolates at the first coordinate by induction. The expectation with weight $B_M$ and the bound above give
$$
 P\,\tau \ge mk\Delta-\frac{m(m+1)}2,\qquad
 P=\sum_{i<j} \frac{M}{a_j-a_i}.
$$
Here $m$ can also be optimized, for example by taking $\lfloor k\Delta\rfloor$. For $m=1$, $k\Delta>1$ suffices. As $\tau\le u$, the long-gap advantage $\tau/2$ gives a floor in both regimes. Positive patterns of every size exist by `patterns`. The same proof applied to hit indicators supplies the strengthened version of Lemma 3.3 with its original $\alpha$.

For example, at $\Delta=1/4$ five sites $\{0,6,8,9,12\}$ and $M=72$ yield $P=221$. The full-past advantage is at least $1/1768$ at every lag and gap, under the hypotheses above. The displayed choice in the paper would use sixteen sites. There is no claim that $1/1768$ is optimal over stationary systems.

## Optimizing the denominator

The optimization here is for the class in Lemma 3.3, so $a_1=0$. The search and its optimality argument are external to Lean. The generic recurrence inequality and the existence of patterns in every size are proved in Lean.

Write $b=M/a_i$ for each positive site. This is integral since differences from zero divide $M$. For any two such entries $b<c$ the divisibility becomes $c-b\mid b$, and conversely every finite set of positive integers satisfying these pair conditions gives a pattern by taking $M$ to be their least common multiple. Indeed the two endpoints divided by their difference are $c/(c-b)$ and $b/(c-b)$. The price depends only on the reciprocal entries,
$$
 P=\sum_{b\in B} b+\sum_{b<c}\frac{bc}{c-b}.
$$
Let $t=k-1$ and $a=\min B$. Each pair costs at least $2a$ because $c\le 2b$. Hence $P\ge at^2$. [The first search](../scripts/prices.py) checks all possibilities with $a\le 20000$ by appending $a$ plus a divisor of $a$ and testing all previous entries. Its simple lower bound suffices to certify the minima up to $k=7$.

For a complete search in larger sizes, write the other entries as $a(1+1/u)$ for distinct positive integers $u$ dividing $a$. For $u<v$ the additional condition is
$$
 v-u \mid u(v+1) \quad\Longleftrightarrow\quad v-u\mid u(u+1).
$$
Thus after fixing the least $u$, every other parameter is obtained by adding a divisor of $u(u+1)$. For fixed parameters $U$ the cost is proportional to $a$, which must be a multiple of $\operatorname{lcm} U$. Its least value is attained with equality. The pair involving $a$ and $a(1+1/u)$ costs $a(u+1)$. In particular $P>u^2$ for each $u$ and
$$
 P\ge a\left(t^2+\sum_{u\in U}(u-1)\right).
$$
[The second search](../scripts/optimal.py) uses the current upper bound to limit $u$ by its integer square root. In an increasing partial list the missing parameters can be replaced by consecutive integers starting at the next candidate to obtain a lower bound. The current least common multiple can only increase. These are all the pruning rules. The size-nine starting bound was found by running the same search with a ceiling of $10^{12}$. The final run recovers a witness from the numerical ceiling alone.

| Number of sites | Minimum $P$ | Increasing reciprocal entries |
|---:|---:|---|
| 2 | 1 | 1 |
| 3 | 5 | 1, 2 |
| 4 | 31 | 2, 3, 4 |
| 5 | 221 | 6, 8, 9, 12 |
| 6 | 4,253 | 40, 45, 48, 50, 60 |
| 7 | 129,413 | 210, 216, 220, 224, 225, 240 |
| 8 | 55,144,081 | 19008, 19305, 19360, 19404, 19440, 19602, 19800 |
| 9 | 63,261,004,529 | 552720, 552825, 552960, 553000, 553014, 553140, 553280, 554400 |

The [machine-readable output](optimal.json) includes the original integer sites, moduli and direct checks in both coordinate systems. The minimization concerns the coefficient for the indicated class of configurations. It leaves open improvements obtained by combining different pair inequalities or by using additional clock information.

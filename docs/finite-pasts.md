# A finite-past refinement and the four-phase example

## Comparison at the same cut

Index the raw signs by their times. A right-permutative rule of width $r$ reads $r+1$ sites and emits a bit indexed by the last of them. Its local form in the code is the new bit XOR an arbitrary Boolean function of the previous $r$. Every nonempty product is of this form. With the cut between $-1$ and $0$, take the last $n+r$ raw signs, the last $n$ output signs, and a future block of $N$ outputs occupying $[0,N-1]$. Denote the three observations by $U,W,V$. In particular the last target is at distance $N$ from the last observation. The Lean index `k` for `lastSign` is $N-1$.

Write $\ell_n=H(X^{n+r})-H(Y^n)$ in nats. The output and first $r$ bits bijectively encode the input. Consequently $0\le\ell_n\le r\log 2$. The pair $(U,V)$ is a bijective code for the raw word of length $n+r+N$, since the unknown bits are decoded in order. Similarly, $(W,V)$ is a split output word. By subtraction,
$$
 I_n=H(V\mid W)-H(V\mid U)=\ell_n-\ell_{n+N}.
$$
In particular $\ell_n$ decreases. Let $d_n$ be the mean over $U$ of the $\ell^1$ distance between the two conditional future distributions. Comparing the true joint table to the table with the same fine marginal and the coarser conditional probabilities, Pinsker gives $d_n^2\le 2 I_n$. Zero rows are included throughout. For a response of absolute value at most one on the future, let $g_n$ be the gain of the optimal fine decision over the optimal coarse decision, with the score $(1+\text{decision}\cdot\text{response})/2$. For a sign response this is ordinary success probability. We have $0\le g_n\le d_n/2$. Telescoping yields
$$
 \sum_{n\ge0} d_n^2 \le 2Nr\log 2,\qquad
 \sum_{n\ge0} g_n^2 \le Nr\log 2/2 .
$$
The gain bound even allows a different response at each length. At most $Nr\log 2/(2\varepsilon^2)$ lengths can have gain at least $\varepsilon>0$. This compares two finite predictors. It gives no uniform rate for convergence to the infinite-past optimum. The finite excess-entropy estimate in the paper compares to that other benchmark.

The filter and probability space are connected in `Paths.lean`. The martingale limits of the two sequences of conditional expectations agree almost surely by the $L^1$ estimate. This proves the equality of conditional distributions on arbitrary two-sided stationary realizations. The subsequent application to the intrinsic kernel assumes the indicated mixed moments and visibility of the environment in the raw past.

## Exact ambiguity in Example 3.2

This paragraph derives a closed expression in addition to the two finite numbers printed in the paper. The global flip, the four-site compatibility test, the resulting negative signs and the two-phase cancellation identity are formalized in `Overlap.lean`. The probability calculation below and the independent enumeration are outside Lean.

Use $Y_j=X_{j-1}X_j$ and denote by $s$ the phase of $X_0$. The means at phases $0,1,2,3$ are $1,1,-1,1/2$. Observing $L$ products through time $-N$ covers the raw interval $[-N-L,-N]$. Its signs are determined up to a global negation. When $L\ge3$, each phase occurs in the interval, so a hypothesis about the phase fixes that negation. Two different compatible phase hypotheses must differ by two. On the sites fixed by both they give opposite signs. On the remaining sites the same negation rule forces every free sign to be negative. Conversely the pattern $(+,+,-,-)$ gives precisely this ambiguity. The two distinct ambiguous product words are alternating.

Put $m=(1,1,-1,1/2)$ and $e=(1,1,-1,-1)$, with suffixes interpreted modulo four. Define
$$
 n_s=\#\{i\in[-N-L,-N]:i+s\equiv3\bmod4\},\qquad
 C_s=4^{-1-n_s}m_s
 \begin{cases}e_{s-1}&N=1,\\m_{s-1}&N\ge2.\end{cases}
$$
Indeed the prior on a phase has mass $1/4$ and a forced negative at a free site costs $1/4$. At gap one the last raw sign is known for that phase. At larger gaps both target signs are beyond the cut. Away from the two ambiguous words, the finite observation already attains the full optimum. On an ambiguous word the two conditional signed masses add before taking the absolute value. Therefore
$$
 s_\infty(N)-s_L(N)=
 \sum_{\substack{s=0,1\\C_s C_{s+2}<0}}\min(|C_s|,|C_{s+2}|).
$$
Increasing $L$ by four increments every $n_s$ by one. Thus the loss is divided by four exactly. This also gives a direct route to the infinite optimum, as the optimal finite values converge to it.

| Gap | $L=3$ loss | $L=4$ loss | $L=5$ loss | $L=6$ loss | $L=16$ success | Infinite success |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1/32 | 1/32 | 1/64 | 1/64 | 1919/2048 | 15/16 |
| 2 | 1/16 | 3/64 | 1/32 | 3/128 | 3581/4096 | 7/8 |

[Independent enumeration](../scripts/example.py) branches only on the sites of phase three, forms the joint law of each output word with the target, and sums optimal decisions with exact fractions. It checks every combination of $3\le L\le33$ and $1\le N\le8$. The [report](example.json) also records the three plateau values for the filter with offsets $0,1,3$.

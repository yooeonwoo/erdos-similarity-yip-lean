# Erdős similarity in the large

For every unbounded set $A$ of real numbers, Chi Hoi Yip constructs a closed symmetric set $S$ that occupies at least $1-\varepsilon$ of every unit interval. The density tends to one at both ends of the real line. Yet **every affine image of $A$ with nonzero dilation has infinitely many points outside $S$**. This Lean project proves that theorem, its local construction, and both restrictions on possible rates and complements from Section 3. [Yip, arXiv:2611.14056v2](https://arxiv.org/abs/2611.14056v2)

## The four theorems

The declarations below belong to the `ErdosSimilarityYip` namespace. All measures are Lebesgue measures.

| Source and Lean declaration | Statement |
| --- | --- |
| Lemma 2.1 · `local_avoidance` | Suppose $A \subseteq  (0,\infty )$ is unbounded, $0<\delta <1$, $0<c\le C$, and $T,R>0$. There are a finite $F\subseteq A$ and a bounded open $U\subseteq (R,\infty )$ with `IsLargeSet δ Uᶜ`. Every $\lambda F+t$ meets $U$ when $c\le \lambda \le C$ and `abs t ≤ T`. |
| Theorem 1.1 · `erdos_similarity_in_the_large` | Given unbounded $A\subseteq \mathbb R$, $0<\varepsilon <1$, and $R_0>0$, the closed symmetric large set $S$ above can also contain the whole interval $[-R_0,R_0]$. For every $\lambda \ne 0$ and every real $t$, the set $(\lambda A+t)\setminus S$ is infinite. |
| Proposition 3.1 · `rate_restriction` | Suppose $\eta$ is positive and nonincreasing on $[1,\infty)$ and tends to zero at $+\infty$. Let $a_0\ge 1$, let the sequence $a$ be strictly increasing, and suppose `∑ η(aₙ) < ∞`. If a Lebesgue-measurable set $S$ (`NullMeasurableSet S volume`) omits at most $\eta (x)$ of each $[x,x+1]$ for $x\ge 1$, there is a single $\lambda >0$ with $\lambda a_n\in S$ for every $n$. |
| Section 3 · `finite_complement_dilate` | If $a_n\ge 1$ for all $n$, `∑ 1/aₙ < ∞`, and the Lebesgue-measurable set $S$ (`NullMeasurableSet S volume`) has finite-measure complement, then $S$ contains all $\lambda a_n$ for some $\lambda >0$. Repeated values of $a_n$ are allowed. |

## Definitions

| Lean name | Meaning |
| --- | --- |
| `IsLargeSet ε S` | $S$ is measurable, and for each real $x$, the volume of $S\cap [x,x+1]$ is at least `ENNReal.ofReal (1 - ε)`. |
| `affineImage lam t A` | The set of points $\lambda a+t$ with $a\in A$. |
| `IsSymmetricSet S` | For every real $x$, membership of $x$ is equivalent to membership of $-x$. |
| `HasUnitLimitDensity S` | The real volume of $S\cap [x,x+1]$ tends to $1$ along the cocompact filter on $\mathbb R$, equivalently as `abs x → ∞`. |

Changing whether an endpoint is included in a unit interval preserves its intersection measure with $S$, since real singletons have volume zero.

## Proof architecture

**Local avoidance.** The proof puts independent uniform phases on a finite power of the unit circle. For a fixed center point and translation-mesh point, all $k$ phases miss their target arcs with probability $(1-2h)^k$. A finite ball cover of the circle controls all translations. Tonelli's theorem and the union bound then select phases for which the exceptional center set has measure less than $h$. For each remaining point, the affine identity in Section 2.1 forces one image into an open periodic stripe. A stripe with frequency $q\ge 1$ occupies at most $8h$ of any unit interval, by covering an interval of length $q$ with at most `ceil q ≤ 2q` periods. The stripes have separated supports, so $h=\delta /16$ suffices. [Phases.lean](ErdosSimilarityYip/Phases.lean) · [Local.lean](ErdosSimilarityYip/Local.lean)

**Global construction.** Stage $n$ covers dilations in $[1/(n+1),n+1]$ and translations of absolute value at most $n+1$. Its holes and their reflections lie in a shell separated from the next shell. Every unit interval meets at most one shell, and the measure lost in shell $n$ is at most $\varepsilon /(n+1)$. Outside any finite collection of shells this bound tends to zero. For each fixed affine map, sufficiently late stages supply omitted points arbitrarily far away. Reflection handles negative dilations and sets unbounded below. [Windows.lean](ErdosSimilarityYip/Windows.lean) · [Main.lean](ErdosSimilarityYip/Main.lean)

**Dilates.** Scaling Lebesgue measure and covering a long interval by unit intervals bound the $n$th exceptional event in $[B,2B]$ by $2B\eta (Ba_n)$. Dominated convergence for series makes the sum of the bounds smaller than $B$. In the finite-complement case the entire union of exceptional dilations has measure at most `volume Sᶜ · ∑ (1/aₙ)`, hence cannot cover the positive ray. [Measure.lean](ErdosSimilarityYip/Measure.lean) · [Dilates.lean](ErdosSimilarityYip/Dilates.lean)

## Verification

The project pins Lean and Mathlib to `v4.35.0-rc2`. `Challenge.lean` is a standalone specification that imports only Mathlib modules and states the four public theorems with `sorry` placeholders. `Solution.lean` imports the modular development and supplies the completed proofs without placeholders or extra axioms; Comparator verifies that `Solution.lean` proves the exact statements in `Challenge.lean`. Both entry points contain the same four definition bodies, directly in the challenge and through the definitions module in the solution. [Challenge.lean](Challenge.lean) · [Solution.lean](Solution.lean) · [Defs.lean](ErdosSimilarityYip/Defs.lean) · [comparator.json](comparator.json)

```sh
lake build
lake env lean --stdin <<'LEAN'
module
import Solution
#print axioms ErdosSimilarityYip.local_avoidance
#print axioms ErdosSimilarityYip.erdos_similarity_in_the_large
#print axioms ErdosSimilarityYip.rate_restriction
#print axioms ErdosSimilarityYip.finite_complement_dilate
LEAN
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake env leanchecker Solution
lake comparator --inadvisably-no-sandbox
```

The local verification transcript records output and exit codes for all six checks. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Verification transcript](.lake/verification.txt) · [Formalization metadata](formalization.yaml)

## Reference

Chi Hoi Yip, *A resolution of the Erdős similarity problem in the large*, version 2, 17 November 2026. [arXiv](https://arxiv.org/abs/2611.14056v2) · [DOI](https://doi.org/10.48550/arXiv.2611.14056)

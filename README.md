# Trimmed Keyl in Lean 4

**[Full project (S272)](full/) · [Theorem index and reproduction](full/README.md) · [Earlier upper bound (C05)](#earlier-upper-bound-c05)**

This repository contains complete Lean proofs of the **upper bound, matching lower bound on its stated domain, and balanced-reflection proposition** in *Rank-Adaptive Coherent Classical Shadows via Trimmed Keyl Measurements*. The table uses the numbering of manuscript v6.

| Result | What Lean proves | Start here |
| --- | --- | --- |
| Theorem 1 | One measurement depending only on dimension and copy count suffices. Two proofs give the same guarantee. | [RSK and Greene](full/Papers/TrimmedKeyl487/RSKTrimmedKeylUpper.lean#L8) · [Column deletion](full/Papers/TrimmedKeyl487/Upper.lean#L41) |
| Theorem 2 | Every query-independent collective protocol needs the same order of copies in the lower-bound regime, even if it knows the rank bound. | [Lower bound](full/Papers/TrimmedKeyl487/Lower.lean#L25) · [Explicit constants](full/Papers/TrimmedKeyl487/Lower.lean#L10) |
| Proposition 6 | For a balanced reflection, the full Trimmed Keyl record limits the probability of distinguishing the two eigenspaces. | [Reflection experiment](full/Papers/TrimmedKeyl487/ReflectionProposition.lean#L9) |

## What is being estimated?

The learner measures independent copies of one density matrix on a finite-dimensional complex Hilbert space. The joint input, rank promise and observable constraints are

$$
\rho\in\mathbb{C}^{d\times d},\quad \rho\succeq0,\quad \mathrm{Tr}(\rho)=1,\quad
\mathrm{rank}(\rho)\le r,\quad \text{input}=\rho^{\otimes N},
$$

$$
A_j=A_j^\dagger,\qquad \lVert A_j\rVert_{\mathrm{op}}\le1,\qquad
\left\lVert A_j-\frac{\mathrm{Tr}(A_j)}{d}I_d\right\rVert_F^2\le F .
$$

The measurement precedes the queries. For **each fixed list independent of the record**, all answers for that list must be accurate together.

$$
\Pr\left[\max_{1\le j\le M}
\left|\widehat a_j-\mathrm{Tr}(\rho A_j)\right|\le\varepsilon\right]\ge1-\delta .
$$

Choosing queries by inspecting the record lies outside this guarantee. Throughout, the dimension, rank bound and list length are positive integers with the rank bound at most the dimension. Write

$$
L=\ln(2M/\delta),\qquad
T=\frac{L}{\varepsilon^2}+\min\left(
\frac{\sqrt{rFL}}{\varepsilon},\left(\frac{FL}{\varepsilon^2}\right)^{2/3}\right).
$$

**Upper bound.** Trimmed Keyl measures the Schur label, removes columns taller than the cutoff, then measures the retained register. The record specifies a trace-one Hermitian matrix that may have negative eigenvalues. Its trace pairing with each observable gives the answer. The sufficient budget is

$$
N\ge256T,\qquad F\ge0,\quad 0<\varepsilon\le1,\quad 0<\delta<1 .
$$

**Lower bound.** Theorem 2 is attributed to [Svetlichnyy](https://arxiv.org/abs/2610.18031v1) in the manuscript. The formal proof gives explicit universal constants. The matching claim is restricted to

$$
d\ge2,\quad 1\le F\le d,\quad 0<\varepsilon\le 1/1024,\quad 0<\delta\le1/3,\quad
\ln(2M)\le d\min(r,F)/9 .
$$

$$
N\ge \frac{T}{10^{12}+10^{18}} .
$$

**Balanced reflection.** Choose one of two complementary half-dimensional eigenspaces with equal probability and draw a Haar-random pure state there. For a positive number of copies, any randomized decision based on the full Trimmed Keyl record satisfies

$$
d=2s,\quad s\ge1,\qquad
\Pr[\text{correct sign}]\le \frac12+\frac{N}{2\sqrt d}.
$$

If the reflection is known before measurement, measuring its two projections distinguishes the signs perfectly with one copy. The displayed limit concerns this particular record.

## Check the complete project

Use Git, elan and a short checkout path. Start at the repository root. The checksum command uses GNU sha256sum. The first build may need network access and substantial time for dependencies.

~~~sh
sha256sum -c sources.sha256
cd full
lake build Papers.TrimmedKeyl487
lake env leanchecker --verbose --fresh Papers.TrimmedKeyl487
~~~

The [aggregate module](full/Papers/TrimmedKeyl487.lean) imports all 978 proof modules directly or transitively. See the [theorem index](full/README.md) for the precise scope, axiom checks and proof differences. The proof snapshot was developed against v2. Its main results correspond to v6. This correspondence does not certify every sentence or every proof step of v6.

## Earlier upper bound (C05)

The original [v4 upper-bound documentation](https://github.com/ZhangChaoge2004/trimmed-keyl-lean/blob/af1c9b39c9c25164c62b77b1668134b24abc2430/README.md), including the six-step protocol, remains available at its fixed commit. The root [Upper.lean](Papers/TrimmedKeyl487/Upper.lean) and [Audit.lean](Audit.lean) still belong to C05. Running Lake at the repository root checks **only C05**. Run the following commands from the root to reproduce that earlier proof.

~~~sh
lake build Papers.TrimmedKeyl487.Upper
lake env lean Audit.lean
lake env leanchecker --verbose --fresh Papers.TrimmedKeyl487.Upper
~~~

Keep the two Lake projects separate. They share module names. The root checksum list covers both projects and both READMEs, excluding itself.

## References

To identify the checked version, cite *Trimmed Keyl in Lean 4*, S272, and the Git commit used. Related sources include [Keyl's measurement](https://doi.org/10.1142/S0129055X06002565), [the donation coefficients](https://arxiv.org/abs/2510.07788v1), [the lower-bound problem](https://arxiv.org/abs/2610.18031v1) and [a related rank-one moment estimate](https://arxiv.org/abs/2611.13428v4).

Lake obtains [mathlib](https://github.com/leanprover-community/mathlib4) and [Lean-QIT](https://github.com/QuAIR/Lean-QIT) separately. External packages retain their own licenses. This repository carries no project license.

# Complete proofs · S272

[Statement and scope](../README.md) · [Aggregate Lean module](Papers/TrimmedKeyl487.lean) · [Reproduction](#reproduction)

This directory is a self-contained Lake project for the three main results of *Rank-Adaptive Coherent Classical Shadows via Trimmed Keyl Measurements*. S272 identifies the proof snapshot. The correspondence below uses manuscript v6 numbering. Lean checks the declarations and their dependencies. Comparing them with the manuscript is a separate mathematical check.

## Theorem index

Names below are in `TrimmedKeyl487` unless otherwise indicated.

| Manuscript | Lean declarations | Interpretation |
| --- | --- | --- |
| Fixed-list task | [validList, listAccuracy, fixedSuccess](Papers/TrimmedKeyl487/FixedList.lean#L10) | For each admissible list there is one randomized decoder that must work for every admissible state. The measurement cannot depend on the list. |
| Protocol 1 | [trimmedCartan](Papers/TrimmedKeyl487/Core.lean), [trimmedPOVM, protocolBornReal](Papers/TrimmedKeyl487/Protocol.lean), [decoderProperties, listJointMeasurable](Papers/TrimmedKeyl487/UpperAssembly.lean) | Physical measurement, event probabilities, trace-one Hermitian report and jointly measurable readout. |
| Lemma 4 | [donationOperatorMGF](Papers/TrimmedKeyl487/DonationOperatorMGF.lean#L13), [keylOperatorMGF](Papers/TrimmedKeyl487/KeylOperator.lean) | Operator exponential moment for Hermitian contractions. |
| Lemma 5 | [rskShapeLaw](Papers/TrimmedKeyl487/RSKShapeLaw.lean#L8), [rskGreene](Papers/TrimmedKeyl487/RSKGreene.lean#L8), [rskWordTailStrict](Papers/TrimmedKeyl487/RSKWordTail.lean#L7) | The insertion shape has the measured label law. Disjoint decreasing subsequences control the discarded mass. |
| Theorem 1 | [rskTrimmedKeylUpper](Papers/TrimmedKeyl487/RSKTrimmedKeylUpper.lean#L8), [trimmedKeylUpper](Papers/TrimmedKeyl487/Upper.lean#L41) | Two proofs of the same fixed-list guarantee. The second uses [first-column deletion](Papers/TrimmedKeyl487/ShapeDecay.lean). Both construct the same measurement and decoder. |
| Integer budget | [upperAllConfidence](Papers/TrimmedKeyl487/UpperAllConfidence.lean#L22) | A positive integer budget reaches the threshold of 256 times the rate and stays below 258 times the rate. |
| Theorem 2 | [lowerT02](Papers/TrimmedKeyl487/Lower.lean#L25), [lowerExplicit](Papers/TrimmedKeyl487/Lower.lean#L10) | Universal constants and an explicit specialization for arbitrary measurable outcome spaces. The measurement may use the rank bound. |
| Lower-bound argument | [precisionBound](Papers/TrimmedKeyl487/PrecisionBound.lean#L8), [posteriorBudgetAux](Papers/TrimmedKeyl487/PosteriorBudget.lean#L45), [gueOU](Papers/TrimmedKeyl487/GaussianEntropy.lean#L45), [testInformation](Papers/TrimmedKeyl487/TestInformation.lean#L6) | Precision cost, posterior second moment, Gaussian entropy contraction and information needed for the planted test. |
| Common success criterion | [upperFixed](Papers/TrimmedKeyl487/CommonTarget.lean#L43), [commonProtocolWitness, witnessExample](Papers/TrimmedKeyl487/ProtocolWitness.lean#L18) | The actual upper-bound protocol satisfies the lower-bound success predicate. The common parameter domain has a concrete witness. |
| Proposition 6 | [reflectionProposition](Papers/TrimmedKeyl487/ReflectionProposition.lean#L9), [planeKernelLaw, planeKernelFrame](Papers/TrimmedKeyl487/PlaneKernelLaw.lean#L9) | Equal-prior discrimination with the full record and arbitrary randomized post-processing. The experiment is independent of the choice of frames. A known reflection permits perfect one-copy discrimination. |

## How to read the correspondence

The snapshot was developed against v2. Theorem 1, Theorem 2 and Proposition 6 carry over to v6 with the scope given on the [front page](../README.md). The upper bound fixes the POVM before the state and fixes the record law before the list. Its rank assumption also allows larger natural rank bounds. For the lower bound, separate decoder kernels for each fixed list suffice. A jointly measurable decoder with independent private randomness induces such kernels. The matching conclusion only applies in the lower-bound domain.

The following distinctions matter when comparing proofs.

- **Spectral words.** [rskShapeLaw](Papers/TrimmedKeyl487/RSKShapeLaw.lean) identifies probabilities. The argument transfers an event bound between distributions without assigning a particular word to each measured diagram.
- **Empty retained diagram.** The auxiliary Haar flag and the stored identity flag have different laws. [recordLaw](Papers/TrimmedKeyl487/Success.lean#L9) uses the stored flag. [fixDecoder](Papers/TrimmedKeyl487/UpperAssembly.lean#L28) and [reportEmpty](Papers/TrimmedKeyl487/Report.lean#L36) explain why the matrix estimate is unchanged.
- **Dimension ratios.** Only nonzero components enter the maximum. [sectorDimPositive](Papers/TrimmedKeyl487/Sector.lean#L35) relates positivity to the row limit in the ambient dimension.
- **Embedding.** The planted state and query use the same isometry. Lean uses the coordinate inclusion and [plantedRead](Papers/TrimmedKeyl487/ClipQuery.lean#L66) proves the resulting trace identity.
- **Entropy contraction.** The lower-bound route uses [Gaussian mixing](Papers/TrimmedKeyl487/GaussianEntropy.lean) for bounded densities. The [Fisher information argument](Papers/TrimmedKeyl487/OUFisherChain.lean) is also available. For general bounded densities v6 only needs the contraction and second-moment inequalities from equation (18).
- **Batching.** The comparison of extra logarithmic factors assumes the logarithm exceeds one. [BatchComparison](Papers/TrimmedKeyl487/BatchComparison.lean) and [batchLowLogExample](Papers/TrimmedKeyl487/ComparisonRange.lean#L8) distinguish the regimes.

The fixed-list statements do not assert accuracy for adaptive queries chosen from the observed record. This index does not claim a line-by-line formalization of v6, its bibliography or its discussion of open questions.

## Reproduction

Run the following in a fresh checkout from the **repository root**, using Git, elan, a POSIX shell and GNU sha256sum. The [toolchain](lean-toolchain) pins Lean 4.34.0. The [manifest](lake-manifest.json) pins ten external packages, including mathlib v4.34.0 and Lean-QIT v0.2.0. Keep the [Lake configuration](lakefile.toml) and manifest together. Use the explicit aggregate target below.

~~~sh
sha256sum -c sources.sha256
cd full
lake build Papers.TrimmedKeyl487
lake env lean --stdin <<'LEAN'
import Papers.TrimmedKeyl487
#print axioms TrimmedKeyl487.rskTrimmedKeylUpper
#print axioms TrimmedKeyl487.trimmedKeylUpper
#print axioms TrimmedKeyl487.lowerT02
#print axioms TrimmedKeyl487.reflectionProposition
LEAN
lake env leanchecker --verbose --fresh Papers.TrimmedKeyl487
~~~

The four axiom reports should contain only `propext`, `Classical.choice` and `Quot.sound`. Axiom reports do not expose assumptions supplied as theorem arguments. Read the declarations linked above to inspect the hypotheses. The last command replays the aggregate module and its imports in an empty environment using Lean's kernel. It may be silent for several minutes.

The publication check used the pinned Lake environment and isolated copies of the external dependencies, including their build caches. All 978 proof modules and the aggregate were compiled from source with bounded parallelism. The aggregate has 255 direct imports. Its transitive imports cover all 978 modules. The local axiom audit covered 3,254 public theorems. The commands above give the standard Lake build and a shorter audit of the main results. A fresh download on a second machine was outside the check.

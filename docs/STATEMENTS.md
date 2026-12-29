# Statements of the paper and their Lean counterparts

Each statement of *The Weight of Three Flags* (Reuven Hodges and Hanzhang Yin, 2026),
[arXiv:2612.45309](https://arxiv.org/abs/2612.45309), with its status and the Lean declarations
that formalize it, in the order of the paper.
The index covers every theorem, proposition, lemma, corollary, construction, definition, example
and remark of the paper, and the 101 displayed equations that its proofs cite as results. The
statements are quoted from arXiv:2612.45309v2. Numbers are those printed in the paper, and
labels are its LaTeX labels.
A short note follows a statement whose Lean statement or proof differs from the paper. Paths
are relative to the repository root.

| Statement | Label | Status |
| --- | --- | --- |
| Theorem 1.1 | `thm:main` | formalized |
| Corollary 1.2 | `cor:complete` | formalized |
| Theorem 1.3 | `thm:schubert-transversality` | formalized |
| Corollary 1.4 | `cor:partial-flag-transversality` | formalized |
| Theorem 1.5 | `thm:formula` | formalized |
| Equation (1.6) | `eq:formula` | formalized |
| Equation (2.2) | `eq:bruhat-rank` | formalized |
| Lemma 2.3 | `lem:cotangent-dimension` | formalized |
| Lemma 2.4 | `lem:conormal-bound` | formalized |
| Proposition 2.6 | `prop:flag-pairs` | formalized |
| Equation (2.10) | `eq:chart` | formalized |
| Definition 2.11 | `def:incidence-map` | formalized |
| Lemma 2.13 | `lem:incidence-coordinates` | formalized |
| Equation (2.14) | `eq:incidence-entry` | formalized |
| Definition 2.15 | `def:incidence-matrix` | formalized |
| Lemma 2.16 | `lem:allowed-positions` | formalized |
| Equation (2.18) | `eq:incidence-matrix-change` | formalized |
| Equation (2.19) | `eq:scalar-incidence-entry` | formalized |
| Definition 2.20 | `def:subexpression` | formalized |
| Example 2.21 | `ex:intermediate-flags` | formalized |
| Construction 2.22 | `con:distinguished` | formalized |
| Example 2.23 | `ex:intermediate-parameters` | formalized |
| Lemma 2.24 | `lem:deodhar-open` | formalized |
| Construction 2.26 | `con:deodhar` | formalized |
| Example 2.27 | `ex:deodhar` | formalized |
| Proposition 2.28 | `prop:incidence-count` | formalized |
| Lemma 2.29 | `lem:inc-coordinates` | formalized |
| Equation (2.30) | `eq:inc-sum` | formalized |
| Equation (2.31) | `eq:generic-count` | formalized |
| Equation (2.32) | `eq:valuation-laws` | formalized |
| Lemma 2.33 | `lem:valuation-extension` | formalized |
| Definition 2.34 | `def:label` | formalized |
| Definition 2.35 | `def:carries` | formalized |
| Lemma 2.36 | `lem:label-valuations` | formalized |
| Definition 2.38 | `def:admissible` | formalized |
| Lemma 2.40 | `lem:valuation-fiber` | formalized |
| Equation (2.41) | `eq:anchor-combination` | formalized |
| Lemma 2.42 | `lem:consistent-terms` | formalized |
| Equation (2.43) | `eq:graphbounds` | formalized |
| Corollary 2.44 | `cor:consistent-anchors` | formalized |
| Example 2.45 | `ex:label` | formalized |
| Remark 2.47 | `rem:monge` | formalized |
| Lemma 3.1 | `lem:recover-partition` | formalized |
| Equation (3.2) | `eq:label-blocks` | formalized |
| Equation (3.3) | `eq:valuation-coset` | formalized |
| Proposition 3.4 | `prop:recover-label` | formalized |
| Lemma 3.5 | `lem:residue-lifting` | formalized |
| Lemma 3.6 | `lem:monomial-reduction` | formalized |
| Lemma 3.7 | `lem:binomial-count` | formalized |
| Proposition 3.8 | `prop:label-count` | formalized |
| Equation (3.9) | `eq:anchor-determinants` | formalized |
| Equation (3.12) | `eq:residue-binomial` | formalized |
| Equation (3.13) | `eq:independent-count` | formalized |
| Example 3.14 | `ex:missing-point` | formalized |
| Equation (4.1) | `eq:division-incidence` | formalized |
| Lemma 4.2 | `lem:third-flag` | formalized |
| Equation (4.3) | `eq:opposite` | formalized |
| Equation (4.4) | `eq:third-flag` | formalized |
| Theorem 4.5 | `thm:span` | formalized |
| Example 4.6 | `ex:pivot-reversal` | formalized |
| Definition 4.7 | `def:pivot-valuations` | formalized |
| Lemma 4.10 | `lem:read-pivots` | formalized |
| Equation (4.11) | `eq:zero-pivots` | formalized |
| Lemma 4.12 | `lem:triangular-pivots` | formalized |
| Equation (4.13a) | `eq:pivots-lower` | formalized |
| Equation (4.13b) | `eq:pivots-upper` | formalized |
| Equation (4.13c) | `eq:pivots-permutation` | formalized |
| Equation (4.13d) | `eq:pivots-right` | formalized |
| Lemma 4.15 | `lem:row-exchange` | formalized |
| Construction 4.16 | `con:pivot-tensor` | formalized |
| Equation (4.17) | `eq:two-directions` | formalized |
| Example 4.20 | `ex:pivot-increments` | formalized |
| Lemma 4.21 | `lem:target-rank` | formalized |
| Equation (4.22) | `eq:exchange-pivot-valuation` | formalized |
| Lemma 4.23 | `lem:column-exchange` | formalized |
| Equation (4.24) | `eq:column-permutation` | formalized |
| Lemma 4.28 | `lem:compatible-exchanges` | formalized |
| Equation (4.29) | `eq:exchange-arrows` | formalized |
| Equation (4.30) | `eq:edge-translation` | formalized |
| Lemma 4.31 | `lem:column-change` | formalized |
| Equation (4.32) | `eq:column-change` | formalized |
| Equation (4.33) | `eq:local-change` | formalized |
| Lemma 4.34 | `lem:three-matrix` | formalized |
| Equation (4.35) | `eq:shared-orders` | formalized |
| Equation (4.36) | `eq:triangle` | formalized |
| Lemma 4.37 | `lem:predecessor` | formalized |
| Lemma 4.38 | `lem:chart` | formalized |
| Equation (4.39) | `eq:chart-step` | formalized |
| Equation (4.40) | `eq:prefix-chart` | formalized |
| Lemma 4.41 | `lem:omission-tensor` | formalized |
| Equation (4.42) | `eq:omission-tensor` | formalized |
| Equation (4.43) | `eq:step-change` | formalized |
| Equation (4.44) | `eq:omission-change` | formalized |
| Equation (4.45) | `eq:three-decompositions` | formalized |
| Corollary 4.46 | `cor:lattice-indices` | formalized |
| Remark 4.48 | `rem:pivot-splines` | formalized |
| Lemma 4.49 | `lem:label-ramification` | formalized |
| Corollary 4.50 | `cor:three-lattices` | formalized |
| Corollary 4.51 | `cor:label-torsor` | formalized |
| Lemma 4.52 | `lem:solution-embeddings` | formalized |
| Corollary 4.53 | `cor:label-extensions` | formalized |
| Remark 4.54 | `rem:nonunit-weights` | formalized |
| Example 5.1 | `ex:minor-cancellation` | formalized |
| Definition 5.2 | `def:gauss-valuation` | formalized |
| Lemma 5.4 | `lem:gauss-valuation` | formalized |
| Proposition 5.5 | `prop:graphbounds` | formalized |
| Equation (5.6) | `eq:anchor-valuation` | formalized |
| Lemma 5.7 | `lem:real-specialization` | formalized |
| Corollary 5.8 | `cor:gauss-specialization` | formalized |
| Lemma 5.9 | `lem:constant-output` | formalized |
| Equation (5.10) | `eq:line` | formalized |
| Equation (5.12) | `eq:matrix-specialization` | formalized |
| Lemma 5.13 | `lem:coefficient-specialization` | formalized |
| Equation (5.14) | `eq:incidence-block-rows` | formalized |
| Lemma 5.15 | `lem:anchor-specialization` | formalized |
| Equation (5.17) | `eq:anchor-determinant-valuation` | formalized |
| Equation (5.18) | `eq:anchor-determinant-upper-bound` | formalized |
| Equation (5.19) | `eq:anchor-real-min` | formalized |
| Equation (5.20) | `eq:specialized-anchor-product` | formalized |
| Equation (5.21) | `eq:anchor-specialized-min` | formalized |
| Lemma 5.22 | `lem:prime` | formalized |
| Equation (5.23) | `eq:prime-criteria-finite` | formalized |
| Equation (5.24) | `eq:prime-criteria-rational` | formalized |
| Equation (5.25) | `eq:prime-valuation-path` | formalized |
| Remark 5.26 | `rem:basis-dependence` | formalized |
| Lemma 5.27 | `lem:cyclic-division` | formalized |
| Lemma 5.28 | `lem:transcendental-extension` | formalized |
| Proposition 5.29 | `prop:generic` | formalized |
| Equation (5.30) | `eq:generic-det-bound` | formalized |
| Proposition 5.31 | `prop:generic-realization` | formalized |
| Equation (5.35) | `eq:generic-anchors` | formalized |
| Proposition 5.36 | `prop:transfer` | formalized |
| Equation (5.37) | `eq:operator-criterion` | formalized |
| Equation (5.38) | `eq:operator-ordinary` | formalized |
| Equation (5.39) | `eq:operator-generic` | formalized |
| Equation (5.40) | `eq:matrix-valuation-path` | formalized |
| Equation (5.41) | `eq:transfer-output` | formalized |
| Example 6.3 | `ex:anchor-pencil` | formalized |
| Construction 6.4 | `con:linearize-incidence` | formalized |
| Lemma 6.6 | `lem:linearized-anchors` | formalized |
| Equation (6.8) | `eq:vectorized-products` | formalized |
| Lemma 6.10 | `lem:anchor-pencil` | formalized |
| Equation (6.11) | `eq:anchor-input` | formalized |
| Theorem 6.12 | `thm:scalar` | formalized |
| Corollary 6.13 | `cor:vector-valuations` | formalized |
| Equation (6.14) | `eq:monomial-degree-bound` | formalized |
| Equation (6.15) | `eq:monomial-valuation-difference` | formalized |
| Theorem 6.16 | `thm:admissibility` | formalized |
| Construction 6.17 | `con:monge-basis` | formalized |
| Lemma 7.2 | `lem:rectangular-obstruction` | formalized |
| Equation (7.3) | `eq:rectangular-kernel-bound` | formalized |
| Equation (7.5) | `eq:rectangular-component` | formalized |
| Construction 7.6 | `con:rectangular-substitution` | formalized |
| Equation (7.7) | `eq:rectangular-evaluation` | formalized |
| Lemma 7.8 | `lem:polynomial-vanishing` | formalized |
| Equation (7.9) | `eq:polynomial-vanishing` | formalized |
| Equation (7.10) | `eq:folded-homomorphism` | formalized |
| Equation (7.12) | `eq:folded-leading-coefficients` | formalized |
| Equation (7.13) | `eq:folded-determinant-degree` | formalized |
| Equation (7.14) | `eq:folded-vanishing` | formalized |
| Equation (7.15) | `eq:folded-divisibility` | formalized |
| Proposition 7.16 | `prop:rectangular-test` | formalized |
| Equation (7.18) | `eq:rectangular-kernel` | formalized |
| Equation (7.19) | `eq:interpolant-dimensions` | formalized |
| Equation (7.20) | `eq:input-stretch` | formalized |
| Equation (7.22) | `eq:long-stretches` | formalized |
| Equation (7.23) | `eq:rectangular-dimension-bound` | formalized |
| Equation (7.24) | `eq:det-order-pivots` | formalized |
| Lemma 7.25 | `lem:det-order` | formalized |
| Lemma 7.27 | `lem:cyclic-kernel` | formalized |
| Equation (7.28) | `eq:cyclic-kernel-bound` | formalized |
| Equation (7.29) | `eq:kernel-frobenius` | formalized |
| Equation (7.31) | `eq:cyclic-rank-comparison` | formalized |
| Equation (7.32) | `eq:cyclic-nullity-bound` | formalized |
| Equation (7.33) | `eq:kernel-scalar-coordinates` | formalized |
| Equation (7.34) | `eq:kernel-coordinate-product` | formalized |
| Lemma 7.35 | `lem:restriction-scalars` | formalized |
| Construction 7.36 | `con:universal-square` | formalized |
| Lemma 7.37 | `lem:universal-square-complexity` | formalized |
| Lemma 7.38 | `lem:dimension-loss-rank` | formalized |
| Equation (7.39) | `eq:square-rank-loss` | formalized |
| Proposition 7.40 | `prop:full` | formalized |
| Equation (7.41) | `eq:normalized-square-evaluation` | formalized |
| Equation (7.42) | `eq:restricted-square-evaluation` | formalized |
| Lemma 7.43 | `lem:descent-shrunk` | formalized |
| Equation (7.44) | `eq:shrunk-restriction-dimensions` | formalized |
| Lemma 7.45 | `lem:integral-normalization` | formalized |
| Equation (7.46) | `eq:integral-block-scaling` | formalized |
| Equation (7.47) | `eq:normalization-decrease` | formalized |
| Proposition 7.48 | `prop:preservation-output-orders` | formalized |
| Equation (7.50) | `eq:output-inverse-corner` | formalized |
| Equation (7.51) | `eq:output-equal-dimensions` | formalized |
| Lemma 8.3 | `lem:bit-bound` | formalized |
| Equation (8.5) | `eq:bit-determinants` | formalized |
| Equation (8.6) | `eq:bit-determinants-upper` | formalized |
| Equation (8.7) | `eq:bit-complement` | formalized |
| Construction 8.12 | `con:probe` | formalized |
| Example 8.14 | `ex:probe-products` | formalized |
| Lemma 8.16 | `lem:probe-recovery` | formalized |
| Equation (8.17) | `eq:probe-output` | formalized |
| Equation (8.18) | `eq:probe-slices` | formalized |
| Lemma 8.19 | `lem:integral-columns` | formalized |
| Lemma 8.21 | `lem:bit-factors` | formalized |
| Equation (8.22) | `eq:integral-witnesses` | formalized |
| Proposition 8.23 | `prop:bit-update` | formalized |
| Equation (8.24) | `eq:bit-congruence` | formalized |
| Equation (8.25) | `eq:bit-answer` | formalized |
| Example 8.26 | `ex:bit-singular` | formalized |
| Lemma 8.29 | `lem:scalar-blocks` | formalized |
| Lemma 8.31 | `lem:two-solves` | formalized |
| Equation (8.33) | `eq:residual` | formalized |
| Proposition 8.35 | `prop:two-list-update` | formalized |
| Equation (8.39) | `eq:two-list-row-equation` | formalized |

## Statements

### Theorem 1.1 (`thm:main`)

Status: **formalized**

Here $c^w\_{u,v}$ is the generic number of points over $\mathbb C$ of an intersection of three translated Schubert varieties, proved equal to the coefficient of $\mathfrak S\_w$ in $\mathfrak S\_u\mathfrak S\_v$; the cohomology of $\mathrm{Fl}(n)$ is not used. The consistent labels are those passing the Cramer-ratio test of Lemma 2.42 over $\mathbb C$ for the basis (6.18), proved equal to the set of Definition 2.38. The bound of Section 6.4 on the code of a pair before padding, $O(n^4\log(n+1))$ bits, is proved in the form $40n^4\log\_2(n+1)$ for $n\ge1$.

- `Counting.Witness.exists_verifier` ([SchubertCounting/Paper/CountingWitnessMain.lean](../SchubertCounting/Paper/CountingWitnessMain.lean))
- `Counting.Witness.schubert_mem_sharpP` ([SchubertCounting/Paper/CountingWitnessMain.lean](../SchubertCounting/Paper/CountingWitnessMain.lean))
- `Counting.Witness.verifier_spec` ([SchubertCounting/Paper/CountingWitnessTheorem.lean](../SchubertCounting/Paper/CountingWitnessTheorem.lean))
- `Counting.Witness.schubert_mem_sharpP_of` ([SchubertCounting/Paper/CountingWitnessTheorem.lean](../SchubertCounting/Paper/CountingWitnessTheorem.lean))
- `Counting.Witness.verifier_mem_P` ([SchubertCounting/Paper/CountingWitnessFPIndex.lean](../SchubertCounting/Paper/CountingWitnessFPIndex.lean))
- `Counting.Witness.verifier_iff` ([SchubertCounting/Paper/CountingWitnessTheorem.lean](../SchubertCounting/Paper/CountingWitnessTheorem.lean))
- `Counting.Witness.witness_inj` ([SchubertCounting/Paper/CountingWitnessTheorem.lean](../SchubertCounting/Paper/CountingWitnessTheorem.lean))
- `Counting.Witness.length_witness` ([SchubertCounting/Paper/CountingWitnessTheorem.lean](../SchubertCounting/Paper/CountingWitnessTheorem.lean))
- `Counting.Witness.verifier_reject` ([SchubertCounting/Paper/CountingWitnessTheorem.lean](../SchubertCounting/Paper/CountingWitnessTheorem.lean))
- `Counting.Witness.schubert_eq_witnessCount` ([SchubertCounting/Paper/CountingWitnessCount.lean](../SchubertCounting/Paper/CountingWitnessCount.lean))
- `Counting.Witness.verifier` ([SchubertCounting/Paper/CountingWitnessVerifier.lean](../SchubertCounting/Paper/CountingWitnessVerifier.lean))
- `Counting.Witness.witnessString` ([SchubertCounting/Paper/CountingWitnessCode.lean](../SchubertCounting/Paper/CountingWitnessCode.lean))
- `Counting.Witness.witPoly` ([SchubertCounting/Paper/CountingWitnessVerifier.lean](../SchubertCounting/Paper/CountingWitnessVerifier.lean))
- `Counting.schubertCat` ([SchubertCounting/Paper/CountingInputCode.lean](../SchubertCounting/Paper/CountingInputCode.lean))
- `Counting.entryCode` ([SchubertCounting/Paper/CountingInputCode.lean](../SchubertCounting/Paper/CountingInputCode.lean))
- `Counting.schubertCat_entryCode` ([SchubertCounting/Paper/CountingInputCode.lean](../SchubertCounting/Paper/CountingInputCode.lean))
- `Counting.schubertCat_of_not` ([SchubertCounting/Paper/CountingInputCode.lean](../SchubertCounting/Paper/CountingInputCode.lean))
- `Counting.schubertCat_eq` ([SchubertCounting/Paper/CountingInputCode.lean](../SchubertCounting/Paper/CountingInputCode.lean))
- `Counting.rankCode_mem_FP` ([SchubertCounting/Paper/CountingInputCode.lean](../SchubertCounting/Paper/CountingInputCode.lean))
- `Counting.isTripleCode_fpPred` ([SchubertCounting/Paper/CountingInputCode.lean](../SchubertCounting/Paper/CountingInputCode.lean))
- `Counting.Witness.length_labelBits_le_log` ([SchubertCounting/Paper/CountingWitnessCodeBits.lean](../SchubertCounting/Paper/CountingWitnessCodeBits.lean))

### Corollary 1.2 (`cor:complete`)

Status: **formalized**

The paper states the corollary for Turing reductions; the Lean statement is the stronger form for polynomial-time metric reductions, which the paper states right after the corollary. The hardness, cited in the paper from [HY26], is proved here, by the reduction of that paper.

- `Counting.Witness.schubert_metricComplete` ([SchubertCounting/Paper/CountingWitnessMain.lean](../SchubertCounting/Paper/CountingWitnessMain.lean))
- `Counting.schubertCat_metricHard` ([SchubertCounting/Paper/CountingInputCodeHard.lean](../SchubertCounting/Paper/CountingInputCodeHard.lean))
- `Counting.schubert_le_schubertCat` ([SchubertCounting/Paper/CountingInputCodeHard.lean](../SchubertCounting/Paper/CountingInputCodeHard.lean))
- `Counting.schubert_metricHard` ([SchubertCounting/Paper/CountingHardness.lean](../SchubertCounting/Paper/CountingHardness.lean))

### Theorem 1.3 (`thm:schubert-transversality`)

Status: **formalized**

Here a general point is one where a fixed nonzero polynomial in the big-cell coordinates of the reference flags does not vanish, and tangent vectors to the cells are given by points over the dual numbers. The equality in (ii) is stated as: the intersection of the Schubert varieties is a finite reduced scheme each of whose points lies in every cell.

- `Counting.schubert_transversality_complete` ([SchubertCounting/Paper/CountingSchubertTransverseComplete.lean](../SchubertCounting/Paper/CountingSchubertTransverseComplete.lean))
- `Counting.schubert_dual_cell_lift_iff` ([SchubertCounting/Paper/CountingSchubertTransverseCellTangent.lean](../SchubertCounting/Paper/CountingSchubertTransverseCellTangent.lean))
- `Counting.translatedSchubert_finite_reduced` ([SchubertCounting/Paper/CountingSchubertTransverseClosure.lean](../SchubertCounting/Paper/CountingSchubertTransverseClosure.lean))

### Corollary 1.4 (`cor:partial-flag-transversality`)

Status: **formalized**

Here $\mathrm{Fl}(d\_1,\ldots,d\_s;n)$ is the image of $\mathrm{Fl}(n)$ in a product of Grassmannians, its cells and Schubert varieties are indexed by permutations through their images, and a general point is one where a fixed nonzero polynomial in the big-cell coordinates of the reference flags does not vanish. Tangent vectors are given by points over the dual numbers, and the equality in (ii) is stated as: the intersection of the Schubert varieties is a finite reduced scheme each of whose points lies in every cell.

- `Counting.schubert_transversality_partial` ([SchubertCounting/Paper/CountingSchubertTransversePartialFinite.lean](../SchubertCounting/Paper/CountingSchubertTransversePartialFinite.lean))
- `Counting.schubert_transversality_partial_cells` ([SchubertCounting/Paper/CountingSchubertTransversePartialCells.lean](../SchubertCounting/Paper/CountingSchubertTransversePartialCells.lean))
- `Counting.translatedPartialSchubert_point_in_cells` ([SchubertCounting/Paper/CountingSchubertTransversePartialFinite.lean](../SchubertCounting/Paper/CountingSchubertTransversePartialFinite.lean))
- `Counting.translatedPartialSchubert_finite_reduced` ([SchubertCounting/Paper/CountingSchubertTransversePartialFinite.lean](../SchubertCounting/Paper/CountingSchubertTransversePartialFinite.lean))

### Theorem 1.5 (`thm:formula`)

Status: **formalized**

Here $\omega$ may be any linearly independent family in $\mathbb Q^b$ satisfying the strict Monge inequalities, and $\mathrm{Lab}\_\omega(\mathbf w)$ is given by the Cramer-ratio test of Lemma 2.42 over $\mathbb C$, proved equal to the set of Definition 2.38. The formula is proved for every valuation on $\overline{\Bbbk(g)}$ trivial on $\Bbbk$ with $\nu(g\_p)=\omega\_p$, in particular for every extension of $\nu\_\omega$, and a further version allows values in any totally ordered $\mathbb Q$-vector space.

- `Counting.schubert_weight_formula_omega` ([SchubertCounting/Paper/CountingWeightFormulaOmega.lean](../SchubertCounting/Paper/CountingWeightFormulaOmega.lean))
- `Counting.schubert_weight_formula_omega_of` ([SchubertCounting/Paper/CountingWeightFormulaOmega.lean](../SchubertCounting/Paper/CountingWeightFormulaOmega.lean))
- `Counting.exists_chartOmegaValuation_extension` ([SchubertCounting/Paper/CountingWeightFormulaOmega.lean](../SchubertCounting/Paper/CountingWeightFormulaOmega.lean))
- `Counting.valuationConsistentLabels_lex` ([SchubertCounting/Paper/CountingWeightFormulaOmegaLabels.lean](../SchubertCounting/Paper/CountingWeightFormulaOmegaLabels.lean))
- `Counting.schubert_weight_formula_all_fields` ([SchubertCounting/Paper/CountingWeightFormulaAllFields.lean](../SchubertCounting/Paper/CountingWeightFormulaAllFields.lean))
- `Counting.schubert_weight_formula_generic` ([SchubertCounting/Paper/CountingWeightFormulaGeneric.lean](../SchubertCounting/Paper/CountingWeightFormulaGeneric.lean))
- `Counting.schubert_weight_formula_of_priority` ([SchubertCounting/Paper/CountingWeightFormulaAllFields.lean](../SchubertCounting/Paper/CountingWeightFormulaAllFields.lean))
- `Counting.chartRamificationIndex` ([SchubertCounting/Paper/CountingWeightFormulaAllFields.lean](../SchubertCounting/Paper/CountingWeightFormulaAllFields.lean))
- `Counting.chartResidueDegree` ([SchubertCounting/Paper/CountingWeightFormulaAllFields.lean](../SchubertCounting/Paper/CountingWeightFormulaAllFields.lean))
- `Counting.consistentLabelsWrt_eq_valuation` ([SchubertCounting/Paper/CountingConsistTermsMin.lean](../SchubertCounting/Paper/CountingConsistTermsMin.lean))
- `Counting.consistentLabelsWrt` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))
- `Counting.IsConsistentLabel` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))

### Equation (1.6) (`eq:formula`)

Status: **formalized**

Here $\omega$ may be any linearly independent family in $\mathbb Q^b$ satisfying the strict Monge inequalities, and $\mathrm{Lab}\_\omega(\mathbf w)$ is given by the Cramer-ratio test of Lemma 2.42 over $\mathbb C$, proved equal to the set of Definition 2.38; the formula holds for every extension of $\nu\_\omega$ to $\overline{\Bbbk(g)}$.

- `Counting.schubert_weight_formula_omega` ([SchubertCounting/Paper/CountingWeightFormulaOmega.lean](../SchubertCounting/Paper/CountingWeightFormulaOmega.lean))
- `Counting.schubert_weight_formula_omega_of` ([SchubertCounting/Paper/CountingWeightFormulaOmega.lean](../SchubertCounting/Paper/CountingWeightFormulaOmega.lean))
- `Counting.schubert_weight_formula_of_priority` ([SchubertCounting/Paper/CountingWeightFormulaAllFields.lean](../SchubertCounting/Paper/CountingWeightFormulaAllFields.lean))
- `Counting.schubert_weight_formula_all_fields` ([SchubertCounting/Paper/CountingWeightFormulaAllFields.lean](../SchubertCounting/Paper/CountingWeightFormulaAllFields.lean))

### Equation (2.2) (`eq:bruhat-rank`)

Status: **formalized**

Here the Bruhat order is that of $S\_n$ as a Coxeter group; the criterion, cited in the paper from [BB05], is proved here.

- `BruhatIntervals.TypeA.permutation_bruhat_iff_ranks` ([SchubertCounting/BruhatIntervals/Permutations/RankCriterion.lean](../SchubertCounting/BruhatIntervals/Permutations/RankCriterion.lean))
- `Counting.bruhatTest_iff` ([SchubertCounting/Paper/CountingMembershipTriple.lean](../SchubertCounting/Paper/CountingMembershipTriple.lean))

### Lemma 2.3 (`lem:cotangent-dimension`)

Status: **formalized**

- `Counting.cotangent_dimension_of_global_vanishing` ([SchubertCounting/Paper/CountingCotangentGlobalDimension.lean](../SchubertCounting/Paper/CountingCotangentGlobalDimension.lean))
- `Counting.cotangentScheme` ([SchubertCounting/Paper/CountingCotangentScheme.lean](../SchubertCounting/Paper/CountingCotangentScheme.lean))
- `Counting.cotangentProjection` ([SchubertCounting/Paper/CountingCotangentScheme.lean](../SchubertCounting/Paper/CountingCotangentScheme.lean))
- `Counting.cotangentAffineInclusion_isPullback` ([SchubertCounting/Paper/CountingCotangentScheme.lean](../SchubertCounting/Paper/CountingCotangentScheme.lean))
- `Counting.exists_cotangentPolynomialChart` ([SchubertCounting/Paper/CountingCotangentSchemeCoordinates.lean](../SchubertCounting/Paper/CountingCotangentSchemeCoordinates.lean))
- `Counting.affineCotangentForm_exact_coordinates` ([SchubertCounting/Paper/CountingAffineCotangent.lean](../SchubertCounting/Paper/CountingAffineCotangent.lean))
- `Counting.affineCotangentForm_etale_natural` ([SchubertCounting/Paper/CountingCotangentFormTransition.lean](../SchubertCounting/Paper/CountingCotangentFormTransition.lean))
- `Counting.CotangentCanonicalFormVanishesOn` ([SchubertCounting/Paper/CountingCotangentGlobalDimension.lean](../SchubertCounting/Paper/CountingCotangentGlobalDimension.lean))

### Lemma 2.4 (`lem:conormal-bound`)

Status: **formalized**

- `Counting.conormal_bound` ([SchubertCounting/Paper/CountingConormalBoundLemma.lean](../SchubertCounting/Paper/CountingConormalBoundLemma.lean))
- `Counting.schubert_failure_iff_conormal_point` ([SchubertCounting/Paper/CountingConormalSchemeTrace.lean](../SchubertCounting/Paper/CountingConormalSchemeTrace.lean))
- `Counting.conormalScheme_trace_locus` ([SchubertCounting/Paper/CountingConormalSchemeTrace.lean](../SchubertCounting/Paper/CountingConormalSchemeTrace.lean))
- `Counting.conormalSchemeι_isClosedImmersion` ([SchubertCounting/Paper/CountingConormalGlobal.lean](../SchubertCounting/Paper/CountingConormalGlobal.lean))
- `Counting.conormalSchemePivot_isPullback` ([SchubertCounting/Paper/CountingConormalGlobal.lean](../SchubertCounting/Paper/CountingConormalGlobal.lean))
- `Counting.exists_mem_conormalSchemePivot` ([SchubertCounting/Paper/CountingConormalGlobal.lean](../SchubertCounting/Paper/CountingConormalGlobal.lean))
- `Counting.conormalScheme_dimension_le` ([SchubertCounting/Paper/CountingConormalGlobal.lean](../SchubertCounting/Paper/CountingConormalGlobal.lean))
- `Counting.conormalScheme_component_dimension_le` ([SchubertCounting/Paper/CountingConormalGlobal.lean](../SchubertCounting/Paper/CountingConormalGlobal.lean))
- `Counting.flagScheme_dimension` ([SchubertCounting/Paper/CountingFlagPivotDimension.lean](../SchubertCounting/Paper/CountingFlagPivotDimension.lean))

### Proposition 2.6 (`prop:flag-pairs`)

Status: **formalized**

Here $c^w\_{u,v}$ is the generic number of points over $\mathbb C$ of an intersection of three translated Schubert varieties, proved equal to the coefficient of $\mathfrak S\_w$ in $\mathfrak S\_u\mathfrak S\_v$, and in other characteristics the count follows from the weight formula, whose consistent labels do not depend on the characteristic. The scheme of pairs is represented by its scheme of first flags $X\_{w\_0u}(E\_\bullet)\cap X\_{w\_0v}(gE\_\bullet)\cap X\_w(P\_{w\_0}E\_\bullet)$, and general $g$ means that a fixed nonzero polynomial in its lower triangular entries does not vanish.

- `Counting.exists_open_richardsonPair_scheme_count` ([SchubertCounting/Paper/CountingGenericCountOpen.lean](../SchubertCounting/Paper/CountingGenericCountOpen.lean))
- `Counting.generic_richardsonPair_scheme_count` ([SchubertCounting/Paper/CountingGenericCountSchemeCard.lean](../SchubertCounting/Paper/CountingGenericCountSchemeCard.lean))
- `Counting.pairCount_of_algebraicIndependent_target` ([SchubertCounting/Paper/CountingGenericCountAllFields.lean](../SchubertCounting/Paper/CountingGenericCountAllFields.lean))
- `Counting.schubertCoefficient_eq_zero_of_not_le` ([SchubertCounting/Paper/CountingMembershipVanish.lean](../SchubertCounting/Paper/CountingMembershipVanish.lean))

### Equation (2.10) (`eq:chart`)

Status: **formalized**

- `Counting.IncMap.flag_eq_iff_mem_range_incMap` ([SchubertCounting/Paper/CountingIncMapDivision.lean](../SchubertCounting/Paper/CountingIncMapDivision.lean))
- `Counting.IncMap.mem_range_prW_iff` ([SchubertCounting/Paper/CountingIncMapDivision.lean](../SchubertCounting/Paper/CountingIncMapDivision.lean))
- `Counting.chartSolution_iff` ([SchubertCounting/Paper/CountingFormulaSpace.lean](../SchubertCounting/Paper/CountingFormulaSpace.lean))

### Definition 2.11 (`def:incidence-map`)

Status: **formalized**

- `Counting.IncMap.incMap` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))
- `Counting.IncMap.lowerSpace` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))
- `Counting.IncMap.prW` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))
- `Counting.IncMap.lex` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))
- `Counting.IncMap.lexOn` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))
- `Counting.IncMap.incA` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))
- `Counting.IncMap.incAOn` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))
- `Counting.IncMap.incA_lexOn` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))

### Lemma 2.13 (`lem:incidence-coordinates`)

Status: **formalized**

- `Counting.IncMap.incidence_coordinates` ([SchubertCounting/Paper/CountingIncidenceCoordinateLemmas.lean](../SchubertCounting/Paper/CountingIncidenceCoordinateLemmas.lean))
- `Counting.IncMap.existsUnique_lexOn` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))
- `Counting.IncMap.incMap_injective` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))
- `Counting.IncMap.incAOn_allowed_bijective` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))

### Equation (2.14) (`eq:incidence-entry`)

Status: **formalized**

- `Counting.IncMap.incMap_entry` ([SchubertCounting/Paper/CountingIncMapDef.lean](../SchubertCounting/Paper/CountingIncMapDef.lean))

### Definition 2.15 (`def:incidence-matrix`)

Status: **formalized**

- `Counting.IncMap.incMatrix` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))
- `Counting.IncMap.coordB` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))
- `Counting.IncMap.incMatrix_diagram` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))
- `Counting.IncMap.incMatrix_unique` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))
- `Counting.IncMap.incRows` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))
- `Counting.IncMap.incRows_mulVec` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))

### Lemma 2.16 (`lem:allowed-positions`)

Status: **formalized**

- `Counting.IncMap.allowed_positions` ([SchubertCounting/Paper/CountingIncidenceCoordinateLemmas.lean](../SchubertCounting/Paper/CountingIncidenceCoordinateLemmas.lean))
- `Counting.IncMap.mem_range_incMap_iff` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))
- `Counting.IncMap.incMatrix_block` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))
- `Counting.IncMap.det_incRows_allowed` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))

### Equation (2.18) (`eq:incidence-matrix-change`)

Status: **formalized**

- `Counting.IncMap.mem_range_incMap_iff` ([SchubertCounting/Paper/CountingIncMapMatrix.lean](../SchubertCounting/Paper/CountingIncMapMatrix.lean))

### Equation (2.19) (`eq:scalar-incidence-entry`)

Status: **formalized**

- `Counting.IncMap.incMatrix_scalar` ([SchubertCounting/Paper/CountingIncMapScalar.lean](../SchubertCounting/Paper/CountingIncMapScalar.lean))
- `Counting.IncMap.incMatrix_scalar_eq_paramMatrix` ([SchubertCounting/Paper/CountingIncMapScalar.lean](../SchubertCounting/Paper/CountingIncMapScalar.lean))
- `Counting.IncMap.incMatrix_scalar_eq_operator` ([SchubertCounting/Paper/CountingIncMapScalar.lean](../SchubertCounting/Paper/CountingIncMapScalar.lean))
- `Counting.IncMap.incA_scalar_eq_mulVec` ([SchubertCounting/Paper/CountingIncMapScalar.lean](../SchubertCounting/Paper/CountingIncMapScalar.lean))

### Definition 2.20 (`def:subexpression`)

Status: **formalized**

- `BruhatIntervals.Subexpression` ([SchubertCounting/BruhatIntervals/Words/Subexpression.lean](../SchubertCounting/BruhatIntervals/Words/Subexpression.lean))
- `BruhatIntervals.Subexpression.prefixProd` ([SchubertCounting/BruhatIntervals/Words/Subexpression.lean](../SchubertCounting/BruhatIntervals/Words/Subexpression.lean))
- `BruhatIntervals.IsDistinguished` ([SchubertCounting/BruhatIntervals/Words/Subexpression.lean](../SchubertCounting/BruhatIntervals/Words/Subexpression.lean))
- `BruhatIntervals.IsPositive` ([SchubertCounting/BruhatIntervals/Words/Subexpression.lean](../SchubertCounting/BruhatIntervals/Words/Subexpression.lean))
- `Counting.subexprOmissions` ([SchubertCounting/Paper/CountingMarshRietschFactors.lean](../SchubertCounting/Paper/CountingMarshRietschFactors.lean))
- `Counting.subexprDescents` ([SchubertCounting/Paper/CountingMarshRietschFactors.lean](../SchubertCounting/Paper/CountingMarshRietschFactors.lean))
- `Counting.isDistinguished_iff_selects_descents` ([SchubertCounting/Paper/CountingMarshRietschFactors.lean](../SchubertCounting/Paper/CountingMarshRietschFactors.lean))
- `Counting.noDescents_iff_isPositive` ([SchubertCounting/Paper/CountingMarshRietschFactors.lean](../SchubertCounting/Paper/CountingMarshRietschFactors.lean))

### Example 2.21 (`ex:intermediate-flags`)

Status: **formalized**

- `Counting.ex_intermediate_flags` ([SchubertCounting/Paper/CountingMarshRietschExampleFlags.lean](../SchubertCounting/Paper/CountingMarshRietschExampleFlags.lean))
- `Counting.exWordS3_reduced` ([SchubertCounting/Paper/CountingMarshRietschExamples.lean](../SchubertCounting/Paper/CountingMarshRietschExamples.lean))
- `Counting.ex_intermediate_subexpressions` ([SchubertCounting/Paper/CountingMarshRietschExamples.lean](../SchubertCounting/Paper/CountingMarshRietschExamples.lean))
- `Counting.ex_intermediate_components` ([SchubertCounting/Paper/CountingMarshRietschExampleFlags.lean](../SchubertCounting/Paper/CountingMarshRietschExampleFlags.lean))

### Construction 2.22 (`con:distinguished`)

Status: **formalized**

Cited in the paper from [MR04] and proved here, as a bijection over any division ring; over a field the map is polynomial and its inverse is given by rational functions with nonvanishing denominators.

- `Counting.marshRietsch_deodharComponent` ([SchubertCounting/Paper/CountingMarshRietschDeodhar.lean](../SchubertCounting/Paper/CountingMarshRietschDeodhar.lean))
- `Counting.marshRietschFactor` ([SchubertCounting/Paper/CountingMarshRietschFactors.lean](../SchubertCounting/Paper/CountingMarshRietschFactors.lean))
- `Counting.marshRietschPrefix` ([SchubertCounting/Paper/CountingMarshRietschFactors.lean](../SchubertCounting/Paper/CountingMarshRietschFactors.lean))
- `Counting.IsIntermediateFlag` ([SchubertCounting/Paper/CountingMarshRietschDeodhar.lean](../SchubertCounting/Paper/CountingMarshRietschDeodhar.lean))
- `Counting.deodharComponentFlags` ([SchubertCounting/Paper/CountingMarshRietschDeodhar.lean](../SchubertCounting/Paper/CountingMarshRietschDeodhar.lean))
- `Counting.marshRietsch_deodharComponent_regular` ([SchubertCounting/Paper/CountingMarshRietschRegular.lean](../SchubertCounting/Paper/CountingMarshRietschRegular.lean))
- `Counting.marshRietschPolyMatrix` ([SchubertCounting/Paper/CountingMarshRietschRegular.lean](../SchubertCounting/Paper/CountingMarshRietschRegular.lean))
- `Counting.marshRietschPrefix_eq_eval` ([SchubertCounting/Paper/CountingMarshRietschRegular.lean](../SchubertCounting/Paper/CountingMarshRietschRegular.lean))
- `Counting.recoverUpper` ([SchubertCounting/Paper/CountingMarshRietschRegular.lean](../SchubertCounting/Paper/CountingMarshRietschRegular.lean))
- `Counting.recoverParam` ([SchubertCounting/Paper/CountingMarshRietschRegular.lean](../SchubertCounting/Paper/CountingMarshRietschRegular.lean))
- `Counting.marshRietsch_recover` ([SchubertCounting/Paper/CountingMarshRietschRegular.lean](../SchubertCounting/Paper/CountingMarshRietschRegular.lean))
- `Counting.exists_upper_of_mem_deodharComponent` ([SchubertCounting/Paper/CountingMarshRietschRegular.lean](../SchubertCounting/Paper/CountingMarshRietschRegular.lean))
- `Counting.isIntermediateFlag_marshRietsch_iff` ([SchubertCounting/Paper/CountingMarshRietschDeodhar.lean](../SchubertCounting/Paper/CountingMarshRietschDeodhar.lean))

### Example 2.23 (`ex:intermediate-parameters`)

Status: **formalized**

- `Counting.ex_intermediate_parameters` ([SchubertCounting/Paper/CountingMarshRietschExamples.lean](../SchubertCounting/Paper/CountingMarshRietschExamples.lean))
- `Counting.ex_intermediate_positions` ([SchubertCounting/Paper/CountingMarshRietschExamples.lean](../SchubertCounting/Paper/CountingMarshRietschExamples.lean))
- `Counting.ex_deodhar_components_regular` ([SchubertCounting/Paper/CountingMarshRietschExampleCharts.lean](../SchubertCounting/Paper/CountingMarshRietschExampleCharts.lean))

### Lemma 2.24 (`lem:deodhar-open`)

Status: **formalized**

The Deodhar component is described through its points, and the open immersion is identified with it through the bijection on points in the same ordered product form.

- `Counting.deodhar_open_component` ([SchubertCounting/Paper/CountingDeodharOpenComponent.lean](../SchubertCounting/Paper/CountingDeodharOpenComponent.lean))
- `Counting.deodhar_open_bijOn` ([SchubertCounting/Paper/CountingMarshRietschPositive.lean](../SchubertCounting/Paper/CountingMarshRietschPositive.lean))
- `Counting.marshRietschPrefix_scan_eq` ([SchubertCounting/Paper/CountingMarshRietschPositive.lean](../SchubertCounting/Paper/CountingMarshRietschPositive.lean))
- `Counting.lt_of_mem_subexprOmissions` ([SchubertCounting/Paper/CountingMarshRietschPositive.lean](../SchubertCounting/Paper/CountingMarshRietschPositive.lean))
- `Counting.deodharWordTorusIsoOpen` ([SchubertCounting/Paper/CountingDeodharWordOpen.lean](../SchubertCounting/Paper/CountingDeodharWordOpen.lean))
- `Counting.deodharWordTorusMorphism_denseRange` ([SchubertCounting/Paper/CountingDeodharWordOpen.lean](../SchubertCounting/Paper/CountingDeodharWordOpen.lean))
- `Counting.deodharWordTorusMorphism_orderedFlag` ([SchubertCounting/Paper/CountingDeodharWordOpen.lean](../SchubertCounting/Paper/CountingDeodharWordOpen.lean))
- `Counting.deodharWordTorusMorphism_opensRange` ([SchubertCounting/Paper/CountingDeodharWordOpen.lean](../SchubertCounting/Paper/CountingDeodharWordOpen.lean))
- `Counting.exists_deodharWordMatrix_of_readable` ([SchubertCounting/Paper/CountingDeodharWordReadBackward.lean](../SchubertCounting/Paper/CountingDeodharWordReadBackward.lean))

### Construction 2.26 (`con:deodhar`)

Status: **formalized**

- `Counting.isReduced_insertionWord` ([SchubertCounting/Paper/CountingWordsCoxeter.lean](../SchubertCounting/Paper/CountingWordsCoxeter.lean))
- `Counting.wordProd_insertionWord` ([SchubertCounting/Paper/CountingWordsCoxeter.lean](../SchubertCounting/Paper/CountingWordsCoxeter.lean))
- `Counting.insertionWord_rev_succ` ([SchubertCounting/Paper/CountingSpanInsertionWords.lean](../SchubertCounting/Paper/CountingSpanInsertionWords.lean))
- `Counting.insertion_shears` ([SchubertCounting/Paper/CountingWordsShears.lean](../SchubertCounting/Paper/CountingWordsShears.lean))
- `Counting.PrimeChart.cLen_unary` ([SchubertCounting/Paper/CountingPrimeChartRead.lean](../SchubertCounting/Paper/CountingPrimeChartRead.lean))
- `Counting.PrimeChart.cWord_ufam` ([SchubertCounting/Paper/CountingPrimeChartRead.lean](../SchubertCounting/Paper/CountingPrimeChartRead.lean))
- `Counting.PrimeChart.cCh_fpPred` ([SchubertCounting/Paper/CountingPrimeChartRun.lean](../SchubertCounting/Paper/CountingPrimeChartRun.lean))

### Example 2.27 (`ex:deodhar`)

Status: **formalized**

- `Counting.ex_deodhar_scan` ([SchubertCounting/Paper/CountingDeodharExample.lean](../SchubertCounting/Paper/CountingDeodharExample.lean))
- `Counting.ex_deodhar_matrix` ([SchubertCounting/Paper/CountingDeodharExample.lean](../SchubertCounting/Paper/CountingDeodharExample.lean))
- `Counting.ex_deodhar_torus` ([SchubertCounting/Paper/CountingDeodharExample.lean](../SchubertCounting/Paper/CountingDeodharExample.lean))
- `Counting.ex_deodhar_conjugation` ([SchubertCounting/Paper/CountingMarshRietschExamples.lean](../SchubertCounting/Paper/CountingMarshRietschExamples.lean))

### Proposition 2.28 (`prop:incidence-count`)

Status: **formalized**

The scheme of pairs is represented by its scheme of first flags $X\_{w\_0u}(E\_\bullet)\cap X\_{w\_0v}(gE\_\bullet)\cap X\_w(P\_{w\_0}E\_\bullet)$, and $\mathcal U\_{\mathbf w}$ is the set where a fixed nonzero polynomial in the lower triangular entries does not vanish.

- `Counting.IncMap.incidence_count` ([SchubertCounting/Paper/CountingIncMapCount.lean](../SchubertCounting/Paper/CountingIncMapCount.lean))
- `Counting.Incidence.exists_open_incidenceFiber_isIso` ([SchubertCounting/Paper/CountingIncidenceFiberOpen.lean](../SchubertCounting/Paper/CountingIncidenceFiberOpen.lean))

### Lemma 2.29 (`lem:inc-coordinates`)

Status: **formalized**

- `Counting.Incidence.incidence_image_iff_graph` ([SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean](../SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean))
- `Counting.Incidence.incidence_graphCoeff_eq_div` ([SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean](../SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean))
- `Counting.Incidence.incidence_rowReplacement_det` ([SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean](../SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean))
- `Counting.Incidence.degreeOf_incidence_rowMinors` ([SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean](../SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean))

### Equation (2.30) (`eq:inc-sum`)

Status: **formalized**

- `Counting.Incidence.incidence_image_iff_graph` ([SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean](../SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean))

### Equation (2.31) (`eq:generic-count`)

Status: **formalized**

- `Counting.card_chartSolutions_eq_coeff_of_algIndep` ([SchubertCounting/Paper/CountingGenericCountAllFields.lean](../SchubertCounting/Paper/CountingGenericCountAllFields.lean))
- `Counting.generic_richardsonPair_scheme_count` ([SchubertCounting/Paper/CountingGenericCountSchemeCard.lean](../SchubertCounting/Paper/CountingGenericCountSchemeCard.lean))

### Equation (2.32) (`eq:valuation-laws`)

Status: **formalized**

- `AddValuation.map_mul`
- `AddValuation.map_add`
- `AddValuation.map_add_of_distinct_val`

### Lemma 2.33 (`lem:valuation-extension`)

Status: **formalized**

Cited in the paper from [Lan02] and proved here, in the multiplicative convention: an extension is a valuation ring of $L$ whose valuation restricts to one equivalent to the given valuation on $F$.

- `Counting.valuation_has_extension` ([SchubertCounting/Paper/CountingAlgebraicValuationExtension.lean](../SchubertCounting/Paper/CountingAlgebraicValuationExtension.lean))
- `Counting.valuation_algebraic_power_in_range` ([SchubertCounting/Paper/CountingAlgebraicValuationExtension.lean](../SchubertCounting/Paper/CountingAlgebraicValuationExtension.lean))
- `Counting.exists_divisible_addVal_extension` ([SchubertCounting/Paper/CountingWeightFormulaOmegaExtension.lean](../SchubertCounting/Paper/CountingWeightFormulaOmegaExtension.lean))

### Definition 2.34 (`def:label`)

Status: **formalized**

Here the partition is recorded by the map sending each position to the anchor of its block, and $\mathcal E$ by an integer row for every position, zero at the anchors.

- `Counting.Label` ([SchubertCounting/Paper/CountingLabel.lean](../SchubertCounting/Paper/CountingLabel.lean))
- `Counting.Label.IsLabel` ([SchubertCounting/Paper/CountingLabel.lean](../SchubertCounting/Paper/CountingLabel.lean))
- `Counting.Label.exponentMatrix` ([SchubertCounting/Paper/CountingLabel.lean](../SchubertCounting/Paper/CountingLabel.lean))
- `Counting.Label.weight` ([SchubertCounting/Paper/CountingLabel.lean](../SchubertCounting/Paper/CountingLabel.lean))

### Definition 2.35 (`def:carries`)

Status: **formalized**

- `Counting.LabelCarriesValues` ([SchubertCounting/Paper/CountingResidueRecoverUnique.lean](../SchubertCounting/Paper/CountingResidueRecoverUnique.lean))
- `Counting.ChartLabelFiber` ([SchubertCounting/Paper/CountingWeightFormulaAllFields.lean](../SchubertCounting/Paper/CountingWeightFormulaAllFields.lean))

### Lemma 2.36 (`lem:label-valuations`)

Status: **formalized**

- `Counting.Label.rowVal_values` ([SchubertCounting/Paper/CountingLabel.lean](../SchubertCounting/Paper/CountingLabel.lean))
- `Counting.Label.values_unique` ([SchubertCounting/Paper/CountingLabel.lean](../SchubertCounting/Paper/CountingLabel.lean))
- `Counting.label_values_eq_of_carries` ([SchubertCounting/Paper/CountingResidueRecoverUnique.lean](../SchubertCounting/Paper/CountingResidueRecoverUnique.lean))
- `Counting.Label.anchorParamValues_independent` ([SchubertCounting/Paper/CountingValueLatticeLabel.lean](../SchubertCounting/Paper/CountingValueLatticeLabel.lean))
- `Counting.label_costSpan` ([SchubertCounting/Paper/CountingLabelCostSpan.lean](../SchubertCounting/Paper/CountingLabelCostSpan.lean))
- `Counting.anchors_eq_of_value_cosets` ([SchubertCounting/Paper/CountingResidueAnchorIndependence.lean](../SchubertCounting/Paper/CountingResidueAnchorIndependence.lean))
- `Counting.rowVal_injective` ([SchubertCounting/Paper/CountingLabelValue.lean](../SchubertCounting/Paper/CountingLabelValue.lean))

### Definition 2.38 (`def:admissible`)

Status: **formalized**

Defined for every valuation trivial on $\Bbbk$ on a field containing the entries of a lower triangular $g$; the valuation $\nu\_\omega$ is one case.

- `Counting.IsConsistentLabel` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))
- `Counting.consistentLabelsWrt` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))
- `Counting.mem_consistentLabelsWrt` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))
- `Counting.isConsistentLabel_iff_labelConsistentAt` ([SchubertCounting/Paper/CountingConsistTermsMin.lean](../SchubertCounting/Paper/CountingConsistTermsMin.lean))
- `Counting.consistentLabelsWrt_eq_valuation` ([SchubertCounting/Paper/CountingConsistTermsMin.lean](../SchubertCounting/Paper/CountingConsistTermsMin.lean))

### Lemma 2.40 (`lem:valuation-fiber`)

Status: **formalized**

- `Counting.label_valuation_fiber` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))
- `Counting.anchorParam_values_independent` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))
- `Counting.aeval_anchorParam_value_eq` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))

### Equation (2.41) (`eq:anchor-combination`)

Status: **formalized**

- `Counting.anchor_combination` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))
- `Counting.hatIncAt_mulVec_value` ([SchubertCounting/Paper/CountingConsistTerms.lean](../SchubertCounting/Paper/CountingConsistTerms.lean))

### Lemma 2.42 (`lem:consistent-terms`)

Status: **formalized**

- `Counting.consistent_terms` ([SchubertCounting/Paper/CountingConsistTermsMin.lean](../SchubertCounting/Paper/CountingConsistTermsMin.lean))
- `Counting.isConsistentLabel_iff_graphbounds` ([SchubertCounting/Paper/CountingConsistTerms.lean](../SchubertCounting/Paper/CountingConsistTerms.lean))
- `Counting.graphbounds_unique_min` ([SchubertCounting/Paper/CountingConsistTermsMin.lean](../SchubertCounting/Paper/CountingConsistTermsMin.lean))
- `Counting.graphbounds_lowest_term` ([SchubertCounting/Paper/CountingConsistTermsMin.lean](../SchubertCounting/Paper/CountingConsistTermsMin.lean))
- `Counting.HasLabelLowestTerm` ([SchubertCounting/Paper/CountingConsistTerms.lean](../SchubertCounting/Paper/CountingConsistTerms.lean))
- `Counting.hatIncAt` ([SchubertCounting/Paper/CountingConsistDef.lean](../SchubertCounting/Paper/CountingConsistDef.lean))

### Equation (2.43) (`eq:graphbounds`)

Status: **formalized**

- `Counting.AnchorGraphbounds` ([SchubertCounting/Paper/CountingConsistTerms.lean](../SchubertCounting/Paper/CountingConsistTerms.lean))
- `Counting.isConsistentLabel_iff_graphbounds` ([SchubertCounting/Paper/CountingConsistTerms.lean](../SchubertCounting/Paper/CountingConsistTerms.lean))

### Corollary 2.44 (`cor:consistent-anchors`)

Status: **formalized**

- `Counting.consistent_anchors` ([SchubertCounting/Paper/CountingConsistAnchors.lean](../SchubertCounting/Paper/CountingConsistAnchors.lean))
- `Counting.consistent_anchors_unique` ([SchubertCounting/Paper/CountingConsistAnchors.lean](../SchubertCounting/Paper/CountingConsistAnchors.lean))
- `Counting.isConsistentLabel_congr_valuation` ([SchubertCounting/Paper/CountingConsistAnchors.lean](../SchubertCounting/Paper/CountingConsistAnchors.lean))

### Example 2.45 (`ex:label`)

Status: **formalized**

- `Counting.ex_label` ([SchubertCounting/Paper/CountingConsistExample.lean](../SchubertCounting/Paper/CountingConsistExample.lean))
- `Counting.ex1ScaledTarget` ([SchubertCounting/Paper/CountingConsistExample.lean](../SchubertCounting/Paper/CountingConsistExample.lean))
- `Counting.ex1_mem_range_iff` ([SchubertCounting/Paper/CountingConsistExample.lean](../SchubertCounting/Paper/CountingConsistExample.lean))

### Remark 2.47 (`rem:monge`)

Status: **formalized**

- `Counting.monge_minor_unique_diagonal` ([SchubertCounting/Paper/CountingFullDifferentialCornerValues.lean](../SchubertCounting/Paper/CountingFullDifferentialCornerValues.lean))

### Lemma 3.1 (`lem:recover-partition`)

Status: **formalized**

- `Counting.chartSolution_recovers_partition` ([SchubertCounting/Paper/CountingResidueRecoverPartition.lean](../SchubertCounting/Paper/CountingResidueRecoverPartition.lean))
- `Counting.chartSolution_cosetLabel_anchors` ([SchubertCounting/Paper/CountingResidueRecoverAnchors.lean](../SchubertCounting/Paper/CountingResidueRecoverAnchors.lean))
- `Counting.anchor_det_ne_of_chart_solution` ([SchubertCounting/Paper/CountingResidueAnchorIndependence.lean](../SchubertCounting/Paper/CountingResidueAnchorIndependence.lean))
- `Counting.chartSolution_recovers_iff_independent` ([SchubertCounting/Paper/CountingResidueRecoverLabel.lean](../SchubertCounting/Paper/CountingResidueRecoverLabel.lean))

### Equation (3.2) (`eq:label-blocks`)

Status: **formalized**

- `Counting.cosetAnchor_eq_iff` ([SchubertCounting/Paper/CountingResidueRecoverCosets.lean](../SchubertCounting/Paper/CountingResidueRecoverCosets.lean))
- `Counting.LabelSameCoset` ([SchubertCounting/Paper/CountingResidueRecoverCosets.lean](../SchubertCounting/Paper/CountingResidueRecoverCosets.lean))
- `Counting.label_anchor_eq_cosetAnchor` ([SchubertCounting/Paper/CountingResidueRecoverUnique.lean](../SchubertCounting/Paper/CountingResidueRecoverUnique.lean))

### Equation (3.3) (`eq:valuation-coset`)

Status: **formalized**

- `Counting.valued_parameter_multiple_coset` ([SchubertCounting/Paper/CountingValueLatticePrescribedFiber.lean](../SchubertCounting/Paper/CountingValueLatticePrescribedFiber.lean))

### Proposition 3.4 (`prop:recover-label`)

Status: **formalized**

- `Counting.chartSolution_carries_label_iff` ([SchubertCounting/Paper/CountingResidueCarriedLabel.lean](../SchubertCounting/Paper/CountingResidueCarriedLabel.lean))
- `Counting.isConsistentLabel_of_carried` ([SchubertCounting/Paper/CountingResidueCarriedLabel.lean](../SchubertCounting/Paper/CountingResidueCarriedLabel.lean))
- `Counting.chartSolution_recovers_iff_independent` ([SchubertCounting/Paper/CountingResidueRecoverLabel.lean](../SchubertCounting/Paper/CountingResidueRecoverLabel.lean))
- `Counting.label_consistent_at_of_chart_fiber` ([SchubertCounting/Paper/CountingResidueLabelNecessary.lean](../SchubertCounting/Paper/CountingResidueLabelNecessary.lean))

### Lemma 3.5 (`lem:residue-lifting`)

Status: **formalized**

Stated for the valuation ring of any valuation on an algebraically closed field, with (i) for every field between $\Bbbk$ and $K$. The results cited in the paper from [AL17] and [Lan02] are proved here, the first through a regular sequence.

- `Counting.residue_constants_and_lift_multiplicity` ([SchubertCounting/Paper/CountingResidueLiftMultiplicity.lean](../SchubertCounting/Paper/CountingResidueLiftMultiplicity.lean))
- `Counting.intermediate_residue_eq_constants` ([SchubertCounting/Paper/CountingResidueLiftMultiplicity.lean](../SchubertCounting/Paper/CountingResidueLiftMultiplicity.lean))
- `Counting.residue_lift_multiplicities_sum` ([SchubertCounting/Paper/CountingResidueLiftMultiplicity.lean](../SchubertCounting/Paper/CountingResidueLiftMultiplicity.lean))
- `Counting.integralLiftMultiplicity` ([SchubertCounting/Paper/CountingResidueLiftMultiplicity.lean](../SchubertCounting/Paper/CountingResidueLiftMultiplicity.lean))
- `Counting.genericLocalRingEquiv` ([SchubertCounting/Paper/CountingResidueGenericLocalRings.lean](../SchubertCounting/Paper/CountingResidueGenericLocalRings.lean))
- `Counting.residue_lift_at_isolated_zero` ([SchubertCounting/Paper/CountingResidueIsolatedLift.lean](../SchubertCounting/Paper/CountingResidueIsolatedLift.lean))
- `Counting.independentlyValuedIntermediateResidue` ([SchubertCounting/Paper/CountingResidueAlgebraic.lean](../SchubertCounting/Paper/CountingResidueAlgebraic.lean))
- `Counting.isolated_polynomial_system_regular` ([SchubertCounting/Paper/CountingResidueIsolatedRegular.lean](../SchubertCounting/Paper/CountingResidueIsolatedRegular.lean))

### Lemma 3.6 (`lem:monomial-reduction`)

Status: **formalized**

- `Counting.monomial_reduction_independent` ([SchubertCounting/Paper/CountingResidueMonomial.lean](../SchubertCounting/Paper/CountingResidueMonomial.lean))

### Lemma 3.7 (`lem:binomial-count`)

Status: **formalized**

The length and the reducedness, cited in the paper from [ES96], are proved here, the length as the dimension over $\Bbbk$ of the coordinate ring.

- `Counting.torus_binomial_count` ([SchubertCounting/Paper/CountingTorusBinomialLength.lean](../SchubertCounting/Paper/CountingTorusBinomialLength.lean))

### Proposition 3.8 (`prop:label-count`)

Status: **formalized**

Stated for a valuation trivial on $\Bbbk$ on an algebraically closed field in which the entries of $g$ have linearly independent values, counting the solutions whose parameters have the valuations of a fixed nonzero tuple carrying $L$. Consistency is tested at that tuple in the form of Lemma 2.42.

- `Counting.balanced_label_fiber_count` ([SchubertCounting/Paper/CountingResidueLabelCardinality.lean](../SchubertCounting/Paper/CountingResidueLabelCardinality.lean))
- `Counting.label_fiber_count` ([SchubertCounting/Paper/CountingResidueLabelCardinality.lean](../SchubertCounting/Paper/CountingResidueLabelCardinality.lean))
- `Counting.card_label_fiber_of_consistent_at` ([SchubertCounting/Paper/CountingResidueLabelCount.lean](../SchubertCounting/Paper/CountingResidueLabelCount.lean))
- `Counting.label_consistent_at_of_chart_fiber` ([SchubertCounting/Paper/CountingResidueLabelNecessary.lean](../SchubertCounting/Paper/CountingResidueLabelNecessary.lean))
- `Counting.exists_label_scaling_tuple` ([SchubertCounting/Paper/CountingResidueLabelRealization.lean](../SchubertCounting/Paper/CountingResidueLabelRealization.lean))

### Equation (3.9) (`eq:anchor-determinants`)

Status: **formalized**

- `Counting.Incidence.incidence_graphCoeff_eq_div` ([SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean](../SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean))
- `Counting.Incidence.incidence_rowReplacement_det` ([SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean](../SchubertCounting/Paper/CountingIncidenceRowCoordinates.lean))

### Equation (3.12) (`eq:residue-binomial`)

Status: **formalized**

Stated as the implication that the residues of the solutions satisfy this binomial system, with $b\_p$ the inverse of the residue of the corresponding Cramer ratio of Lemma 2.42, which has value zero.

- `Counting.label_residue_binomial` ([SchubertCounting/Paper/CountingValueLatticeResidueBinomial.lean](../SchubertCounting/Paper/CountingValueLatticeResidueBinomial.lean))

### Equation (3.13) (`eq:independent-count`)

Status: **formalized**

Stated for the chart permutations under the dimension counts of the chart and of the third flag, both of which hold for balanced triples. The consistent labels are those carried by a nonzero tuple at which the condition of Lemma 2.42 holds, a set equal to $\mathrm{Lab}\_\omega(\mathbf w)$ by that lemma.

- `Counting.card_independent_solutions_eq_weights` ([SchubertCounting/Paper/CountingResidueIndependentCount.lean](../SchubertCounting/Paper/CountingResidueIndependentCount.lean))
- `Counting.chartSolutionsEquivLabelFibers` ([SchubertCounting/Paper/CountingResidueFormula.lean](../SchubertCounting/Paper/CountingResidueFormula.lean))

### Example 3.14 (`ex:missing-point`)

Status: **formalized**

- `Counting.rank_three_missing_point` ([SchubertCounting/Paper/CountingValueLatticeMissingPoint.lean](../SchubertCounting/Paper/CountingValueLatticeMissingPoint.lean))
- `Counting.rank_three_chart_solution_iff` ([SchubertCounting/Paper/CountingValueLatticeMissingPoint.lean](../SchubertCounting/Paper/CountingValueLatticeMissingPoint.lean))

### Equation (4.1) (`eq:division-incidence`)

Status: **formalized**

- `Counting.IncMap.division_incidence` ([SchubertCounting/Paper/CountingIncMapDivision.lean](../SchubertCounting/Paper/CountingIncMapDivision.lean))
- `Counting.IncMap.flag_eq_iff_mem_range_incMap` ([SchubertCounting/Paper/CountingIncMapDivision.lean](../SchubertCounting/Paper/CountingIncMapDivision.lean))
- `Counting.IncMap.mem_range_incMap_iff_lex` ([SchubertCounting/Paper/CountingIncMapDivision.lean](../SchubertCounting/Paper/CountingIncMapDivision.lean))

### Lemma 4.2 (`lem:third-flag`)

Status: **formalized**

- `Counting.opposite_third_flag` ([SchubertCounting/Paper/CountingTriangleLatticeTheorems.lean](../SchubertCounting/Paper/CountingTriangleLatticeTheorems.lean))
- `Counting.thirdFlag_factor_unique` ([SchubertCounting/Paper/CountingThirdFlagFactor.lean](../SchubertCounting/Paper/CountingThirdFlagFactor.lean))

### Equation (4.3) (`eq:opposite`)

Status: **formalized**

- `Counting.opposite_exists_thirdFlag_factor` ([SchubertCounting/Paper/CountingTriangleLatticeTheorems.lean](../SchubertCounting/Paper/CountingTriangleLatticeTheorems.lean))

### Equation (4.4) (`eq:third-flag`)

Status: **formalized**

- `Counting.thirdFlag_position` ([SchubertCounting/Paper/CountingTriangleLatticeTheorems.lean](../SchubertCounting/Paper/CountingTriangleLatticeTheorems.lean))

### Theorem 4.5 (`thm:span`)

Status: **formalized**

Stated with the valuations composed with any additive map from the value group to a rational vector space under which the values of the entries of $g$ stay linearly independent. The full-rank tensor in the proof is the one attached to the factorization of $g$ along its insertion chart, which over a field agrees with $\Theta$ of Lemma 4.21.

- `Counting.monge_three_flag_span` ([SchubertCounting/Paper/CountingTriangleLatticeTheorems.lean](../SchubertCounting/Paper/CountingTriangleLatticeTheorems.lean))
- `Counting.exists_threeFlagSpan` ([SchubertCounting/Paper/CountingSpanThreeFlags.lean](../SchubertCounting/Paper/CountingSpanThreeFlags.lean))
- `Counting.threeFlagValueList_length` ([SchubertCounting/Paper/CountingSpanFlagDimension.lean](../SchubertCounting/Paper/CountingSpanFlagDimension.lean))

### Example 4.6 (`ex:pivot-reversal`)

Status: **formalized**

- `Counting.rankThreePivotReversal` ([SchubertCounting/Paper/CountingRankThreePivots.lean](../SchubertCounting/Paper/CountingRankThreePivots.lean))
- `Counting.rankThreeReversalOrders` ([SchubertCounting/Paper/CountingRankThreePivots.lean](../SchubertCounting/Paper/CountingRankThreePivots.lean))
- `Counting.pivotReversalPairEquiv_rows` ([SchubertCounting/Paper/CountingPivotReversalSchedule.lean](../SchubertCounting/Paper/CountingPivotReversalSchedule.lean))
- `Counting.rankThreeReversalRows` ([SchubertCounting/Paper/CountingRankThreePivots.lean](../SchubertCounting/Paper/CountingRankThreePivots.lean))

### Definition 4.7 (`def:pivot-valuations`)

Status: **formalized**

Defined by the Gaussian elimination of Lemma 4.10 and shown equal to the valuations of the pivots of every Bruhat normal form; the existence of the normal form and the uniqueness of $\rho$ and of the diagonal of $B$, cited in the paper from [Dra83], are proved here.

- `Counting.divisionRingOrderedPivotValues` ([SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean))
- `Counting.divisionRingOrderedPivotValues_eq` ([SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean))
- `Counting.exists_lowerBruhatForm_gaussian` ([SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean))
- `Counting.LowerBruhatForm.perm_eq` ([SchubertCounting/Paper/CountingTriangleLatticeMatrix.lean](../SchubertCounting/Paper/CountingTriangleLatticeMatrix.lean))
- `Counting.LowerBruhatForm.diagonal_eq` ([SchubertCounting/Paper/CountingTriangleLatticeMatrix.lean](../SchubertCounting/Paper/CountingTriangleLatticeMatrix.lean))

### Lemma 4.10 (`lem:read-pivots`)

Status: **formalized**

- `Counting.LowerBruhatForm.gaussian_pivots` ([SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean))
- `Counting.gaussianClearRow_step` ([SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean))
- `Counting.gaussianPivotColumn_begins` ([SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussian.lean))

### Equation (4.11) (`eq:zero-pivots`)

Status: **formalized**

- `Counting.zero_pivot_valuations` ([SchubertCounting/Paper/CountingColumnExchangeForms.lean](../SchubertCounting/Paper/CountingColumnExchangeForms.lean))
- `Counting.divisionRingOrderedPivotValues_upperUni` ([SchubertCounting/Paper/CountingColumnExchangeForms.lean](../SchubertCounting/Paper/CountingColumnExchangeForms.lean))
- `Counting.divisionRingOrderedPivotValues_perm` ([SchubertCounting/Paper/CountingColumnExchangeForms.lean](../SchubertCounting/Paper/CountingColumnExchangeForms.lean))

### Lemma 4.12 (`lem:triangular-pivots`)

Status: **formalized**

- `Counting.triangular_pivots` ([SchubertCounting/Paper/CountingTriangularPivotRules.lean](../SchubertCounting/Paper/CountingTriangularPivotRules.lean))
- `Counting.divisionRingOrderedPivotValues_mul_lower` ([SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean))
- `Counting.divisionRingPivotValues_rev_mul_upper` ([SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean))
- `Counting.divisionRingOrderedPivotValues_perm_left` ([SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean))
- `Counting.divisionRingPivotValues_mul_upperUni` ([SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean))

### Equation (4.13a) (`eq:pivots-lower`)

Status: **formalized**

- `Counting.divisionRingOrderedPivotValues_mul_lower` ([SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean))

### Equation (4.13b) (`eq:pivots-upper`)

Status: **formalized**

- `Counting.divisionRingPivotValues_rev_mul_upper` ([SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean))

### Equation (4.13c) (`eq:pivots-permutation`)

Status: **formalized**

- `Counting.divisionRingOrderedPivotValues_perm_left` ([SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean))

### Equation (4.13d) (`eq:pivots-right`)

Status: **formalized**

- `Counting.divisionRingPivotValues_mul_upperUni` ([SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean](../SchubertCounting/Paper/CountingTriangleLatticeGaussianCovariance.lean))

### Lemma 4.15 (`lem:row-exchange`)

Status: **formalized**

- `Counting.LowerBruhatForm.divisionRing_row_exchange_withTop` ([SchubertCounting/Paper/CountingTriangleLatticeDivisionRow.lean](../SchubertCounting/Paper/CountingTriangleLatticeDivisionRow.lean))
- `Counting.LowerBruhatForm.divisionRing_row_exchange_pivots` ([SchubertCounting/Paper/CountingTriangleLatticeDivisionRow.lean](../SchubertCounting/Paper/CountingTriangleLatticeDivisionRow.lean))

### Construction 4.16 (`con:pivot-tensor`)

Status: **formalized**

- `Counting.pivotReversalPairEquiv` ([SchubertCounting/Paper/CountingPivotReversalSchedule.lean](../SchubertCounting/Paper/CountingPivotReversalSchedule.lean))
- `Counting.pivotReversalPairEquiv_rows` ([SchubertCounting/Paper/CountingPivotReversalSchedule.lean](../SchubertCounting/Paper/CountingPivotReversalSchedule.lean))
- `Counting.divisionRingReversalExchange` ([SchubertCounting/Paper/CountingPivotTensorExchange.lean](../SchubertCounting/Paper/CountingPivotTensorExchange.lean))
- `Counting.divisionRingExchangeTensor_eq_sum` ([SchubertCounting/Paper/CountingPivotTensorExchange.lean](../SchubertCounting/Paper/CountingPivotTensorExchange.lean))
- `Counting.divisionRingTargetTensor_eq_sum` ([SchubertCounting/Paper/CountingPivotTensorExchange.lean](../SchubertCounting/Paper/CountingPivotTensorExchange.lean))
- `Counting.divisionRingExchangeTensor_eq_matrix` ([SchubertCounting/Paper/CountingPivotTensorOrderBridge.lean](../SchubertCounting/Paper/CountingPivotTensorOrderBridge.lean))

### Equation (4.17) (`eq:two-directions`)

Status: **formalized**

- `Counting.divisionRingReversalExchange` ([SchubertCounting/Paper/CountingPivotTensorExchange.lean](../SchubertCounting/Paper/CountingPivotTensorExchange.lean))
- `Counting.PivotExchange.left_xi` ([SchubertCounting/Paper/CountingTriangleLatticePivots.lean](../SchubertCounting/Paper/CountingTriangleLatticePivots.lean))
- `Counting.PivotExchange.right_xi` ([SchubertCounting/Paper/CountingTriangleLatticePivots.lean](../SchubertCounting/Paper/CountingTriangleLatticePivots.lean))
- `Counting.PivotExchange.left_eta` ([SchubertCounting/Paper/CountingTriangleLatticePivots.lean](../SchubertCounting/Paper/CountingTriangleLatticePivots.lean))
- `Counting.PivotExchange.right_eta` ([SchubertCounting/Paper/CountingTriangleLatticePivots.lean](../SchubertCounting/Paper/CountingTriangleLatticePivots.lean))
- `Counting.PivotExchange.reverse` ([SchubertCounting/Paper/CountingTriangleLatticePivots.lean](../SchubertCounting/Paper/CountingTriangleLatticePivots.lean))

### Example 4.20 (`ex:pivot-increments`)

Status: **formalized**

- `Counting.rankThreePivotIncrements` ([SchubertCounting/Paper/CountingRankThreePivotIncrements.lean](../SchubertCounting/Paper/CountingRankThreePivotIncrements.lean))
- `Counting.rankThreePivotRecovery` ([SchubertCounting/Paper/CountingRankThreePivotIncrements.lean](../SchubertCounting/Paper/CountingRankThreePivotIncrements.lean))
- `Counting.divisionRingExchangeTensor_eq_sum` ([SchubertCounting/Paper/CountingPivotTensorExchange.lean](../SchubertCounting/Paper/CountingPivotTensorExchange.lean))

### Lemma 4.21 (`lem:target-rank`)

Status: **formalized**

- `Counting.monge_target_rank_division` ([SchubertCounting/Paper/CountingTargetRankDivision.lean](../SchubertCounting/Paper/CountingTargetRankDivision.lean))
- `Counting.monge_target_bases_division` ([SchubertCounting/Paper/CountingTargetBasesDivision.lean](../SchubertCounting/Paper/CountingTargetBasesDivision.lean))
- `Counting.monge_target_tensor_factor_bases` ([SchubertCounting/Paper/CountingTriangleLatticeTargetFactors.lean](../SchubertCounting/Paper/CountingTriangleLatticeTargetFactors.lean))
- `Counting.targetTensorFactorLists_tensor` ([SchubertCounting/Paper/CountingTriangleLatticeTargetFactors.lean](../SchubertCounting/Paper/CountingTriangleLatticeTargetFactors.lean))
- `Counting.exists_mongeTarget_lift_tensor_rank` ([SchubertCounting/Paper/CountingTriangleLatticeTargetRank.lean](../SchubertCounting/Paper/CountingTriangleLatticeTargetRank.lean))

### Equation (4.22) (`eq:exchange-pivot-valuation`)

Status: **formalized**

- `Counting.monge_exchange_pivot_value` ([SchubertCounting/Paper/CountingExchangePivotValuation.lean](../SchubertCounting/Paper/CountingExchangePivotValuation.lean))
- `Counting.pivotReversalRows_consecutive` ([SchubertCounting/Paper/CountingExchangePivotValuation.lean](../SchubertCounting/Paper/CountingExchangePivotValuation.lean))
- `Counting.monge_consecutive_pivot_value` ([SchubertCounting/Paper/CountingExchangePivotValuation.lean](../SchubertCounting/Paper/CountingExchangePivotValuation.lean))

### Lemma 4.23 (`lem:column-exchange`)

Status: **formalized**

- `Counting.LowerBruhatForm.column_exchange` ([SchubertCounting/Paper/CountingColumnExchangeLemma.lean](../SchubertCounting/Paper/CountingColumnExchangeLemma.lean))
- `Counting.LowerBruhatForm.column_exchange_omission` ([SchubertCounting/Paper/CountingColumnExchangeForms.lean](../SchubertCounting/Paper/CountingColumnExchangeForms.lean))
- `Counting.LowerBruhatForm.column_exchange_selection` ([SchubertCounting/Paper/CountingColumnExchangeForms.lean](../SchubertCounting/Paper/CountingColumnExchangeForms.lean))
- `Counting.inv_upperColumnRatio_eq` ([SchubertCounting/Paper/CountingTriangleLatticeColumnBlocks.lean](../SchubertCounting/Paper/CountingTriangleLatticeColumnBlocks.lean))

### Equation (4.24) (`eq:column-permutation`)

Status: **formalized**

- `Counting.permBlock_mul_shear` ([SchubertCounting/Paper/CountingShears.lean](../SchubertCounting/Paper/CountingShears.lean))

### Lemma 4.28 (`lem:compatible-exchanges`)

Status: **formalized**

- `Counting.divisionRing_compatible_exchanges` ([SchubertCounting/Paper/CountingTriangleLatticeDivisionCompatibility.lean](../SchubertCounting/Paper/CountingTriangleLatticeDivisionCompatibility.lean))
- `Counting.LowerBruhatForm.divisionRing_row_column_compatible` ([SchubertCounting/Paper/CountingTriangleLatticeDivisionCompatibility.lean](../SchubertCounting/Paper/CountingTriangleLatticeDivisionCompatibility.lean))

### Equation (4.29) (`eq:exchange-arrows`)

Status: **formalized**

- `Counting.LowerBruhatForm.exchange_arrows` ([SchubertCounting/Paper/CountingExchangeArrows.lean](../SchubertCounting/Paper/CountingExchangeArrows.lean))

### Equation (4.30) (`eq:edge-translation`)

Status: **formalized**

- `Counting.pivotStepCost_translate` ([SchubertCounting/Paper/CountingTriangleLatticeCost.lean](../SchubertCounting/Paper/CountingTriangleLatticeCost.lean))

### Lemma 4.31 (`lem:column-change`)

Status: **formalized**

- `Counting.divisionRing_matrix_column_change` ([SchubertCounting/Paper/CountingTriangleLatticeDivisionColumnChange.lean](../SchubertCounting/Paper/CountingTriangleLatticeDivisionColumnChange.lean))
- `Counting.divisionRing_column_change_along` ([SchubertCounting/Paper/CountingTriangleLatticeDivisionColumnChange.lean](../SchubertCounting/Paper/CountingTriangleLatticeDivisionColumnChange.lean))

### Equation (4.32) (`eq:column-change`)

Status: **formalized**

- `Counting.divisionRing_matrix_column_change` ([SchubertCounting/Paper/CountingTriangleLatticeDivisionColumnChange.lean](../SchubertCounting/Paper/CountingTriangleLatticeDivisionColumnChange.lean))

### Equation (4.33) (`eq:local-change`)

Status: **formalized**

- `Counting.divisionRing_row_column_local_cost` ([SchubertCounting/Paper/CountingTriangleLatticeDivisionColumnChange.lean](../SchubertCounting/Paper/CountingTriangleLatticeDivisionColumnChange.lean))

### Lemma 4.34 (`lem:three-matrix`)

Status: **formalized**

- `Counting.monge_three_matrix` ([SchubertCounting/Paper/CountingThreeMatrixIdentity.lean](../SchubertCounting/Paper/CountingThreeMatrixIdentity.lean))

### Equation (4.35) (`eq:shared-orders`)

Status: **formalized**

- `Counting.three_matrix_shared_orders` ([SchubertCounting/Paper/CountingThreeMatrixIdentity.lean](../SchubertCounting/Paper/CountingThreeMatrixIdentity.lean))

### Equation (4.36) (`eq:triangle`)

Status: **formalized**

- `Counting.three_matrix_triangle` ([SchubertCounting/Paper/CountingThreeMatrixIdentity.lean](../SchubertCounting/Paper/CountingThreeMatrixIdentity.lean))

### Lemma 4.37 (`lem:predecessor`)

Status: **formalized**

- `Counting.predecessor_replacements` ([SchubertCounting/Paper/CountingMarshRietschPredecessor.lean](../SchubertCounting/Paper/CountingMarshRietschPredecessor.lean))
- `Counting.predecessor_unique` ([SchubertCounting/Paper/CountingMarshRietschPredecessor.lean](../SchubertCounting/Paper/CountingMarshRietschPredecessor.lean))
- `Counting.DiffersOnlyIn` ([SchubertCounting/Paper/CountingMarshRietschPredecessor.lean](../SchubertCounting/Paper/CountingMarshRietschPredecessor.lean))
- `Counting.IsPredecessor` ([SchubertCounting/Paper/CountingMarshRietschPredecessor.lean](../SchubertCounting/Paper/CountingMarshRietschPredecessor.lean))
- `Counting.differsOnlyIn_shear_perm` ([SchubertCounting/Paper/CountingMarshRietschPredecessor.lean](../SchubertCounting/Paper/CountingMarshRietschPredecessor.lean))
- `Counting.exists_shear_perm_of_differsOnlyIn` ([SchubertCounting/Paper/CountingMarshRietschPredecessor.lean](../SchubertCounting/Paper/CountingMarshRietschPredecessor.lean))
- `Counting.eq_of_sameFlag_shear_perm` ([SchubertCounting/Paper/CountingMarshRietschPredecessor.lean](../SchubertCounting/Paper/CountingMarshRietschPredecessor.lean))

### Lemma 4.38 (`lem:chart`)

Status: **formalized**

Part (i) is stated for every $\gamma$, the set being empty unless $\gamma\le\tau$.

- `Counting.marshRietsch_chart` ([SchubertCounting/Paper/CountingMarshRietschChartLemma.lean](../SchubertCounting/Paper/CountingMarshRietschChartLemma.lean))
- `Counting.marshRietsch_chart_bijOn` ([SchubertCounting/Paper/CountingMarshRietschBijection.lean](../SchubertCounting/Paper/CountingMarshRietschBijection.lean))
- `Counting.chart_prefix_induction` ([SchubertCounting/Paper/CountingMarshRietschInduction.lean](../SchubertCounting/Paper/CountingMarshRietschInduction.lean))
- `Counting.marshRietsch_injective` ([SchubertCounting/Paper/CountingMarshRietschBijection.lean](../SchubertCounting/Paper/CountingMarshRietschBijection.lean))
- `Counting.exists_marshRietsch_of_reduced` ([SchubertCounting/Paper/CountingMarshRietschBijection.lean](../SchubertCounting/Paper/CountingMarshRietschBijection.lean))
- `Counting.marshRietsch_column_exchange` ([SchubertCounting/Paper/CountingMarshRietschColumnExchange.lean](../SchubertCounting/Paper/CountingMarshRietschColumnExchange.lean))
- `Counting.marshRietsch_chart_compatibility` ([SchubertCounting/Paper/CountingMarshRietschChartSteps.lean](../SchubertCounting/Paper/CountingMarshRietschChartSteps.lean))
- `Counting.exists_marshRietsch_chart` ([SchubertCounting/Paper/CountingMarshRietschChartSteps.lean](../SchubertCounting/Paper/CountingMarshRietschChartSteps.lean))
- `Counting.marshRietsch_step_entries` ([SchubertCounting/Paper/CountingMarshRietschChartSteps.lean](../SchubertCounting/Paper/CountingMarshRietschChartSteps.lean))
- `Counting.sameFlag_marshRietschPrefix` ([SchubertCounting/Paper/CountingMarshRietschChartSteps.lean](../SchubertCounting/Paper/CountingMarshRietschChartSteps.lean))
- `Counting.isIntermediateFlag_marshRietsch_iff` ([SchubertCounting/Paper/CountingMarshRietschDeodhar.lean](../SchubertCounting/Paper/CountingMarshRietschDeodhar.lean))

### Equation (4.39) (`eq:chart-step`)

Status: **formalized**

- `Counting.marshRietsch_column_exchange` ([SchubertCounting/Paper/CountingMarshRietschColumnExchange.lean](../SchubertCounting/Paper/CountingMarshRietschColumnExchange.lean))
- `Counting.exists_marshRietsch_chart` ([SchubertCounting/Paper/CountingMarshRietschChartSteps.lean](../SchubertCounting/Paper/CountingMarshRietschChartSteps.lean))
- `Counting.marshRietsch_chart_compatibility` ([SchubertCounting/Paper/CountingMarshRietschChartSteps.lean](../SchubertCounting/Paper/CountingMarshRietschChartSteps.lean))

### Equation (4.40) (`eq:prefix-chart`)

Status: **formalized**

- `Counting.marshRietsch_chart_compatibility` ([SchubertCounting/Paper/CountingMarshRietschChartSteps.lean](../SchubertCounting/Paper/CountingMarshRietschChartSteps.lean))
- `Counting.marshRietsch_column_exchange` ([SchubertCounting/Paper/CountingMarshRietschColumnExchange.lean](../SchubertCounting/Paper/CountingMarshRietschColumnExchange.lean))
- `Counting.marshRietschPrefix_lower` ([SchubertCounting/Paper/CountingMarshRietschChart.lean](../SchubertCounting/Paper/CountingMarshRietschChart.lean))
- `Counting.chartPrefix_lower` ([SchubertCounting/Paper/CountingMarshRietschInduction.lean](../SchubertCounting/Paper/CountingMarshRietschInduction.lean))

### Lemma 4.41 (`lem:omission-tensor`)

Status: **formalized**

- `Counting.omission_tensor_of_reduced_word` ([SchubertCounting/Paper/CountingOmissionTensor.lean](../SchubertCounting/Paper/CountingOmissionTensor.lean))
- `Counting.omissionReflections` ([SchubertCounting/Paper/CountingOmissionReflections.lean](../SchubertCounting/Paper/CountingOmissionReflections.lean))
- `Counting.reflectSeq` ([SchubertCounting/Paper/CountingOmissionReflections.lean](../SchubertCounting/Paper/CountingOmissionReflections.lean))
- `Counting.reflectIncrements` ([SchubertCounting/Paper/CountingOmissionReflections.lean](../SchubertCounting/Paper/CountingOmissionReflections.lean))
- `Counting.reflectSeq_reverse` ([SchubertCounting/Paper/CountingOmissionReflections.lean](../SchubertCounting/Paper/CountingOmissionReflections.lean))
- `Counting.pivotStepCost_reflectAt` ([SchubertCounting/Paper/CountingOmissionReflections.lean](../SchubertCounting/Paper/CountingOmissionReflections.lean))
- `Counting.LowerBruhatForm.exists_columnReflections` ([SchubertCounting/Paper/CountingOmissionTrace.lean](../SchubertCounting/Paper/CountingOmissionTrace.lean))

### Equation (4.42) (`eq:omission-tensor`)

Status: **formalized**

- `Counting.omission_tensor_of_reduced_word` ([SchubertCounting/Paper/CountingOmissionTensor.lean](../SchubertCounting/Paper/CountingOmissionTensor.lean))
- `Counting.DeodharPath.exists_omission_tensor_of_repr` ([SchubertCounting/Paper/CountingTriangleLatticeChart.lean](../SchubertCounting/Paper/CountingTriangleLatticeChart.lean))

### Equation (4.43) (`eq:step-change`)

Status: **formalized**

- `Counting.exchangeTensor_step_change` ([SchubertCounting/Paper/CountingOmissionTensor.lean](../SchubertCounting/Paper/CountingOmissionTensor.lean))

### Equation (4.44) (`eq:omission-change`)

Status: **formalized**

- `Counting.exchangeTensor_omission_change` ([SchubertCounting/Paper/CountingOmissionTensor.lean](../SchubertCounting/Paper/CountingOmissionTensor.lean))

### Equation (4.45) (`eq:three-decompositions`)

Status: **formalized**

- `Counting.three_flag_decompositions_of_charts` ([SchubertCounting/Paper/CountingThreeFlagCharts.lean](../SchubertCounting/Paper/CountingThreeFlagCharts.lean))
- `Counting.IsMarshRietschChart` ([SchubertCounting/Paper/CountingThreeFlagCharts.lean](../SchubertCounting/Paper/CountingThreeFlagCharts.lean))
- `Counting.exists_marshRietschChart` ([SchubertCounting/Paper/CountingThreeFlagCharts.lean](../SchubertCounting/Paper/CountingThreeFlagCharts.lean))
- `Counting.three_flag_decompositions` ([SchubertCounting/Paper/CountingOmissionTensor.lean](../SchubertCounting/Paper/CountingOmissionTensor.lean))
- `Counting.omissionTensorSum` ([SchubertCounting/Paper/CountingOmissionTensor.lean](../SchubertCounting/Paper/CountingOmissionTensor.lean))

### Corollary 4.46 (`cor:lattice-indices`)

Status: **formalized**

- `Counting.lattice_indices_of_decompositions` ([SchubertCounting/Paper/CountingLatticeIndicesTriangular.lean](../SchubertCounting/Paper/CountingLatticeIndicesTriangular.lean))
- `Counting.diagramMoves` ([SchubertCounting/Paper/CountingDiagramMoves.lean](../SchubertCounting/Paper/CountingDiagramMoves.lean))
- `Counting.closure_eq_of_triangular` ([SchubertCounting/Paper/CountingPivotMoves.lean](../SchubertCounting/Paper/CountingPivotMoves.lean))
- `Counting.moveIncrements_sub_mem` ([SchubertCounting/Paper/CountingPivotMoves.lean](../SchubertCounting/Paper/CountingPivotMoves.lean))
- `Counting.reflectSeq_sub_perm_mem` ([SchubertCounting/Paper/CountingPivotMoves.lean](../SchubertCounting/Paper/CountingPivotMoves.lean))
- `Counting.pivotValues_rev_eq_diagonal` ([SchubertCounting/Paper/CountingDiagramMoves.lean](../SchubertCounting/Paper/CountingDiagramMoves.lean))
- `Counting.monge_target_bases_division` ([SchubertCounting/Paper/CountingTargetBasesDivision.lean](../SchubertCounting/Paper/CountingTargetBasesDivision.lean))

### Remark 4.48 (`rem:pivot-splines`)

Status: **formalized**

The three identities are proved for each exchange of pivot vectors; the interpretation through the spline modules of [Les25] is not formalized.

- `Counting.pivotSpline_sub_eq_eta` ([SchubertCounting/Paper/CountingPivotSplines.lean](../SchubertCounting/Paper/CountingPivotSplines.lean))
- `Counting.splineDot_swap_sub_eq_xi` ([SchubertCounting/Paper/CountingPivotSplines.lean](../SchubertCounting/Paper/CountingPivotSplines.lean))
- `Counting.pivotSpline_perm_mul` ([SchubertCounting/Paper/CountingPivotSplines.lean](../SchubertCounting/Paper/CountingPivotSplines.lean))
- `Counting.pivotSpline` ([SchubertCounting/Paper/CountingPivotSplines.lean](../SchubertCounting/Paper/CountingPivotSplines.lean))
- `Counting.splineDot` ([SchubertCounting/Paper/CountingPivotSplines.lean](../SchubertCounting/Paper/CountingPivotSplines.lean))
- `Counting.rootMultiple` ([SchubertCounting/Paper/CountingPivotSplines.lean](../SchubertCounting/Paper/CountingPivotSplines.lean))

### Lemma 4.49 (`lem:label-ramification`)

Status: **formalized**

- `Counting.label_ramification_index_residue` ([SchubertCounting/Paper/CountingLabelValueGroups.lean](../SchubertCounting/Paper/CountingLabelValueGroups.lean))
- `Counting.chart_label_ramification_residue` ([SchubertCounting/Paper/CountingValueLatticeLabelRamification.lean](../SchubertCounting/Paper/CountingValueLatticeLabelRamification.lean))
- `Counting.intermediateResidueDegree_eq_one` ([SchubertCounting/Paper/CountingValueLatticeResidueDegree.lean](../SchubertCounting/Paper/CountingValueLatticeResidueDegree.lean))

### Corollary 4.50 (`cor:three-lattices`)

Status: **formalized**

- `Counting.chart_label_three_lattices` ([SchubertCounting/Paper/CountingTriangleLatticeChartLabel.lean](../SchubertCounting/Paper/CountingTriangleLatticeChartLabel.lean))
- `Counting.ThreeFlagSpanData.three_lattice_join_and_indices` ([SchubertCounting/Paper/CountingTriangleLatticeThreeGroups.lean](../SchubertCounting/Paper/CountingTriangleLatticeThreeGroups.lean))

### Corollary 4.51 (`cor:label-torsor`)

Status: **formalized**

- `Counting.label_value_group_quotient` ([SchubertCounting/Paper/CountingLabelValueGroups.lean](../SchubertCounting/Paper/CountingLabelValueGroups.lean))
- `Counting.Label.exists_valueQuotientEquiv` ([SchubertCounting/Paper/CountingValueLatticeQuotient.lean](../SchubertCounting/Paper/CountingValueLatticeQuotient.lean))
- `Counting.label_fiber_value_lattice` ([SchubertCounting/Paper/CountingValueLatticeLabelTorsor.lean](../SchubertCounting/Paper/CountingValueLatticeLabelTorsor.lean))

### Lemma 4.52 (`lem:solution-embeddings`)

Status: **formalized**

- `Counting.generic_solution_field_embeddings` ([SchubertCounting/Paper/CountingValueLatticeSolutionSeparable.lean](../SchubertCounting/Paper/CountingValueLatticeSolutionSeparable.lean))
- `Counting.exists_solutionField_embedding_equiv` ([SchubertCounting/Paper/CountingValueLatticeSolutionEmbeddings.lean](../SchubertCounting/Paper/CountingValueLatticeSolutionEmbeddings.lean))
- `Counting.solutionField_finite` ([SchubertCounting/Paper/CountingValueLatticeSolutionEmbeddings.lean](../SchubertCounting/Paper/CountingValueLatticeSolutionEmbeddings.lean))
- `Counting.solutionProjection_isSeparable` ([SchubertCounting/Paper/CountingValueLatticeSolutionProjection.lean](../SchubertCounting/Paper/CountingValueLatticeSolutionProjection.lean))

### Corollary 4.53 (`cor:label-extensions`)

Status: **formalized**

The extensions are the valuations of $\Bbbk(g,q\_0)$ with values in the same group that agree with $\nu\_\omega$ on $\Bbbk(g)$, and the consistent labels are taken as in (3.13). That the $\nu\_L$ exhaust the extensions is proved by applying Theorem 4.5 to each extension, without the fundamental inequality of [Kuh11].

- `Counting.generic_label_valuation_extensions` ([SchubertCounting/Paper/CountingValueLatticeSolutionExtensionCorollary.lean](../SchubertCounting/Paper/CountingValueLatticeSolutionExtensionCorollary.lean))
- `Counting.exists_solutionValuation_label_equiv` ([SchubertCounting/Paper/CountingValueLatticeSolutionExtensions.lean](../SchubertCounting/Paper/CountingValueLatticeSolutionExtensions.lean))
- `Counting.solutionValuation_ramification_residue` ([SchubertCounting/Paper/CountingValueLatticeSolutionExtensionInvariants.lean](../SchubertCounting/Paper/CountingValueLatticeSolutionExtensionInvariants.lean))
- `Counting.solutionValuation_consistent_label` ([SchubertCounting/Paper/CountingValueLatticeSolutionValuationLabels.lean](../SchubertCounting/Paper/CountingValueLatticeSolutionValuationLabels.lean))
- `Counting.solutionValuation_eq_of_label_values` ([SchubertCounting/Paper/CountingValueLatticeSolutionValuations.lean](../SchubertCounting/Paper/CountingValueLatticeSolutionValuations.lean))

### Remark 4.54 (`rem:nonunit-weights`)

Status: **formalized**

The two labels, found in the paper by a computer search, are proved here; for $k$ copies there are exactly $\binom{k}{j}$ consistent labels of weight $2^j$ for each $j$.

- `Counting.RankExample.example_labels_exact` ([SchubertCounting/Paper/CountingRankExampleExact.lean](../SchubertCounting/Paper/CountingRankExampleExact.lean))
- `Counting.RankExample.example_repeated_schubert_count` ([SchubertCounting/Paper/CountingRankBlockCount.lean](../SchubertCounting/Paper/CountingRankBlockCount.lean))
- `Counting.RankExample.example_repeated_label_histogram` ([SchubertCounting/Paper/CountingRankBlockHistogram.lean](../SchubertCounting/Paper/CountingRankBlockHistogram.lean))
- `Counting.exists_stdChartLabels_repeatPerm_equiv` ([SchubertCounting/Paper/CountingBlockRepeatedLabels.lean](../SchubertCounting/Paper/CountingBlockRepeatedLabels.lean))
- `Counting.chartSolutionOppBlockSumEquivProd` ([SchubertCounting/Paper/CountingBlockSolutionProduct.lean](../SchubertCounting/Paper/CountingBlockSolutionProduct.lean))
- `Counting.RankExample.PathValuation.first_path_valuations` ([SchubertCounting/Paper/CountingRankValuationFirst.lean](../SchubertCounting/Paper/CountingRankValuationFirst.lean))
- `Counting.RankExample.PathValuation.second_path_valuations` ([SchubertCounting/Paper/CountingRankValuationSecond.lean](../SchubertCounting/Paper/CountingRankValuationSecond.lean))

### Example 5.1 (`ex:minor-cancellation`)

Status: **formalized**

- `Counting.ex_minor_cancellation_termwise` ([SchubertCounting/Paper/CountingMinorCancellationSummary.lean](../SchubertCounting/Paper/CountingMinorCancellationSummary.lean))
- `Counting.ex2_allowed_positions` ([SchubertCounting/Paper/CountingMinorCancellationAnchors.lean](../SchubertCounting/Paper/CountingMinorCancellationAnchors.lean))
- `Counting.ex2_spaceElem` ([SchubertCounting/Paper/CountingMinorCancellationAnchors.lean](../SchubertCounting/Paper/CountingMinorCancellationAnchors.lean))
- `Counting.shearX_ex2a` ([SchubertCounting/Paper/CountingExamples.lean](../SchubertCounting/Paper/CountingExamples.lean))
- `Counting.shearX_ex2b` ([SchubertCounting/Paper/CountingExamples.lean](../SchubertCounting/Paper/CountingExamples.lean))
- `Counting.ex2_LGInv_eq` ([SchubertCounting/Paper/CountingMinorCancellationAnchors.lean](../SchubertCounting/Paper/CountingMinorCancellationAnchors.lean))
- `Counting.ex2_chart_matrix` ([SchubertCounting/Paper/CountingMinorCancellationAnchors.lean](../SchubertCounting/Paper/CountingMinorCancellationAnchors.lean))
- `Counting.ex2_incidence_apply` ([SchubertCounting/Paper/CountingMinorCancellationAnchors.lean](../SchubertCounting/Paper/CountingMinorCancellationAnchors.lean))
- `Counting.ex2_example_exponentMatrix` ([SchubertCounting/Paper/CountingMinorCancellationLabel.lean](../SchubertCounting/Paper/CountingMinorCancellationLabel.lean))
- `Counting.ex2_example_label_weight` ([SchubertCounting/Paper/CountingMinorCancellationLabel.lean](../SchubertCounting/Paper/CountingMinorCancellationLabel.lean))
- `Counting.ex2_example_anchor_positions` ([SchubertCounting/Paper/CountingMinorCancellationLabel.lean](../SchubertCounting/Paper/CountingMinorCancellationLabel.lean))
- `Counting.ex2_free_entries` ([SchubertCounting/Paper/CountingMinorCancellationAnchors.lean](../SchubertCounting/Paper/CountingMinorCancellationAnchors.lean))
- `Counting.ex2_anchorRows_42_43` ([SchubertCounting/Paper/CountingMinorCancellationDelta.lean](../SchubertCounting/Paper/CountingMinorCancellationDelta.lean))
- `Counting.ex2_anchorDet` ([SchubertCounting/Paper/CountingMinorCancellationDelta.lean](../SchubertCounting/Paper/CountingMinorCancellationDelta.lean))
- `Counting.ex2_anchorGraph_eq` ([SchubertCounting/Paper/CountingMinorCancellationGraph.lean](../SchubertCounting/Paper/CountingMinorCancellationGraph.lean))
- `Counting.ex2_coeff_43` ([SchubertCounting/Paper/CountingMinorCancellationDelta.lean](../SchubertCounting/Paper/CountingMinorCancellationDelta.lean))
- `Counting.ex2_parameter_valuations` ([SchubertCounting/Paper/CountingMinorCancellationNaive.lean](../SchubertCounting/Paper/CountingMinorCancellationNaive.lean))
- `Counting.isConsistent_ex2ChartLabel_of_monge` ([SchubertCounting/Paper/CountingMinorCancellationConsistency.lean](../SchubertCounting/Paper/CountingMinorCancellationConsistency.lean))
- `Counting.ex_minor_cancellation_label` ([SchubertCounting/Paper/CountingMinorCancellationConsistency.lean](../SchubertCounting/Paper/CountingMinorCancellationConsistency.lean))
- `Counting.termwiseMin` ([SchubertCounting/Paper/CountingMinorCancellationNaive.lean](../SchubertCounting/Paper/CountingMinorCancellationNaive.lean))
- `Counting.ex2_termwise_overestimate` ([SchubertCounting/Paper/CountingMinorCancellationNaive.lean](../SchubertCounting/Paper/CountingMinorCancellationNaive.lean))
- `Counting.ex2CancelledMinor_eq` ([SchubertCounting/Paper/CountingMinorCancellationExample.lean](../SchubertCounting/Paper/CountingMinorCancellationExample.lean))
- `Counting.ex2_example_label_values` ([SchubertCounting/Paper/CountingMinorCancellationLabel.lean](../SchubertCounting/Paper/CountingMinorCancellationLabel.lean))

### Definition 5.2 (`def:gauss-valuation`)

Status: **formalized**

- `Counting.CentralMultivar.gaussValuation` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussWeight` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussVar` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussConst` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussVar_commute_const` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussVar_commute` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussValuation_zero` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussValuation_eq_inf'` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussValuation_single` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussValuation_var` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussValuation_const` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.gaussWeight_eq_gaussCosts` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.weightedGauss` ([SchubertCounting/Paper/CountingCentralGaussValued.lean](../SchubertCounting/Paper/CountingCentralGaussValued.lean))
- `Counting.CentralMultivar.weightedTerm` ([SchubertCounting/Paper/CountingCentralGaussValued.lean](../SchubertCounting/Paper/CountingCentralGaussValued.lean))

### Lemma 5.4 (`lem:gauss-valuation`)

Status: **formalized**

- `Counting.CentralMultivar.gauss_valuation` ([SchubertCounting/Paper/CountingGaussValuation.lean](../SchubertCounting/Paper/CountingGaussValuation.lean))
- `Counting.CentralMultivar.weightedGauss_multiplicative` ([SchubertCounting/Paper/CountingCentralGaussOre.lean](../SchubertCounting/Paper/CountingCentralGaussOre.lean))
- `Counting.CentralMultivar.ofPoly_injective` ([SchubertCounting/Paper/CountingCentralMultivarOre.lean](../SchubertCounting/Paper/CountingCentralMultivarOre.lean))
- `Counting.CentralMultivar.weightedGauss_rightFractions` ([SchubertCounting/Paper/CountingCentralGaussOre.lean](../SchubertCounting/Paper/CountingCentralGaussOre.lean))
- `Counting.CentralMultivar.weightedGaussFrac` ([SchubertCounting/Paper/CountingCentralGaussOre.lean](../SchubertCounting/Paper/CountingCentralGaussOre.lean))
- `Counting.CentralMultivar.weightedGaussFrac_ofPoly` ([SchubertCounting/Paper/CountingCentralGaussOre.lean](../SchubertCounting/Paper/CountingCentralGaussOre.lean))
- `Counting.CentralMultivar.weightedGaussFrac_right_div` ([SchubertCounting/Paper/CountingCentralGaussOre.lean](../SchubertCounting/Paper/CountingCentralGaussOre.lean))

### Proposition 5.5 (`prop:graphbounds`)

Status: **formalized**

The statement takes as hypotheses a generic matrix $T$ with $\nu(T\_e)=\omega\_e$ and a point $r\in\mathrm{Par}\_\omega(L)$, which Lemma 2.40 provides over an algebraically closed field; the final assertion is stated for the criterion of (5.6) over $K$ and over $F$.

- `Counting.Spec.graphbounds_min` ([SchubertCounting/Paper/CountingSpecGraphbounds.lean](../SchubertCounting/Paper/CountingSpecGraphbounds.lean))
- `Counting.Spec.graphbounds` ([SchubertCounting/Paper/CountingSpecGraphbounds.lean](../SchubertCounting/Paper/CountingSpecGraphbounds.lean))
- `Counting.Spec.isConsistentOver_congr_field` ([SchubertCounting/Paper/CountingSpecAnchorGauss.lean](../SchubertCounting/Paper/CountingSpecAnchorGauss.lean))

### Equation (5.6) (`eq:anchor-valuation`)

Status: **formalized**

- `Counting.Spec.graphbounds_min` ([SchubertCounting/Paper/CountingSpecGraphbounds.lean](../SchubertCounting/Paper/CountingSpecGraphbounds.lean))
- `Counting.Spec.isConsistentOver_iff_min` ([SchubertCounting/Paper/CountingSpecAnchorGauss.lean](../SchubertCounting/Paper/CountingSpecAnchorGauss.lean))

### Lemma 5.7 (`lem:real-specialization`)

Status: **formalized**

- `Counting.Spec.real_specialization` ([SchubertCounting/Paper/CountingSpecReal.lean](../SchubertCounting/Paper/CountingSpecReal.lean))
- `Counting.Spec.exists_eps_forall` ([SchubertCounting/Paper/CountingSpecReal.lean](../SchubertCounting/Paper/CountingSpecReal.lean))

### Corollary 5.8 (`cor:gauss-specialization`)

Status: **formalized**

- `Counting.Spec.gauss_specialization` ([SchubertCounting/Paper/CountingSpecGauss.lean](../SchubertCounting/Paper/CountingSpecGauss.lean))
- `Counting.Spec.gauss_specialization_family` ([SchubertCounting/Paper/CountingSpecGauss.lean](../SchubertCounting/Paper/CountingSpecGauss.lean))
- `Counting.Spec.lexGauss` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.trivialGauss` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.trivialValuation` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.lexGauss_algebraMap` ([SchubertCounting/Paper/CountingSpecGauss.lean](../SchubertCounting/Paper/CountingSpecGauss.lean))
- `Counting.Spec.trivialGauss_algebraMap` ([SchubertCounting/Paper/CountingSpecGauss.lean](../SchubertCounting/Paper/CountingSpecGauss.lean))

### Lemma 5.9 (`lem:constant-output`)

Status: **formalized**

- `Counting.Spec.constant_output` ([SchubertCounting/Paper/CountingSpecConstantOutput.lean](../SchubertCounting/Paper/CountingSpecConstantOutput.lean))
- `Counting.Spec.PiecewiseAffineFamilyOn` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.PiecewiseAffineFamilyOn.exists_closed_cover` ([SchubertCounting/Paper/CountingSpecPiecewise.lean](../SchubertCounting/Paper/CountingSpecPiecewise.lean))
- `Counting.chart_real_piecewise_outputs_const` ([SchubertCounting/Paper/CountingChartOutputRigidity.lean](../SchubertCounting/Paper/CountingChartOutputRigidity.lean))
- `Counting.label_costSpan` ([SchubertCounting/Paper/CountingLabelCostSpan.lean](../SchubertCounting/Paper/CountingLabelCostSpan.lean))

### Equation (5.10) (`eq:line`)

Status: **formalized**

- `Counting.Spec.constant_output` ([SchubertCounting/Paper/CountingSpecConstantOutput.lean](../SchubertCounting/Paper/CountingSpecConstantOutput.lean))

### Equation (5.12) (`eq:matrix-specialization`)

Status: **formalized**

- `Counting.Spec.matrix_specialization` ([SchubertCounting/Paper/CountingSpecCoefficient.lean](../SchubertCounting/Paper/CountingSpecCoefficient.lean))
- `Counting.Spec.specRing` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.specMap` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.specMap_eq` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))

### Lemma 5.13 (`lem:coefficient-specialization`)

Status: **formalized**

- `Counting.Spec.coefficient_specialization` ([SchubertCounting/Paper/CountingSpecCoefficientLimit.lean](../SchubertCounting/Paper/CountingSpecCoefficientLimit.lean))
- `Counting.Spec.coefficient_affine` ([SchubertCounting/Paper/CountingSpecCoefficient.lean](../SchubertCounting/Paper/CountingSpecCoefficient.lean))
- `Counting.Spec.coefficient_limit` ([SchubertCounting/Paper/CountingSpecCoefficientLimit.lean](../SchubertCounting/Paper/CountingSpecCoefficientLimit.lean))
- `Counting.Spec.OrdSeparates` ([SchubertCounting/Paper/CountingSpecCoefficientLimit.lean](../SchubertCounting/Paper/CountingSpecCoefficientLimit.lean))
- `Counting.Spec.specGauss` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.scaledValuation` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.PiecewiseAffineOn` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.piecewiseAffineOn_inf'` ([SchubertCounting/Paper/CountingSpecCoefficient.lean](../SchubertCounting/Paper/CountingSpecCoefficient.lean))
- `Counting.Spec.PiecewiseAffineOn.sub` ([SchubertCounting/Paper/CountingSpecCoefficient.lean](../SchubertCounting/Paper/CountingSpecCoefficient.lean))
- `Counting.Spec.eventually_specGauss_poly` ([SchubertCounting/Paper/CountingSpecCoefficientLimit.lean](../SchubertCounting/Paper/CountingSpecCoefficientLimit.lean))
- `Counting.Spec.eventually_le_specGauss_poly` ([SchubertCounting/Paper/CountingSpecCoefficientLimit.lean](../SchubertCounting/Paper/CountingSpecCoefficientLimit.lean))

### Equation (5.14) (`eq:incidence-block-rows`)

Status: **formalized**

- `Counting.Spec.incidence_blockRows` ([SchubertCounting/Paper/CountingSpecAnchorDet.lean](../SchubertCounting/Paper/CountingSpecAnchorDet.lean))
- `Counting.Spec.blockRows` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))

### Lemma 5.15 (`lem:anchor-specialization`)

Status: **formalized**

- `Counting.Spec.anchor_specialization` ([SchubertCounting/Paper/CountingSpecAnchor.lean](../SchubertCounting/Paper/CountingSpecAnchor.lean))
- `Counting.Spec.anchorSpecMin` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.blockAnchorMin` ([SchubertCounting/Paper/CountingSpecDefs.lean](../SchubertCounting/Paper/CountingSpecDefs.lean))
- `Counting.Spec.anchor_invertible_of_eventual` ([SchubertCounting/Paper/CountingSpecAnchorDet.lean](../SchubertCounting/Paper/CountingSpecAnchorDet.lean))

### Equation (5.17) (`eq:anchor-determinant-valuation`)

Status: **formalized**

- `Counting.Spec.anchor_determinant_valuation` ([SchubertCounting/Paper/CountingSpecAnchorDet.lean](../SchubertCounting/Paper/CountingSpecAnchorDet.lean))
- `Counting.Spec.det_formalMatZ_allowed` ([SchubertCounting/Paper/CountingSpecAnchorDet.lean](../SchubertCounting/Paper/CountingSpecAnchorDet.lean))

### Equation (5.18) (`eq:anchor-determinant-upper-bound`)

Status: **formalized**

- `Counting.Spec.anchor_determinant_upper_bound` ([SchubertCounting/Paper/CountingSpecAnchorDet.lean](../SchubertCounting/Paper/CountingSpecAnchorDet.lean))
- `Counting.Spec.le_val_det` ([SchubertCounting/Paper/CountingSpecAnchorDet.lean](../SchubertCounting/Paper/CountingSpecAnchorDet.lean))

### Equation (5.19) (`eq:anchor-real-min`)

Status: **formalized**

- `Counting.Spec.anchor_real_min` ([SchubertCounting/Paper/CountingSpecAnchor.lean](../SchubertCounting/Paper/CountingSpecAnchor.lean))
- `Counting.Spec.inf_transfer` ([SchubertCounting/Paper/CountingSpecAnchor.lean](../SchubertCounting/Paper/CountingSpecAnchor.lean))
- `Counting.Spec.isConsistentOver_iff_min` ([SchubertCounting/Paper/CountingSpecAnchorGauss.lean](../SchubertCounting/Paper/CountingSpecAnchorGauss.lean))

### Equation (5.20) (`eq:specialized-anchor-product`)

Status: **formalized**

- `Counting.Spec.specialized_anchor_product` ([SchubertCounting/Paper/CountingSpecAnchorProduct.lean](../SchubertCounting/Paper/CountingSpecAnchorProduct.lean))
- `Counting.Spec.map_mul_inv_apply` ([SchubertCounting/Paper/CountingSpecAnchorProduct.lean](../SchubertCounting/Paper/CountingSpecAnchorProduct.lean))
- `Counting.Spec.polySpec` ([SchubertCounting/Paper/CountingSpecAnchorProduct.lean](../SchubertCounting/Paper/CountingSpecAnchorProduct.lean))

### Equation (5.21) (`eq:anchor-specialized-min`)

Status: **formalized**

- `Counting.Spec.anchor_specialized_min` ([SchubertCounting/Paper/CountingSpecAnchor.lean](../SchubertCounting/Paper/CountingSpecAnchor.lean))
- `Counting.Spec.LimitsTo` ([SchubertCounting/Paper/CountingSpecAnchorLimit.lean](../SchubertCounting/Paper/CountingSpecAnchorLimit.lean))
- `Counting.Spec.limitsTo_specGauss` ([SchubertCounting/Paper/CountingSpecAnchorLimit.lean](../SchubertCounting/Paper/CountingSpecAnchorLimit.lean))
- `Counting.Spec.LimitsTo.inf` ([SchubertCounting/Paper/CountingSpecAnchorLimit.lean](../SchubertCounting/Paper/CountingSpecAnchorLimit.lean))
- `Counting.Spec.LimitsTo.add_const` ([SchubertCounting/Paper/CountingSpecAnchorLimit.lean](../SchubertCounting/Paper/CountingSpecAnchorLimit.lean))

### Lemma 5.22 (`lem:prime`)

Status: **formalized**

- `Counting.Spec.prime_label` ([SchubertCounting/Paper/CountingSpecPrime.lean](../SchubertCounting/Paper/CountingSpecPrime.lean))
- `Counting.Spec.rat_iff_zmod` ([SchubertCounting/Paper/CountingSpecPrime.lean](../SchubertCounting/Paper/CountingSpecPrime.lean))
- `Counting.Spec.ordl` ([SchubertCounting/Paper/CountingSpecPrimeCriteria.lean](../SchubertCounting/Paper/CountingSpecPrimeCriteria.lean))
- `Counting.Spec.ordSeparates_ordl` ([SchubertCounting/Paper/CountingSpecPrimeCriteria.lean](../SchubertCounting/Paper/CountingSpecPrimeCriteria.lean))
- `Counting.Spec.exists_chart_psiAnchor` ([SchubertCounting/Paper/CountingSpecPrimeChart.lean](../SchubertCounting/Paper/CountingSpecPrimeChart.lean))

### Equation (5.23) (`eq:prime-criteria-finite`)

Status: **formalized**

- `Counting.Spec.prime_criteria_finite` ([SchubertCounting/Paper/CountingSpecPrimeCriteria.lean](../SchubertCounting/Paper/CountingSpecPrimeCriteria.lean))
- `Counting.Spec.primeMin` ([SchubertCounting/Paper/CountingSpecPrimeCriteria.lean](../SchubertCounting/Paper/CountingSpecPrimeCriteria.lean))
- `Counting.Spec.scalarBlock` ([SchubertCounting/Paper/CountingSpecPrimeCriteria.lean](../SchubertCounting/Paper/CountingSpecPrimeCriteria.lean))

### Equation (5.24) (`eq:prime-criteria-rational`)

Status: **formalized**

- `Counting.Spec.prime_criteria_rational` ([SchubertCounting/Paper/CountingSpecPrime.lean](../SchubertCounting/Paper/CountingSpecPrime.lean))

### Equation (5.25) (`eq:prime-valuation-path`)

Status: **formalized**

- `Counting.Spec.prime_valuation_path` ([SchubertCounting/Paper/CountingSpecPrimeCriteria.lean](../SchubertCounting/Paper/CountingSpecPrimeCriteria.lean))
- `Counting.Spec.primeMin_eq` ([SchubertCounting/Paper/CountingSpecPrimeCriteria.lean](../SchubertCounting/Paper/CountingSpecPrimeCriteria.lean))
- `Counting.Spec.weightedGaussFrac_linear` ([SchubertCounting/Paper/CountingSpecLinear.lean](../SchubertCounting/Paper/CountingSpecLinear.lean))

### Remark 5.26 (`rem:basis-dependence`)

Status: **formalized**

- `Counting.RankSeven.remark_basis_dependence` ([SchubertCounting/Paper/CountingRankSevenRemark.lean](../SchubertCounting/Paper/CountingRankSevenRemark.lean))
- `Counting.RankSeven.seven_consistentLabels_std` ([SchubertCounting/Paper/CountingRankSevenRemark.lean](../SchubertCounting/Paper/CountingRankSevenRemark.lean))
- `Counting.RankSeven.seven_consistentLabels_quad` ([SchubertCounting/Paper/CountingRankSevenRemark.lean](../SchubertCounting/Paper/CountingRankSevenRemark.lean))
- `Counting.RankSeven.seven_schubertCoefficient` ([SchubertCounting/Paper/CountingRankSevenCount.lean](../SchubertCounting/Paper/CountingRankSevenCount.lean))
- `Counting.RankSeven.sevenLabel_weight` ([SchubertCounting/Paper/CountingRankSevenLabels.lean](../SchubertCounting/Paper/CountingRankSevenLabels.lean))
- `Counting.RankSeven.sevenLabel_injective` ([SchubertCounting/Paper/CountingRankSevenLabels.lean](../SchubertCounting/Paper/CountingRankSevenLabels.lean))
- `Counting.RankSeven.linearIndependent_quadWeight` ([SchubertCounting/Paper/CountingRankSevenWeights.lean](../SchubertCounting/Paper/CountingRankSevenWeights.lean))
- `Counting.RankSeven.isStrictMonge_quadWeight` ([SchubertCounting/Paper/CountingRankSevenWeights.lean](../SchubertCounting/Paper/CountingRankSevenWeights.lean))

### Lemma 5.27 (`lem:cyclic-division`)

Status: **formalized**

The proof that $\mathcal D$ has no zero divisors uses an $s$-adic weight on $\mathcal D$, as in the valuation-theoretic proof cited from [Wad02], instead of the cyclic algebra construction of [Lam01].

- `Counting.CyclicText.cyclic_division` ([SchubertCounting/Paper/CountingGenRealCyclic.lean](../SchubertCounting/Paper/CountingGenRealCyclic.lean))
- `Counting.CyclicText.mem_cycText_iff_sum` ([SchubertCounting/Paper/CountingGenRealCyclic.lean](../SchubertCounting/Paper/CountingGenRealCyclic.lean))
- `Counting.CyclicText.cyclicSplitRight` ([SchubertCounting/Paper/CountingGenRealCyclic.lean](../SchubertCounting/Paper/CountingGenRealCyclic.lean))

### Lemma 5.28 (`lem:transcendental-extension`)

Status: **formalized**

- `Counting.GenText.transcendental_extension_gen` ([SchubertCounting/Paper/CountingGenTextLemma.lean](../SchubertCounting/Paper/CountingGenTextLemma.lean))
- `Counting.GenText.transcendental_extension_cyc` ([SchubertCounting/Paper/CountingGenTextLemma.lean](../SchubertCounting/Paper/CountingGenTextLemma.lean))
- `Counting.CyclicText.transcendental_extension` ([SchubertCounting/Paper/CountingGenRealCyclic.lean](../SchubertCounting/Paper/CountingGenRealCyclic.lean))

### Proposition 5.29 (`prop:generic`)

Status: **formalized**

The proof realizes $\mathcal D(z)$ and $F\_{\mathrm{spl}}(z)$ in Mal'cev--Neumann series and compares the leading terms of $A$, of its matrix entries and of their determinant, instead of writing $A=P/f$ and applying (5.30) to $A^{-1}$.

- `Counting.GenText.generic_gen` ([SchubertCounting/Paper/CountingGenTextGeneric.lean](../SchubertCounting/Paper/CountingGenTextGeneric.lean))
- `Counting.GenText.generic_text_gen` ([SchubertCounting/Paper/CountingGenTextDet.lean](../SchubertCounting/Paper/CountingGenTextDet.lean))
- `Counting.GenText.splitFraction_gauss` ([SchubertCounting/Paper/CountingGenTextGauss.lean](../SchubertCounting/Paper/CountingGenTextGauss.lean))
- `Counting.GaussSeries.generic_text` ([SchubertCounting/Paper/CountingCyclicTextSplitValue.lean](../SchubertCounting/Paper/CountingCyclicTextSplitValue.lean))
- `Counting.GaussSeries.textSplit` ([SchubertCounting/Paper/CountingCyclicTextSplitValue.lean](../SchubertCounting/Paper/CountingCyclicTextSplitValue.lean))
- `Counting.GaussSeries.splitCentralFraction_gauss` ([SchubertCounting/Paper/CountingCyclicRationalGauss.lean](../SchubertCounting/Paper/CountingCyclicRationalGauss.lean))

### Equation (5.30) (`eq:generic-det-bound`)

Status: **formalized**

- `Counting.GenText.generic_det_bound_gen` ([SchubertCounting/Paper/CountingGenTextDet.lean](../SchubertCounting/Paper/CountingGenTextDet.lean))
- `Counting.GenText.generic_det_bound_cyc` ([SchubertCounting/Paper/CountingGenTextDet.lean](../SchubertCounting/Paper/CountingGenTextDet.lean))
- `Counting.GaussSeries.generic_det_bound` ([SchubertCounting/Paper/CountingGenRealDet.lean](../SchubertCounting/Paper/CountingGenRealDet.lean))
- `Counting.GaussSeries.card_nsmul_le_valuation_det` ([SchubertCounting/Paper/CountingGenRealDet.lean](../SchubertCounting/Paper/CountingGenRealDet.lean))

### Proposition 5.31 (`prop:generic-realization`)

Status: **formalized**

- `Counting.GenReal.generic_realization` ([SchubertCounting/Paper/CountingGenRealization.lean](../SchubertCounting/Paper/CountingGenRealization.lean))
- `Counting.GenReal.generic_realization_matrices` ([SchubertCounting/Paper/CountingGenRealField.lean](../SchubertCounting/Paper/CountingGenRealField.lean))
- `Counting.GenReal.genZ_map` ([SchubertCounting/Paper/CountingGenRealField.lean](../SchubertCounting/Paper/CountingGenRealField.lean))
- `Counting.GenReal.scalar_mem_realAlg` ([SchubertCounting/Paper/CountingGenRealField.lean](../SchubertCounting/Paper/CountingGenRealField.lean))
- `Counting.GenReal.generic_realization_valuation` ([SchubertCounting/Paper/CountingGenRealValuation.lean](../SchubertCounting/Paper/CountingGenRealValuation.lean))
- `Counting.GenReal.realAlg_valuation` ([SchubertCounting/Paper/CountingGenRealAlgValuation.lean](../SchubertCounting/Paper/CountingGenRealAlgValuation.lean))
- `Counting.GenReal.realization_extension_text` ([SchubertCounting/Paper/CountingGenRealExtension.lean](../SchubertCounting/Paper/CountingGenRealExtension.lean))
- `Counting.GenReal.extText` ([SchubertCounting/Paper/CountingGenRealExtension.lean](../SchubertCounting/Paper/CountingGenRealExtension.lean))
- `Counting.GenReal.extTensor_bijective` ([SchubertCounting/Paper/CountingGenRealExtension.lean](../SchubertCounting/Paper/CountingGenRealExtension.lean))
- `Counting.GenReal.realZ` ([SchubertCounting/Paper/CountingGenRealField.lean](../SchubertCounting/Paper/CountingGenRealField.lean))
- `Counting.GenReal.realZ_apply` ([SchubertCounting/Paper/CountingGenRealField.lean](../SchubertCounting/Paper/CountingGenRealField.lean))

### Equation (5.35) (`eq:generic-anchors`)

Status: **formalized**

- `Counting.OpTransfer.generic_anchors` ([SchubertCounting/Paper/CountingOpCoeffAnchors.lean](../SchubertCounting/Paper/CountingOpCoeffAnchors.lean))
- `Counting.OpTransfer.opIncidence_eq_incMatrix` ([SchubertCounting/Paper/CountingOpCoeffAnchors.lean](../SchubertCounting/Paper/CountingOpCoeffAnchors.lean))
- `Counting.OpTransfer.opAnchor_eq_incRows` ([SchubertCounting/Paper/CountingOpCoeffAnchors.lean](../SchubertCounting/Paper/CountingOpCoeffAnchors.lean))
- `Counting.OpTransfer.generic_anchors_op` ([SchubertCounting/Paper/CountingOpCoeffAnchors.lean](../SchubertCounting/Paper/CountingOpCoeffAnchors.lean))

### Proposition 5.36 (`prop:transfer`)

Status: **formalized**

- `Counting.OpTransfer.transfer_blocks` ([SchubertCounting/Paper/CountingOpCoeffTransfer.lean](../SchubertCounting/Paper/CountingOpCoeffTransfer.lean))
- `Counting.OpTransfer.coeffMin` ([SchubertCounting/Paper/CountingOpCoeffTransfer.lean](../SchubertCounting/Paper/CountingOpCoeffTransfer.lean))
- `Counting.OpTransfer.opCoeff` ([SchubertCounting/Paper/CountingOpCoeffField.lean](../SchubertCounting/Paper/CountingOpCoeffField.lean))
- `Counting.OpTransfer.coeffGauss` ([SchubertCounting/Paper/CountingOpCoeffField.lean](../SchubertCounting/Paper/CountingOpCoeffField.lean))
- `Counting.OpTransfer.CoeffField` ([SchubertCounting/Paper/CountingOpCoeffField.lean](../SchubertCounting/Paper/CountingOpCoeffField.lean))

### Equation (5.37) (`eq:operator-criterion`)

Status: **formalized**

- `Counting.OpTransfer.coeffMin` ([SchubertCounting/Paper/CountingOpCoeffTransfer.lean](../SchubertCounting/Paper/CountingOpCoeffTransfer.lean))
- `Counting.OpTransfer.transfer_blocks` ([SchubertCounting/Paper/CountingOpCoeffTransfer.lean](../SchubertCounting/Paper/CountingOpCoeffTransfer.lean))
- `Counting.OpTransfer.coeffMin_eq_psi` ([SchubertCounting/Paper/CountingOpCoeffTransfer.lean](../SchubertCounting/Paper/CountingOpCoeffTransfer.lean))
- `Counting.OpTransfer.coeffMin_anchor` ([SchubertCounting/Paper/CountingOpCoeffTransfer.lean](../SchubertCounting/Paper/CountingOpCoeffTransfer.lean))

### Equation (5.38) (`eq:operator-ordinary`)

Status: **formalized**

- `Counting.OpTransfer.operator_ordinary` ([SchubertCounting/Paper/CountingOpTransferCriteria.lean](../SchubertCounting/Paper/CountingOpTransferCriteria.lean))
- `Counting.OpTransfer.det_ne_zero_of_consistent` ([SchubertCounting/Paper/CountingOpTransferCriteria.lean](../SchubertCounting/Paper/CountingOpTransferCriteria.lean))

### Equation (5.39) (`eq:operator-generic`)

Status: **formalized**

- `Counting.OpTransfer.operator_generic_blocks` ([SchubertCounting/Paper/CountingOpCoeffTransfer.lean](../SchubertCounting/Paper/CountingOpCoeffTransfer.lean))

### Equation (5.40) (`eq:matrix-valuation-path`)

Status: **formalized**

- `Counting.OpTransfer.matrix_valuation_path` ([SchubertCounting/Paper/CountingOpTransferPath.lean](../SchubertCounting/Paper/CountingOpTransferPath.lean))

### Equation (5.41) (`eq:transfer-output`)

Status: **formalized**

- `Counting.OpTransfer.transfer_output` ([SchubertCounting/Paper/CountingOpTransferOutput.lean](../SchubertCounting/Paper/CountingOpTransferOutput.lean))
- `Counting.OpTransfer.mu_piecewise` ([SchubertCounting/Paper/CountingOpTransferOutput.lean](../SchubertCounting/Paper/CountingOpTransferOutput.lean))

### Example 6.3 (`ex:anchor-pencil`)

Status: **formalized**

- `Counting.Linearize.ex63_S41` ([SchubertCounting/Paper/CountingLinearizeExample.lean](../SchubertCounting/Paper/CountingLinearizeExample.lean))
- `Counting.Linearize.ex63_S42` ([SchubertCounting/Paper/CountingLinearizeExample.lean](../SchubertCounting/Paper/CountingLinearizeExample.lean))
- `Counting.Linearize.ex63_updates` ([SchubertCounting/Paper/CountingLinearizeExample.lean](../SchubertCounting/Paper/CountingLinearizeExample.lean))
- `Counting.Linearize.ex63Mat` ([SchubertCounting/Paper/CountingLinearizeExample.lean](../SchubertCounting/Paper/CountingLinearizeExample.lean))
- `Counting.Linearize.ex63_mulVec` ([SchubertCounting/Paper/CountingLinearizeExample.lean](../SchubertCounting/Paper/CountingLinearizeExample.lean))
- `Counting.Linearize.ex63Mat_eq_eval` ([SchubertCounting/Paper/CountingLinearizeExample.lean](../SchubertCounting/Paper/CountingLinearizeExample.lean))
- `Counting.Linearize.ex63_inv_apply` ([SchubertCounting/Paper/CountingLinearizeExample.lean](../SchubertCounting/Paper/CountingLinearizeExample.lean))

### Construction 6.4 (`con:linearize-incidence`)

Status: **formalized**

- `Counting.Linearize.upds` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.rowUpds` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.colUpds` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.Unk` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.Eqn` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.hold` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.lhs` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.rhs` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.IsSol` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.lhsLin` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Linearize.coeffs` ([SchubertCounting/Paper/CountingLinearizeDef.lean](../SchubertCounting/Paper/CountingLinearizeDef.lean))
- `Counting.Incidence.evalOverRing` ([SchubertCounting/Paper/CountingIncidencePencil.lean](../SchubertCounting/Paper/CountingIncidencePencil.lean))

### Lemma 6.6 (`lem:linearized-anchors`)

Status: **formalized**

- `Counting.Linearize.linearized_anchors` ([SchubertCounting/Paper/CountingLinearizeLemma.lean](../SchubertCounting/Paper/CountingLinearizeLemma.lean))
- `Counting.Linearize.bijective_iff_existsUnique` ([SchubertCounting/Paper/CountingLinearizeLemma.lean](../SchubertCounting/Paper/CountingLinearizeLemma.lean))
- `Counting.Linearize.sigma_of_isSol` ([SchubertCounting/Paper/CountingLinearizeLemma.lean](../SchubertCounting/Paper/CountingLinearizeLemma.lean))
- `Counting.Linearize.lhsLin_eq_eval` ([SchubertCounting/Paper/CountingLinearizeEval.lean](../SchubertCounting/Paper/CountingLinearizeEval.lean))
- `Counting.Linearize.length_upds_le` ([SchubertCounting/Paper/CountingLinearizeEval.lean](../SchubertCounting/Paper/CountingLinearizeEval.lean))
- `Counting.Linearize.foldl_upds` ([SchubertCounting/Paper/CountingLinearizeMatrix.lean](../SchubertCounting/Paper/CountingLinearizeMatrix.lean))
- `Counting.Linearize.eq_run_of_updEqs` ([SchubertCounting/Paper/CountingLinearizeRun.lean](../SchubertCounting/Paper/CountingLinearizeRun.lean))

### Equation (6.8) (`eq:vectorized-products`)

Status: **formalized**

Here $\mathrm{vec}$ lists the entries of a matrix column by column, so the two tensor factors are interchanged: $Z\_i=\mathrm{Id}\_h\otimes\mathbf X\_i$ and $Z\_{m\_F+j}=\mathbf Y\_j\otimes\mathrm{Id}\_h$.

- `Counting.AnchorBlock.vectorized_products` ([SchubertCounting/Paper/CountingLinearizeVec.lean](../SchubertCounting/Paper/CountingLinearizeVec.lean))
- `Counting.AnchorBlock.xOp_mulVec_vecC` ([SchubertCounting/Paper/CountingLinearizeVec.lean](../SchubertCounting/Paper/CountingLinearizeVec.lean))
- `Counting.AnchorBlock.yOp_mulVec_vecC` ([SchubertCounting/Paper/CountingLinearizeVec.lean](../SchubertCounting/Paper/CountingLinearizeVec.lean))

### Lemma 6.10 (`lem:anchor-pencil`)

Status: **formalized**

- `Counting.AnchorBlock.lin_anchor_pencil` ([SchubertCounting/Paper/CountingLinearizeAnchorInput.lean](../SchubertCounting/Paper/CountingLinearizeAnchorInput.lean))
- `Counting.LinearizeCode.linPencilCode_FP` ([SchubertCounting/Paper/CountingLinearizeCodeEntry.lean](../SchubertCounting/Paper/CountingLinearizeCodeEntry.lean))
- `Counting.AnchorBlock.linPencilCode_eq` ([SchubertCounting/Paper/CountingLinearizeCode.lean](../SchubertCounting/Paper/CountingLinearizeCode.lean))
- `Counting.AnchorBlock.linSize_le` ([SchubertCounting/Paper/CountingLinearizeAnchor.lean](../SchubertCounting/Paper/CountingLinearizeAnchor.lean))
- `Counting.AnchorBlock.isUnit_linSquare_iff` ([SchubertCounting/Paper/CountingLinearizeAnchorLemma.lean](../SchubertCounting/Paper/CountingLinearizeAnchorLemma.lean))
- `Counting.AnchorBlock.qSquare_linCoeffs_mulVec` ([SchubertCounting/Paper/CountingLinearizeAnchor.lean](../SchubertCounting/Paper/CountingLinearizeAnchor.lean))
- `Counting.AnchorBlock.linCoeffs` ([SchubertCounting/Paper/CountingLinearizeAnchor.lean](../SchubertCounting/Paper/CountingLinearizeAnchor.lean))
- `Counting.AnchorBlock.isUnit_linSquare_iff_blockSquare` ([SchubertCounting/Paper/CountingLinearizeBridge.lean](../SchubertCounting/Paper/CountingLinearizeBridge.lean))
- `Counting.AnchorBlock.anchor_pencil` ([SchubertCounting/Paper/CountingAnchorBlockLemma.lean](../SchubertCounting/Paper/CountingAnchorBlockLemma.lean))

### Equation (6.11) (`eq:anchor-input`)

Status: **formalized**

- `Counting.AnchorBlock.lin_anchor_coeff` ([SchubertCounting/Paper/CountingLinearizeAnchorInput.lean](../SchubertCounting/Paper/CountingLinearizeAnchorInput.lean))
- `Counting.AnchorBlock.linSquare_inv_eq_qOutput` ([SchubertCounting/Paper/CountingLinearizeBridge.lean](../SchubertCounting/Paper/CountingLinearizeBridge.lean))
- `Counting.AnchorBlock.anchor_input` ([SchubertCounting/Paper/CountingAnchorBlockLemma.lean](../SchubertCounting/Paper/CountingAnchorBlockLemma.lean))

### Theorem 6.12 (`thm:scalar`)

Status: **formalized**

Here the input is one binary string, from which polynomial-time functions read the multiplication table of the field and the integers $m\_F$, $m\_G$ and $s$.

- `Counting.ProbePair.probePairBlocksRawS_correct` ([SchubertCounting/Paper/CountingProbePairRunBlocks.lean](../SchubertCounting/Paper/CountingProbePairRunBlocks.lean))
- `Counting.ProbePair.probePairBlocksRawS_FP` ([SchubertCounting/Paper/CountingProbePairCodeBlocks.lean](../SchubertCounting/Paper/CountingProbePairCodeBlocks.lean))
- `Counting.ProbePair.probePairMinOrder_multiple` ([SchubertCounting/Paper/CountingProbePairRunBlocks.lean](../SchubertCounting/Paper/CountingProbePairRunBlocks.lean))
- `Counting.ProbePair.probePairH0` ([SchubertCounting/Paper/CountingProbePairCodeSizes.lean](../SchubertCounting/Paper/CountingProbePairCodeSizes.lean))
- `Counting.ProbePair.probePairH0_unary` ([SchubertCounting/Paper/CountingProbePairCodeSizes.lean](../SchubertCounting/Paper/CountingProbePairCodeSizes.lean))
- `Counting.ProbePair.probePairH0_pos` ([SchubertCounting/Paper/CountingProbePairRunBlocks.lean](../SchubertCounting/Paper/CountingProbePairRunBlocks.lean))
- `Counting.ProbePair.probePairBlocksZ_FP` ([SchubertCounting/Paper/CountingProbePairRunFP.lean](../SchubertCounting/Paper/CountingProbePairRunFP.lean))
- `Counting.ProbePair.answer_core` ([SchubertCounting/Paper/CountingProbePairRunCore.lean](../SchubertCounting/Paper/CountingProbePairRunCore.lean))
- `Counting.ProbePair.tblRun_runRel` ([SchubertCounting/Paper/CountingProbePairRunChain.lean](../SchubertCounting/Paper/CountingProbePairRunChain.lean))
- `Counting.ProbePair.pair_answers` ([SchubertCounting/Paper/CountingProbePairRunPair.lean](../SchubertCounting/Paper/CountingProbePairRunPair.lean))
- `Counting.ProbePair.runRel_correct` ([SchubertCounting/Paper/CountingProbePairRunDigits.lean](../SchubertCounting/Paper/CountingProbePairRunDigits.lean))
- `Counting.ProbePair.iter_correct` ([SchubertCounting/Paper/CountingProbePairRunIter.lean](../SchubertCounting/Paper/CountingProbePairRunIter.lean))

### Corollary 6.13 (`cor:vector-valuations`)

Status: **formalized**

Here the input is one binary string, from which polynomial-time functions read the multiplication table of the field and the integers $m\_F$, $m\_G$ and $s$.

- `Counting.VectorBlocks.vectorBlocksRaw_correct` ([SchubertCounting/Paper/CountingVectorBlocksCorollary.lean](../SchubertCounting/Paper/CountingVectorBlocksCorollary.lean))
- `Counting.VectorBlocks.vectorBlocksRaw_FP` ([SchubertCounting/Paper/CountingVectorBlocksRunFP.lean](../SchubertCounting/Paper/CountingVectorBlocksRunFP.lean))
- `Counting.VectorBlocks.vbH_computable` ([SchubertCounting/Paper/CountingVectorBlocksCorollary.lean](../SchubertCounting/Paper/CountingVectorBlocksCorollary.lean))
- `Counting.VectorBlocks.vectorBlocksRaw` ([SchubertCounting/Paper/CountingVectorBlocksRun.lean](../SchubertCounting/Paper/CountingVectorBlocksRun.lean))
- `Counting.VectorBlocks.blockValue` ([SchubertCounting/Paper/CountingVectorBlocksRun.lean](../SchubertCounting/Paper/CountingVectorBlocksRun.lean))
- `Counting.VectorBlocks.blockValue_vectorBlocksRaw` ([SchubertCounting/Paper/CountingVectorBlocksRun.lean](../SchubertCounting/Paper/CountingVectorBlocksRun.lean))
- `Counting.VectorBlocks.ratCode` ([SchubertCounting/Paper/CountingVectorBlocksRatCode.lean](../SchubertCounting/Paper/CountingVectorBlocksRatCode.lean))
- `Counting.VectorBlocks.codeEntry_ratCode` ([SchubertCounting/Paper/CountingVectorBlocksRatCode.lean](../SchubertCounting/Paper/CountingVectorBlocksRatCode.lean))
- `Counting.VectorBlocks.vbDen` ([SchubertCounting/Paper/CountingVectorBlocksPack.lean](../SchubertCounting/Paper/CountingVectorBlocksPack.lean))
- `Counting.VectorBlocks.vbBound` ([SchubertCounting/Paper/CountingVectorBlocksPack.lean](../SchubertCounting/Paper/CountingVectorBlocksPack.lean))
- `Counting.VectorBlocks.vbRadix` ([SchubertCounting/Paper/CountingVectorBlocksPack.lean](../SchubertCounting/Paper/CountingVectorBlocksPack.lean))
- `Counting.VectorBlocks.vbExp` ([SchubertCounting/Paper/CountingVectorBlocksPack.lean](../SchubertCounting/Paper/CountingVectorBlocksPack.lean))
- `Counting.VectorBlocks.vbExp_pack` ([SchubertCounting/Paper/CountingVectorBlocksPack.lean](../SchubertCounting/Paper/CountingVectorBlocksPack.lean))
- `Counting.VectorBlocks.intDigits_vbNum` ([SchubertCounting/Paper/CountingVectorBlocksPack.lean](../SchubertCounting/Paper/CountingVectorBlocksPack.lean))
- `Counting.VectorBlocks.vbDen_pos` ([SchubertCounting/Paper/CountingVectorBlocksPack.lean](../SchubertCounting/Paper/CountingVectorBlocksPack.lean))
- `Counting.VectorBlocks.productBlocksRawS_order` ([SchubertCounting/Paper/CountingVectorBlocksRunCorrect.lean](../SchubertCounting/Paper/CountingVectorBlocksRunCorrect.lean))
- `Counting.VectorBlocks.digW_decode` ([SchubertCounting/Paper/CountingVectorBlocksRunCorrect.lean](../SchubertCounting/Paper/CountingVectorBlocksRunCorrect.lean))
- `Counting.VectorBlocks.isUnit_substitutions` ([SchubertCounting/Paper/CountingVectorBlocksClaims.lean](../SchubertCounting/Paper/CountingVectorBlocksClaims.lean))
- `Counting.VectorBlocks.isUnit_qSquare_iff_initial` ([SchubertCounting/Paper/CountingVectorBlocksClaims.lean](../SchubertCounting/Paper/CountingVectorBlocksClaims.lean))
- `Counting.VectorBlocks.productBlocksRawS_vector` ([SchubertCounting/Paper/CountingVectorBlocksAnswer.lean](../SchubertCounting/Paper/CountingVectorBlocksAnswer.lean))
- `Counting.VectorBlocks.decode_vectorBlock` ([SchubertCounting/Paper/CountingVectorBlocks.lean](../SchubertCounting/Paper/CountingVectorBlocks.lean))
- `Counting.VectorBlocks.vectorBlock_order` ([SchubertCounting/Paper/CountingVectorBlocks.lean](../SchubertCounting/Paper/CountingVectorBlocks.lean))
- `Counting.VectorBlocks.blockMinValue` ([SchubertCounting/Paper/CountingVectorBlocks.lean](../SchubertCounting/Paper/CountingVectorBlocks.lean))
- `Counting.VectorBlocks.qOutput_single` ([SchubertCounting/Paper/CountingVectorBlocks.lean](../SchubertCounting/Paper/CountingVectorBlocks.lean))
- `Counting.VectorBlocks.answerOrder` ([SchubertCounting/Paper/CountingVectorBlocksAnswer.lean](../SchubertCounting/Paper/CountingVectorBlocksAnswer.lean))
- `Counting.VectorValuation.vectorValuation_order` ([SchubertCounting/Paper/CountingVectorValuationCorollary.lean](../SchubertCounting/Paper/CountingVectorValuationCorollary.lean))
- `Counting.VectorValuation.isUnit_scalarOrdinarySquare_iff` ([SchubertCounting/Paper/CountingVectorValuationPencil.lean](../SchubertCounting/Paper/CountingVectorValuationPencil.lean))
- `Counting.VectorValuation.pack` ([SchubertCounting/Paper/CountingVectorPacking.lean](../SchubertCounting/Paper/CountingVectorPacking.lean))
- `Counting.VectorValuation.pack_lt_pack_iff` ([SchubertCounting/Paper/CountingVectorPacking.lean](../SchubertCounting/Paper/CountingVectorPacking.lean))
- `Counting.VectorValuation.unpack_pack` ([SchubertCounting/Paper/CountingVectorPacking.lean](../SchubertCounting/Paper/CountingVectorPacking.lean))

### Equation (6.14) (`eq:monomial-degree-bound`)

Status: **formalized**

- `Counting.VectorBlocks.monomial_degree_bound` ([SchubertCounting/Paper/CountingVectorBlocksClaims.lean](../SchubertCounting/Paper/CountingVectorBlocksClaims.lean))
- `Counting.VectorBlocks.PencilMonomial` ([SchubertCounting/Paper/CountingVectorBlocksClaims.lean](../SchubertCounting/Paper/CountingVectorBlocksClaims.lean))
- `Counting.VectorValuation.small_det` ([SchubertCounting/Paper/CountingVectorValuationBounds.lean](../SchubertCounting/Paper/CountingVectorValuationBounds.lean))
- `Counting.VectorValuation.small_adjugate` ([SchubertCounting/Paper/CountingVectorValuationBounds.lean](../SchubertCounting/Paper/CountingVectorValuationBounds.lean))

### Equation (6.15) (`eq:monomial-valuation-difference`)

Status: **formalized**

- `Counting.VectorBlocks.monomial_valuation_difference` ([SchubertCounting/Paper/CountingVectorBlocksClaims.lean](../SchubertCounting/Paper/CountingVectorBlocksClaims.lean))
- `Counting.VectorBlocks.monomial_valuation_bound` ([SchubertCounting/Paper/CountingVectorBlocksClaims.lean](../SchubertCounting/Paper/CountingVectorBlocksClaims.lean))
- `Counting.VectorBlocks.PencilMonomial` ([SchubertCounting/Paper/CountingVectorBlocksClaims.lean](../SchubertCounting/Paper/CountingVectorBlocksClaims.lean))

### Theorem 6.16 (`thm:admissibility`)

Status: **formalized**

Here consistency is tested with complex coefficients, which gives the consistent labels over every algebraically closed field.

- `Counting.AnchorPencil.consistencyBasisInP_anchorPencil` ([SchubertCounting/Paper/CountingAnchorPencilAdmissibility.lean](../SchubertCounting/Paper/CountingAnchorPencilAdmissibility.lean))
- `Counting.ConsistencyBasisInP` ([SchubertCounting/Paper/CountingConsistencyBasis.lean](../SchubertCounting/Paper/CountingConsistencyBasis.lean))
- `Counting.DecidesConsistencyBasis` ([SchubertCounting/Paper/CountingConsistencyBasis.lean](../SchubertCounting/Paper/CountingConsistencyBasis.lean))
- `Counting.basisCode` ([SchubertCounting/Paper/CountingAnchorBasisCode.lean](../SchubertCounting/Paper/CountingAnchorBasisCode.lean))
- `Counting.AnchorPencil.anchorPencilTest_mem_P` ([SchubertCounting/Paper/CountingAnchorPencilAdmissibility.lean](../SchubertCounting/Paper/CountingAnchorPencilAdmissibility.lean))
- `Counting.AnchorPencil.anchorPencilTest_decides` ([SchubertCounting/Paper/CountingAnchorPencilAdmissibility.lean](../SchubertCounting/Paper/CountingAnchorPencilAdmissibility.lean))
- `Counting.AnchorBlock.blockTestAccepts_iff` ([SchubertCounting/Paper/CountingAnchorBlockAccept.lean](../SchubertCounting/Paper/CountingAnchorBlockAccept.lean))
- `Counting.AnchorBlock.blockTest_iff` ([SchubertCounting/Paper/CountingAnchorBlockAccept.lean](../SchubertCounting/Paper/CountingAnchorBlockAccept.lean))
- `Counting.AnchorBlock.blockTestAccepts_fpPred` ([SchubertCounting/Paper/CountingAnchorBlockVerifierFP.lean](../SchubertCounting/Paper/CountingAnchorBlockVerifierFP.lean))
- `Counting.AnchorBlock.coeffMin_eq_blocks` ([SchubertCounting/Paper/CountingAnchorBlockAccept.lean](../SchubertCounting/Paper/CountingAnchorBlockAccept.lean))
- `Counting.AnchorBlock.coeffMin_anchorRows` ([SchubertCounting/Paper/CountingAnchorBlockAccept.lean](../SchubertCounting/Paper/CountingAnchorBlockAccept.lean))
- `Counting.AnchorBlock.blkAnswer_iff` ([SchubertCounting/Paper/CountingAnchorBlockAnswer.lean](../SchubertCounting/Paper/CountingAnchorBlockAnswer.lean))
- `Counting.AnchorBlock.decode_blockOrder` ([SchubertCounting/Paper/CountingAnchorBlockDecode.lean](../SchubertCounting/Paper/CountingAnchorBlockDecode.lean))
- `Counting.AnchorBlock.decode_blockOrder_blocks` ([SchubertCounting/Paper/CountingVectorBlocksAnchor.lean](../SchubertCounting/Paper/CountingVectorBlocksAnchor.lean))
- `Counting.AnchorBlock.blockOrder_eq_blockMin` ([SchubertCounting/Paper/CountingVectorBlocksAnchor.lean](../SchubertCounting/Paper/CountingVectorBlocksAnchor.lean))

### Construction 6.17 (`con:monge-basis`)

Status: **formalized**

- `Counting.stdWeight` ([SchubertCounting/Paper/CountingWeights.lean](../SchubertCounting/Paper/CountingWeights.lean))
- `Counting.linearIndependent_stdWeight` ([SchubertCounting/Paper/CountingWeights.lean](../SchubertCounting/Paper/CountingWeights.lean))
- `Counting.isStrictMonge_stdWeight` ([SchubertCounting/Paper/CountingWeights.lean](../SchubertCounting/Paper/CountingWeights.lean))
- `Counting.AnchorBasis.stdCode_mem_FP` ([SchubertCounting/Paper/CountingConsistencyBasis.lean](../SchubertCounting/Paper/CountingConsistencyBasis.lean))
- `Counting.AnchorBasis.stdCode_eq` ([SchubertCounting/Paper/CountingConsistencyBasis.lean](../SchubertCounting/Paper/CountingConsistencyBasis.lean))

### Lemma 7.2 (`lem:rectangular-obstruction`)

Status: **formalized**

- `Counting.rectDiv_obstruction` ([SchubertCounting/Paper/CountingRectDivObstruction.lean](../SchubertCounting/Paper/CountingRectDivObstruction.lean))

### Equation (7.3) (`eq:rectangular-kernel-bound`)

Status: **formalized**

- `Counting.rectDiv_kernel_bound` ([SchubertCounting/Paper/CountingRectDivObstruction.lean](../SchubertCounting/Paper/CountingRectDivObstruction.lean))

### Equation (7.5) (`eq:rectangular-component`)

Status: **formalized**

- `Counting.rectDiv_component` ([SchubertCounting/Paper/CountingRectDivObstruction.lean](../SchubertCounting/Paper/CountingRectDivObstruction.lean))
- `Counting.rectGroup` ([SchubertCounting/Paper/CountingRectDivObstruction.lean](../SchubertCounting/Paper/CountingRectDivObstruction.lean))

### Construction 7.6 (`con:rectangular-substitution`)

Status: **formalized**

- `Counting.rectDivSubst` ([SchubertCounting/Paper/CountingRectDivSubst.lean](../SchubertCounting/Paper/CountingRectDivSubst.lean))
- `Counting.RectLayout` ([SchubertCounting/Paper/CountingRectDivSubst.lean](../SchubertCounting/Paper/CountingRectDivSubst.lean))
- `Counting.rectDivLagrange` ([SchubertCounting/Paper/CountingRectDivSubst.lean](../SchubertCounting/Paper/CountingRectDivSubst.lean))
- `Counting.rectDivInterp` ([SchubertCounting/Paper/CountingRectDivSubst.lean](../SchubertCounting/Paper/CountingRectDivSubst.lean))
- `Counting.rectDivStd` ([SchubertCounting/Paper/CountingRectDivSubst.lean](../SchubertCounting/Paper/CountingRectDivSubst.lean))
- `Counting.rectDivStd_distinct` ([SchubertCounting/Paper/CountingRectDivSubst.lean](../SchubertCounting/Paper/CountingRectDivSubst.lean))

### Equation (7.7) (`eq:rectangular-evaluation`)

Status: **formalized**

- `Counting.rectDivSubst_eval` ([SchubertCounting/Paper/CountingRectDivSubst.lean](../SchubertCounting/Paper/CountingRectDivSubst.lean))

### Lemma 7.8 (`lem:polynomial-vanishing`)

Status: **formalized**

- `Counting.rectDiv_polynomial_vanishing` ([SchubertCounting/Paper/CountingRectDivVanishing.lean](../SchubertCounting/Paper/CountingRectDivVanishing.lean))
- `Counting.rectDiv_vanishing_trunc` ([SchubertCounting/Paper/CountingRectDivVanishing.lean](../SchubertCounting/Paper/CountingRectDivVanishing.lean))
- `Counting.rectDiv_vanishing_int` ([SchubertCounting/Paper/CountingRectDivVanishing.lean](../SchubertCounting/Paper/CountingRectDivVanishing.lean))

### Equation (7.9) (`eq:polynomial-vanishing`)

Status: **formalized**

The order hypothesis is $d\le\mathrm{ord}(\gamma)$ with the convention that an element of infinite order has order $0$, so $\gamma$ must have finite order; every application has $\gamma$ in a finite field.

- `Counting.rectDiv_polynomial_vanishing` ([SchubertCounting/Paper/CountingRectDivVanishing.lean](../SchubertCounting/Paper/CountingRectDivVanishing.lean))

### Equation (7.10) (`eq:folded-homomorphism`)

Status: **formalized**

- `Counting.rectDivHatHom` ([SchubertCounting/Paper/CountingRectDivHat.lean](../SchubertCounting/Paper/CountingRectDivHat.lean))
- `Counting.rectDivHat` ([SchubertCounting/Paper/CountingRectDivHat.lean](../SchubertCounting/Paper/CountingRectDivHat.lean))
- `Counting.rectDivRho` ([SchubertCounting/Paper/CountingRectDivHat.lean](../SchubertCounting/Paper/CountingRectDivHat.lean))
- `Counting.rectDivHat_mul` ([SchubertCounting/Paper/CountingRectDivHat.lean](../SchubertCounting/Paper/CountingRectDivHat.lean))

### Equation (7.12) (`eq:folded-leading-coefficients`)

Status: **formalized**

- `Counting.rectDivFolded_lead` ([SchubertCounting/Paper/CountingRectDivFolded.lean](../SchubertCounting/Paper/CountingRectDivFolded.lean))
- `Counting.rectDivLeadDiag` ([SchubertCounting/Paper/CountingRectDivFolded.lean](../SchubertCounting/Paper/CountingRectDivFolded.lean))

### Equation (7.13) (`eq:folded-determinant-degree`)

Status: **formalized**

- `Counting.rectDivFolded_det` ([SchubertCounting/Paper/CountingRectDivFolded.lean](../SchubertCounting/Paper/CountingRectDivFolded.lean))

### Equation (7.14) (`eq:folded-vanishing`)

Status: **formalized**

- `Counting.rectDivFolded_window` ([SchubertCounting/Paper/CountingRectDivVanishing.lean](../SchubertCounting/Paper/CountingRectDivVanishing.lean))

### Equation (7.15) (`eq:folded-divisibility`)

Status: **formalized**

- `Counting.rectDiv_window_dvd` ([SchubertCounting/Paper/CountingRectDivVanishing.lean](../SchubertCounting/Paper/CountingRectDivVanishing.lean))

### Proposition 7.16 (`prop:rectangular-test`)

Status: **formalized**

- `Counting.rectDiv_test` ([SchubertCounting/Paper/CountingRectDivTest.lean](../SchubertCounting/Paper/CountingRectDivTest.lean))
- `Counting.rectDiv_injective_of_noLoss` ([SchubertCounting/Paper/CountingRectDivTest.lean](../SchubertCounting/Paper/CountingRectDivTest.lean))
- `Counting.rectDiv_center_finiteDimensional` ([SchubertCounting/Paper/CountingRectDivTest.lean](../SchubertCounting/Paper/CountingRectDivTest.lean))

### Equation (7.18) (`eq:rectangular-kernel`)

Status: **formalized**

- `Counting.rectDiv_kernel_eq` ([SchubertCounting/Paper/CountingRectDivSpaces.lean](../SchubertCounting/Paper/CountingRectDivSpaces.lean))

### Equation (7.19) (`eq:interpolant-dimensions`)

Status: **formalized**

- `Counting.rectDiv_interpolant_dims` ([SchubertCounting/Paper/CountingRectDivSpaces.lean](../SchubertCounting/Paper/CountingRectDivSpaces.lean))
- `Counting.rectDivSpace` ([SchubertCounting/Paper/CountingRectDivSpaces.lean](../SchubertCounting/Paper/CountingRectDivSpaces.lean))
- `Counting.rectDivSpaceAt_finrank` ([SchubertCounting/Paper/CountingRectDivSpaces.lean](../SchubertCounting/Paper/CountingRectDivSpaces.lean))

### Equation (7.20) (`eq:input-stretch`)

Status: **formalized**

- `Counting.rectDiv_input_stretch` ([SchubertCounting/Paper/CountingRectDivSpaces.lean](../SchubertCounting/Paper/CountingRectDivSpaces.lean))

### Equation (7.22) (`eq:long-stretches`)

Status: **formalized**

- `Counting.rectDiv_long_stretches` ([SchubertCounting/Paper/CountingRectDivOutput.lean](../SchubertCounting/Paper/CountingRectDivOutput.lean))

### Equation (7.23) (`eq:rectangular-dimension-bound`)

Status: **formalized**

- `Counting.rectDiv_dimension_bound` ([SchubertCounting/Paper/CountingRectDivTest.lean](../SchubertCounting/Paper/CountingRectDivTest.lean))

### Equation (7.24) (`eq:det-order-pivots`)

Status: **formalized**

Here $\mathrm{orddet}\_\mu$ is defined as the sum of the pivot valuations from Gaussian elimination, without the Dieudonné determinant; the formalized statement is that every Bruhat normal form gives this same sum.

- `Counting.detOrder_eq_pivots` ([SchubertCounting/Paper/CountingDetOrderLemma.lean](../SchubertCounting/Paper/CountingDetOrderLemma.lean))

### Lemma 7.25 (`lem:det-order`)

Status: **formalized**

Here $\mathrm{orddet}\_\mu$ is defined as the sum of the pivot valuations, without the Dieudonné determinant; both assertions, cited in the paper from [Dra83] and [Oki23], are proved here.

- `Counting.det_order` ([SchubertCounting/Paper/CountingDetOrderLemma.lean](../SchubertCounting/Paper/CountingDetOrderLemma.lean))
- `Counting.detOrder_map_eq` ([SchubertCounting/Paper/CountingDetOrderLemma.lean](../SchubertCounting/Paper/CountingDetOrderLemma.lean))
- `Counting.detOrder_scalar` ([SchubertCounting/Paper/CountingDetOrderLemma.lean](../SchubertCounting/Paper/CountingDetOrderLemma.lean))

### Lemma 7.27 (`lem:cyclic-kernel`)

Status: **formalized**

- `Counting.cyclic_kernel_frob` ([SchubertCounting/Paper/CountingCyclicKernel2.lean](../SchubertCounting/Paper/CountingCyclicKernel2.lean))
- `Counting.cyclic_kernel` ([SchubertCounting/Paper/CountingCyclicKernel.lean](../SchubertCounting/Paper/CountingCyclicKernel.lean))

### Equation (7.28) (`eq:cyclic-kernel-bound`)

Status: **formalized**

- `Counting.cycKernel_bound` ([SchubertCounting/Paper/CountingCyclicKernelRank.lean](../SchubertCounting/Paper/CountingCyclicKernelRank.lean))

### Equation (7.29) (`eq:kernel-frobenius`)

Status: **formalized**

- `Counting.cycSquare_frobenius` ([SchubertCounting/Paper/CountingCyclicKernelDeform.lean](../SchubertCounting/Paper/CountingCyclicKernelDeform.lean))
- `Counting.cycSquare_frobenius_frac` ([SchubertCounting/Paper/CountingCyclicKernelDeform.lean](../SchubertCounting/Paper/CountingCyclicKernelDeform.lean))
- `Counting.cycSquare_frobenius_at` ([SchubertCounting/Paper/CountingCyclicKernelDeform.lean](../SchubertCounting/Paper/CountingCyclicKernelDeform.lean))

### Equation (7.31) (`eq:cyclic-rank-comparison`)

Status: **formalized**

- `Counting.cycRank_comparison` ([SchubertCounting/Paper/CountingCyclicKernelRank.lean](../SchubertCounting/Paper/CountingCyclicKernelRank.lean))

### Equation (7.32) (`eq:cyclic-nullity-bound`)

Status: **formalized**

- `Counting.cycNullity_bound` ([SchubertCounting/Paper/CountingCyclicKernelRank.lean](../SchubertCounting/Paper/CountingCyclicKernelRank.lean))
- `Counting.cycKernel_bound` ([SchubertCounting/Paper/CountingCyclicKernelRank.lean](../SchubertCounting/Paper/CountingCyclicKernelRank.lean))

### Equation (7.33) (`eq:kernel-scalar-coordinates`)

Status: **formalized**

- `Counting.cycKernel_coordinates` ([SchubertCounting/Paper/CountingCyclicKernel.lean](../SchubertCounting/Paper/CountingCyclicKernel.lean))

### Equation (7.34) (`eq:kernel-coordinate-product`)

Status: **formalized**

- `Counting.cycKernel_coordinates` ([SchubertCounting/Paper/CountingCyclicKernel.lean](../SchubertCounting/Paper/CountingCyclicKernel.lean))
- `Counting.cycNullity_dvd` ([SchubertCounting/Paper/CountingCyclicKernel.lean](../SchubertCounting/Paper/CountingCyclicKernel.lean))

### Lemma 7.35 (`lem:restriction-scalars`)

Status: **formalized**

- `Counting.restriction_scalars` ([SchubertCounting/Paper/CountingSquareTestRestrict.lean](../SchubertCounting/Paper/CountingSquareTestRestrict.lean))

### Construction 7.36 (`con:universal-square`)

Status: **formalized**

- `Counting.UniSquareData` ([SchubertCounting/Paper/CountingUniSquareData.lean](../SchubertCounting/Paper/CountingUniSquareData.lean))
- `Counting.UniSquareData.tuple` ([SchubertCounting/Paper/CountingUniSquareData.lean](../SchubertCounting/Paper/CountingUniSquareData.lean))
- `Counting.UniSquareData.affine` ([SchubertCounting/Paper/CountingUniSquareData.lean](../SchubertCounting/Paper/CountingUniSquareData.lean))
- `Counting.UniSquareData.homog` ([SchubertCounting/Paper/CountingUniSquareData.lean](../SchubertCounting/Paper/CountingUniSquareData.lean))
- `Counting.UniSquareData.rect` ([SchubertCounting/Paper/CountingUniSquareData.lean](../SchubertCounting/Paper/CountingUniSquareData.lean))
- `Counting.UniSquareData.size_eq` ([SchubertCounting/Paper/CountingUniSquareData.lean](../SchubertCounting/Paper/CountingUniSquareData.lean))
- `Counting.uniParams_spec` ([SchubertCounting/Paper/CountingUniSquare2Params.lean](../SchubertCounting/Paper/CountingUniSquare2Params.lean))

### Lemma 7.37 (`lem:universal-square-complexity`)

Status: **formalized**

- `Counting.FoldedTupleShape.universal_square_complexity` ([SchubertCounting/Paper/CountingUniSquare2Code.lean](../SchubertCounting/Paper/CountingUniSquare2Code.lean))
- `Counting.exists_uniSquareData` ([SchubertCounting/Paper/CountingUniSquareData.lean](../SchubertCounting/Paper/CountingUniSquareData.lean))
- `Counting.UniSquareData.size_le_log` ([SchubertCounting/Paper/CountingUniSquare2Size.lean](../SchubertCounting/Paper/CountingUniSquare2Size.lean))
- `Counting.uniSize_log_bound` ([SchubertCounting/Paper/CountingUniSquare2Size.lean](../SchubertCounting/Paper/CountingUniSquare2Size.lean))
- `Counting.UniSquareData.homog_zero_isUnit` ([SchubertCounting/Paper/CountingUniSquareFull.lean](../SchubertCounting/Paper/CountingUniSquareFull.lean))
- `Counting.FoldedTupleShape.tupleCode_uniSquare` ([SchubertCounting/Paper/CountingUniSquareCode.lean](../SchubertCounting/Paper/CountingUniSquareCode.lean))
- `Counting.FoldedTupleShape.tupleCode_FP` ([SchubertCounting/Paper/CountingFoldedTupleProgram.lean](../SchubertCounting/Paper/CountingFoldedTupleProgram.lean))

### Lemma 7.38 (`lem:dimension-loss-rank`)

Status: **formalized**

Stated for every division ring containing $\mathfrak B$ in place of $\mathfrak B\_{K\_1}$.

- `Counting.dimension_loss_rank_at` ([SchubertCounting/Paper/CountingUniSquare2Generic.lean](../SchubertCounting/Paper/CountingUniSquare2Generic.lean))
- `Counting.not_isUnit_generic_of_loss` ([SchubertCounting/Paper/CountingUniSquare2Generic.lean](../SchubertCounting/Paper/CountingUniSquare2Generic.lean))
- `Counting.uniGeneric` ([SchubertCounting/Paper/CountingUniSquare2Generic.lean](../SchubertCounting/Paper/CountingUniSquare2Generic.lean))
- `Counting.uniEval` ([SchubertCounting/Paper/CountingUniSquare2Generic.lean](../SchubertCounting/Paper/CountingUniSquare2Generic.lean))

### Equation (7.39) (`eq:square-rank-loss`)

Status: **formalized**

- `Counting.dimension_loss_rank_at` ([SchubertCounting/Paper/CountingUniSquare2Generic.lean](../SchubertCounting/Paper/CountingUniSquare2Generic.lean))

### Proposition 7.40 (`prop:full`)

Status: **formalized**

- `Counting.UniSquareData.full_test_generic` ([SchubertCounting/Paper/CountingUniSquare2Test.lean](../SchubertCounting/Paper/CountingUniSquare2Test.lean))
- `Counting.UniSquareData.tuple_iff_generic` ([SchubertCounting/Paper/CountingUniSquare2Test.lean](../SchubertCounting/Paper/CountingUniSquare2Test.lean))
- `Counting.UniSquareData.full_test_generic_pi` ([SchubertCounting/Paper/CountingUniSquare2Test.lean](../SchubertCounting/Paper/CountingUniSquare2Test.lean))
- `Counting.UniSquareData.tuple_iff_generic_pi` ([SchubertCounting/Paper/CountingUniSquare2Test.lean](../SchubertCounting/Paper/CountingUniSquare2Test.lean))
- `Counting.UniSquareData.tuple_of_noLoss` ([SchubertCounting/Paper/CountingUniSquareTest.lean](../SchubertCounting/Paper/CountingUniSquareTest.lean))
- `Counting.generic_of_tuple` ([SchubertCounting/Paper/CountingUniSquareGeneric.lean](../SchubertCounting/Paper/CountingUniSquareGeneric.lean))

### Equation (7.41) (`eq:normalized-square-evaluation`)

Status: **formalized**

- `Counting.UniSquareData.normalized_square_eval` ([SchubertCounting/Paper/CountingUniSquare2Test.lean](../SchubertCounting/Paper/CountingUniSquare2Test.lean))

### Equation (7.42) (`eq:restricted-square-evaluation`)

Status: **formalized**

- `Counting.UniSquareData.restricted_square_eval` ([SchubertCounting/Paper/CountingUniSquare2Test.lean](../SchubertCounting/Paper/CountingUniSquare2Test.lean))

### Lemma 7.43 (`lem:descent-shrunk`)

Status: **formalized**

Stated for every division ring containing $\mathfrak B$ that is free over $\mathfrak B$ on a basis commuting with $\mathfrak B$.

- `Counting.Preserve.descent_shrunk_restrict` ([SchubertCounting/Paper/CountingPreserve2Descent.lean](../SchubertCounting/Paper/CountingPreserve2Descent.lean))
- `Counting.Preserve.HasCentralBasis` ([SchubertCounting/Paper/CountingPreserve2Restrict.lean](../SchubertCounting/Paper/CountingPreserve2Restrict.lean))
- `Counting.Preserve.restrictSub` ([SchubertCounting/Paper/CountingPreserve2Restrict.lean](../SchubertCounting/Paper/CountingPreserve2Restrict.lean))
- `Counting.Preserve.finrank_restrictSub` ([SchubertCounting/Paper/CountingPreserve2Restrict.lean](../SchubertCounting/Paper/CountingPreserve2Restrict.lean))
- `Counting.Preserve.finrank_eq_sum_slice` ([SchubertCounting/Paper/CountingPreserve2Descent.lean](../SchubertCounting/Paper/CountingPreserve2Descent.lean))

### Equation (7.44) (`eq:shrunk-restriction-dimensions`)

Status: **formalized**

- `Counting.Preserve.shrunk_restriction_dims` ([SchubertCounting/Paper/CountingPreserve2Restrict.lean](../SchubertCounting/Paper/CountingPreserve2Restrict.lean))

### Lemma 7.45 (`lem:integral-normalization`)

Status: **formalized**

Stated for every tuple $T$ with the property of Proposition 7.40, over the Laurent series division ring $\mathfrak B((\pi))$ in place of $\mathfrak B(\pi)$.

- `Counting.Preserve.integral_normalization_at` ([SchubertCounting/Paper/CountingPreserve2Normalize.lean](../SchubertCounting/Paper/CountingPreserve2Normalize.lean))
- `Counting.Preserve.TupleTest.exists_shrunk` ([SchubertCounting/Paper/CountingPreserve2Normalize.lean](../SchubertCounting/Paper/CountingPreserve2Normalize.lean))
- `Counting.Preserve.normalize_of_loss` ([SchubertCounting/Paper/CountingPreserve2Normalize.lean](../SchubertCounting/Paper/CountingPreserve2Normalize.lean))
- `Counting.Preserve.generic_normalization` ([SchubertCounting/Paper/CountingPreserve2Normalize.lean](../SchubertCounting/Paper/CountingPreserve2Normalize.lean))
- `Counting.exists_enlarge` ([SchubertCounting/Paper/CountingRankOptEnlarge.lean](../SchubertCounting/Paper/CountingRankOptEnlarge.lean))

### Equation (7.46) (`eq:integral-block-scaling`)

Status: **formalized**

- `Counting.Preserve.integral_block_scaling` ([SchubertCounting/Paper/CountingPreserveNormalize.lean](../SchubertCounting/Paper/CountingPreserveNormalize.lean))
- `Counting.exists_enlarge` ([SchubertCounting/Paper/CountingRankOptEnlarge.lean](../SchubertCounting/Paper/CountingRankOptEnlarge.lean))
- `Counting.Preserve.enlarge_of_adapted` ([SchubertCounting/Paper/CountingPreserve2Blocks.lean](../SchubertCounting/Paper/CountingPreserve2Blocks.lean))

### Equation (7.47) (`eq:normalization-decrease`)

Status: **formalized**

- `Counting.Preserve.normalization_decrease_at` ([SchubertCounting/Paper/CountingPreserve2Normalize.lean](../SchubertCounting/Paper/CountingPreserve2Normalize.lean))
- `Counting.Preserve.tensMat_change_order` ([SchubertCounting/Paper/CountingPreserve2Normalize.lean](../SchubertCounting/Paper/CountingPreserve2Normalize.lean))

### Proposition 7.48 (`prop:preservation-output-orders`)

Status: **formalized**

Stated for every tuple $T$ with the property of Proposition 7.40, over the Laurent series division ring $\mathfrak B((\pi))$ in place of $\mathfrak B(\pi)$.

- `Counting.Preserve.preservation_outOrders_at` ([SchubertCounting/Paper/CountingPreserve2OutOrders.lean](../SchubertCounting/Paper/CountingPreserve2OutOrders.lean))
- `Counting.Preserve.outBasis_succ` ([SchubertCounting/Paper/CountingPreserve2Step.lean](../SchubertCounting/Paper/CountingPreserve2Step.lean))
- `Counting.Preserve.corner_eval` ([SchubertCounting/Paper/CountingPreserve2Corner.lean](../SchubertCounting/Paper/CountingPreserve2Corner.lean))
- `Counting.Preserve.cornerBlock_isUnit` ([SchubertCounting/Paper/CountingPreserve2Pivot.lean](../SchubertCounting/Paper/CountingPreserve2Pivot.lean))
- `Counting.Preserve.not_shrunk_of_isUnit` ([SchubertCounting/Paper/CountingPreserve2Blocks.lean](../SchubertCounting/Paper/CountingPreserve2Blocks.lean))
- `Counting.Preserve.preservation_outOrders_uni_at` ([SchubertCounting/Paper/CountingPreserve2Uni.lean](../SchubertCounting/Paper/CountingPreserve2Uni.lean))

### Equation (7.50) (`eq:output-inverse-corner`)

Status: **formalized**

- `Counting.Preserve.output_inverse_corner` ([SchubertCounting/Paper/CountingPreserve2Pivot.lean](../SchubertCounting/Paper/CountingPreserve2Pivot.lean))
- `Counting.Preserve.cornerBlock` ([SchubertCounting/Paper/CountingPreserve2Pivot.lean](../SchubertCounting/Paper/CountingPreserve2Pivot.lean))

### Equation (7.51) (`eq:output-equal-dimensions`)

Status: **formalized**

- `Counting.Preserve.output_equal_dimensions` ([SchubertCounting/Paper/CountingPreserve2Shrink.lean](../SchubertCounting/Paper/CountingPreserve2Shrink.lean))

### Lemma 8.3 (`lem:bit-bound`)

Status: **formalized**

Stated over the Laurent series division ring $\mathfrak B((\pi))$ in place of $\mathfrak B(\pi)$.

- `Counting.BitStep.bit_bound_uni_at` ([SchubertCounting/Paper/CountingBitStep3BoundUni.lean](../SchubertCounting/Paper/CountingBitStep3BoundUni.lean))
- `Counting.BitStep.bitBound_uni_at` ([SchubertCounting/Paper/CountingBitStep3BoundUni.lean](../SchubertCounting/Paper/CountingBitStep3BoundUni.lean))
- `Counting.BitStep.bit_bound_at` ([SchubertCounting/Paper/CountingBitStep3BoundLemma.lean](../SchubertCounting/Paper/CountingBitStep3BoundLemma.lean))
- `Counting.BitStep.bitBound_at` ([SchubertCounting/Paper/CountingBitStep3BoundLemma.lean](../SchubertCounting/Paper/CountingBitStep3BoundLemma.lean))
- `Counting.BitStep.bit_subst` ([SchubertCounting/Paper/CountingBitStep3BoundSubst.lean](../SchubertCounting/Paper/CountingBitStep3BoundSubst.lean))
- `Counting.BitStep.fracEval_bit` ([SchubertCounting/Paper/CountingBitStep3BoundSubst.lean](../SchubertCounting/Paper/CountingBitStep3BoundSubst.lean))
- `Counting.BitStep.fracOut_bit_mul` ([SchubertCounting/Paper/CountingBitStep3BoundSubst.lean](../SchubertCounting/Paper/CountingBitStep3BoundSubst.lean))
- `Counting.BitStep.fracScale` ([SchubertCounting/Paper/CountingBitStep3BoundScale.lean](../SchubertCounting/Paper/CountingBitStep3BoundScale.lean))
- `Counting.BitStep.fracScale_neg_comp` ([SchubertCounting/Paper/CountingBitStep3BoundScale.lean](../SchubertCounting/Paper/CountingBitStep3BoundScale.lean))
- `Counting.BitStep.fracScale_const` ([SchubertCounting/Paper/CountingBitStep3BoundScale.lean](../SchubertCounting/Paper/CountingBitStep3BoundScale.lean))
- `Counting.BitStep.fracScale_var` ([SchubertCounting/Paper/CountingBitStep3BoundScale.lean](../SchubertCounting/Paper/CountingBitStep3BoundScale.lean))
- `Counting.BitStep.fracEmbed` ([SchubertCounting/Paper/CountingBitStep3BoundScale.lean](../SchubertCounting/Paper/CountingBitStep3BoundScale.lean))
- `Counting.BitStep.map_fracEval` ([SchubertCounting/Paper/CountingBitStep3BoundSubst.lean](../SchubertCounting/Paper/CountingBitStep3BoundSubst.lean))
- `Counting.BitStep.map_fracOut` ([SchubertCounting/Paper/CountingBitStep3BoundSubst.lean](../SchubertCounting/Paper/CountingBitStep3BoundSubst.lean))
- `Counting.BitStep.exists_row_last` ([SchubertCounting/Paper/CountingBitStep3BoundLemma.lean](../SchubertCounting/Paper/CountingBitStep3BoundLemma.lean))
- `Counting.BitStep.exists_col_last` ([SchubertCounting/Paper/CountingBitStep3BoundLemma.lean](../SchubertCounting/Paper/CountingBitStep3BoundLemma.lean))
- `Counting.BitStep.tupOut_eq_lastBlock` ([SchubertCounting/Paper/CountingBitStep3BoundLemma.lean](../SchubertCounting/Paper/CountingBitStep3BoundLemma.lean))
- `Counting.BitStep.isOrdDet_of_init` ([SchubertCounting/Paper/CountingBitStep3BoundSchur.lean](../SchubertCounting/Paper/CountingBitStep3BoundSchur.lean))
- `Counting.BitStep.BitBound` ([SchubertCounting/Paper/CountingBitStepSetup.lean](../SchubertCounting/Paper/CountingBitStepSetup.lean))

### Equation (8.5) (`eq:bit-determinants`)

Status: **formalized**

- `Counting.BitStep.bit_determinants` ([SchubertCounting/Paper/CountingBitStep3BoundDet.lean](../SchubertCounting/Paper/CountingBitStep3BoundDet.lean))
- `Counting.BitStep.bit_det_le_at` ([SchubertCounting/Paper/CountingBitStep3BoundDet.lean](../SchubertCounting/Paper/CountingBitStep3BoundDet.lean))
- `Counting.BitStep.bitPencil_change` ([SchubertCounting/Paper/CountingBitStep3BoundDet.lean](../SchubertCounting/Paper/CountingBitStep3BoundDet.lean))

### Equation (8.6) (`eq:bit-determinants-upper`)

Status: **formalized**

- `Counting.BitStep.bit_determinants_upper` ([SchubertCounting/Paper/CountingBitStep3BoundDet.lean](../SchubertCounting/Paper/CountingBitStep3BoundDet.lean))
- `Counting.BitStep.bit_det_upper_at` ([SchubertCounting/Paper/CountingBitStep3BoundDet.lean](../SchubertCounting/Paper/CountingBitStep3BoundDet.lean))
- `Counting.BitStep.bitPencil_compl` ([SchubertCounting/Paper/CountingBitStep3BoundDet.lean](../SchubertCounting/Paper/CountingBitStep3BoundDet.lean))
- `Counting.BitStep.tensMat_piScale` ([SchubertCounting/Paper/CountingBitStep3BoundDet.lean](../SchubertCounting/Paper/CountingBitStep3BoundDet.lean))

### Equation (8.7) (`eq:bit-complement`)

Status: **formalized**

- `Counting.BitStep.bit_complement_at` ([SchubertCounting/Paper/CountingBitStep3BoundSchur.lean](../SchubertCounting/Paper/CountingBitStep3BoundSchur.lean))
- `Counting.BitStep.bit_complement` ([SchubertCounting/Paper/CountingBitStep3BoundSchur.lean](../SchubertCounting/Paper/CountingBitStep3BoundSchur.lean))
- `Counting.BitStep.isOrdDet_complement` ([SchubertCounting/Paper/CountingBitStep3BoundSchur.lean](../SchubertCounting/Paper/CountingBitStep3BoundSchur.lean))
- `Counting.BitStep.complement_order` ([SchubertCounting/Paper/CountingBitStep3BoundSchur.lean](../SchubertCounting/Paper/CountingBitStep3BoundSchur.lean))
- `Counting.BitStep.delLast` ([SchubertCounting/Paper/CountingBitStep3BoundSchur.lean](../SchubertCounting/Paper/CountingBitStep3BoundSchur.lean))
- `Counting.BitStep.lastBlock` ([SchubertCounting/Paper/CountingBitStep3BoundSchur.lean](../SchubertCounting/Paper/CountingBitStep3BoundSchur.lean))

### Construction 8.12 (`con:probe`)

Status: **formalized**

The matrix unit $E\_{11}$ is replaced by $E\_{ee}$ for an arbitrary basis index $e$; the construction in the paper is the case of the first index.

- `Counting.BitStep.probeTuple` ([SchubertCounting/Paper/CountingBitStep3Probe.lean](../SchubertCounting/Paper/CountingBitStep3Probe.lean))
- `Counting.BitStep.probeBlock` ([SchubertCounting/Paper/CountingBitStep3Probe.lean](../SchubertCounting/Paper/CountingBitStep3Probe.lean))
- `Counting.BitStep.probeBlk_probeTuple` ([SchubertCounting/Paper/CountingBitStep3Probe.lean](../SchubertCounting/Paper/CountingBitStep3Probe.lean))
- `Counting.BitStep.probeCol` ([SchubertCounting/Paper/CountingBitStep3Probe.lean](../SchubertCounting/Paper/CountingBitStep3Probe.lean))

### Example 8.14 (`ex:probe-products`)

Status: **formalized**

- `Counting.BitStep.probeEx_recovery` ([SchubertCounting/Paper/CountingBitStep3ExampleRead.lean](../SchubertCounting/Paper/CountingBitStep3ExampleRead.lean))
- `Counting.BitStep.probeExPencil` ([SchubertCounting/Paper/CountingBitStep3Example.lean](../SchubertCounting/Paper/CountingBitStep3Example.lean))
- `Counting.BitStep.probeEx_isUnit_iff` ([SchubertCounting/Paper/CountingBitStep3Example.lean](../SchubertCounting/Paper/CountingBitStep3Example.lean))
- `Counting.BitStep.probeEx_inverse` ([SchubertCounting/Paper/CountingBitStep3Example.lean](../SchubertCounting/Paper/CountingBitStep3Example.lean))
- `Counting.BitStep.probeEx_blocks` ([SchubertCounting/Paper/CountingBitStep3Example.lean](../SchubertCounting/Paper/CountingBitStep3Example.lean))
- `Counting.BitStep.probeEx_probe_isUnit` ([SchubertCounting/Paper/CountingBitStep3Example.lean](../SchubertCounting/Paper/CountingBitStep3Example.lean))
- `Counting.BitStep.probeEx_out_blocks` ([SchubertCounting/Paper/CountingBitStep3ExampleRead.lean](../SchubertCounting/Paper/CountingBitStep3ExampleRead.lean))
- `Counting.BitStep.probeEx_minOrd` ([SchubertCounting/Paper/CountingBitStep3ExampleRead.lean](../SchubertCounting/Paper/CountingBitStep3ExampleRead.lean))
- `Counting.BitStep.probeEx_rowColumn` ([SchubertCounting/Paper/CountingBitStep3ExampleRead.lean](../SchubertCounting/Paper/CountingBitStep3ExampleRead.lean))
- `Counting.BitStep.probeEx_products` ([SchubertCounting/Paper/CountingBitStep3ExampleRead.lean](../SchubertCounting/Paper/CountingBitStep3ExampleRead.lean))

### Lemma 8.16 (`lem:probe-recovery`)

Status: **formalized**

Stated for every tuple $T$, over the Laurent series division ring $\mathfrak B((\pi))$ in place of $\mathfrak B(\pi)$.

- `Counting.BitStep.probe_recovery` ([SchubertCounting/Paper/CountingBitStep3Recover.lean](../SchubertCounting/Paper/CountingBitStep3Recover.lean))
- `Counting.BitStep.probe_isUnit_iff` ([SchubertCounting/Paper/CountingBitStep3Probe.lean](../SchubertCounting/Paper/CountingBitStep3Probe.lean))
- `Counting.BitStep.probe_products_int` ([SchubertCounting/Paper/CountingBitStep3Recover.lean](../SchubertCounting/Paper/CountingBitStep3Recover.lean))
- `Counting.BitStep.probe_orders` ([SchubertCounting/Paper/CountingBitStep3Recover.lean](../SchubertCounting/Paper/CountingBitStep3Recover.lean))
- `Counting.BitStep.probe_products_uni` ([SchubertCounting/Paper/CountingBitStep3Uni.lean](../SchubertCounting/Paper/CountingBitStep3Uni.lean))

### Equation (8.17) (`eq:probe-output`)

Status: **formalized**

- `Counting.BitStep.probe_output_diag` ([SchubertCounting/Paper/CountingBitStep3Recover.lean](../SchubertCounting/Paper/CountingBitStep3Recover.lean))
- `Counting.BitStep.probe_output_letter` ([SchubertCounting/Paper/CountingBitStep3Recover.lean](../SchubertCounting/Paper/CountingBitStep3Recover.lean))
- `Counting.BitStep.probe_output_last` ([SchubertCounting/Paper/CountingBitStep3Recover.lean](../SchubertCounting/Paper/CountingBitStep3Recover.lean))
- `Counting.BitStep.probeRead_eq` ([SchubertCounting/Paper/CountingBitStep3Recover.lean](../SchubertCounting/Paper/CountingBitStep3Recover.lean))

### Equation (8.18) (`eq:probe-slices`)

Status: **formalized**

- `Counting.BitStep.probe_slices` ([SchubertCounting/Paper/CountingBitStep3Probe.lean](../SchubertCounting/Paper/CountingBitStep3Probe.lean))
- `Counting.BitStep.probe_pairBlock` ([SchubertCounting/Paper/CountingBitStep3Probe.lean](../SchubertCounting/Paper/CountingBitStep3Probe.lean))

### Lemma 8.19 (`lem:integral-columns`)

Status: **formalized**

Stated over the Laurent series division ring $\mathfrak B((\pi))$ in place of $\mathfrak B(\pi)$.

- `Counting.BitStep.integral_columns` ([SchubertCounting/Paper/CountingBitStep3Columns.lean](../SchubertCounting/Paper/CountingBitStep3Columns.lean))
- `Counting.BitStep.integral_columns_basis` ([SchubertCounting/Paper/CountingBitStep3Columns.lean](../SchubertCounting/Paper/CountingBitStep3Columns.lean))
- `Counting.BitStep.integral_rows` ([SchubertCounting/Paper/CountingBitStep3Columns.lean](../SchubertCounting/Paper/CountingBitStep3Columns.lean))

### Lemma 8.21 (`lem:bit-factors`)

Status: **formalized**

Stated for every tuple $T$ with the properties of Proposition 7.48 and Lemma 8.3, over $\mathfrak B((\pi))$ in place of $\mathfrak B(\pi)$.

- `Counting.BitStep.probe_factors` ([SchubertCounting/Paper/CountingBitStep3Factors.lean](../SchubertCounting/Paper/CountingBitStep3Factors.lean))
- `Counting.BitStep.probe_factors_uni` ([SchubertCounting/Paper/CountingBitStep3Uni.lean](../SchubertCounting/Paper/CountingBitStep3Uni.lean))

### Equation (8.22) (`eq:integral-witnesses`)

Status: **formalized**

- `Counting.BitStep.probe_factors` ([SchubertCounting/Paper/CountingBitStep3Factors.lean](../SchubertCounting/Paper/CountingBitStep3Factors.lean))

### Proposition 8.23 (`prop:bit-update`)

Status: **formalized**

Stated for every tuple $T$ with the properties of Proposition 7.48 and Lemma 8.3, over $\mathfrak B((\pi))$ in place of $\mathfrak B(\pi)$.

- `Counting.BitStep.probe_update` ([SchubertCounting/Paper/CountingBitStep3Update.lean](../SchubertCounting/Paper/CountingBitStep3Update.lean))
- `Counting.BitStep.probe_system_spec` ([SchubertCounting/Paper/CountingBitStep3Update.lean](../SchubertCounting/Paper/CountingBitStep3Update.lean))
- `Counting.BitStep.probe_update_uni` ([SchubertCounting/Paper/CountingBitStep3Uni.lean](../SchubertCounting/Paper/CountingBitStep3Uni.lean))

### Equation (8.24) (`eq:bit-congruence`)

Status: **formalized**

- `Counting.BitStep.probe_congruence` ([SchubertCounting/Paper/CountingBitStep3Update.lean](../SchubertCounting/Paper/CountingBitStep3Update.lean))
- `Counting.BitStep.bitSystem` ([SchubertCounting/Paper/CountingBitStepUpdate.lean](../SchubertCounting/Paper/CountingBitStepUpdate.lean))
- `Counting.BitStep.bitRhs` ([SchubertCounting/Paper/CountingBitStepUpdate.lean](../SchubertCounting/Paper/CountingBitStepUpdate.lean))

### Equation (8.25) (`eq:bit-answer`)

Status: **formalized**

- `Counting.BitStep.probe_answer` ([SchubertCounting/Paper/CountingBitStep3Update.lean](../SchubertCounting/Paper/CountingBitStep3Update.lean))
- `Counting.BitStep.bitReadout` ([SchubertCounting/Paper/CountingBitStepUpdate.lean](../SchubertCounting/Paper/CountingBitStepUpdate.lean))

### Example 8.26 (`ex:bit-singular`)

Status: **formalized**

- `Counting.BitStep.probeExS_every` ([SchubertCounting/Paper/CountingBitStep3Singular.lean](../SchubertCounting/Paper/CountingBitStep3Singular.lean))
- `Counting.BitStep.probeExS_vanish` ([SchubertCounting/Paper/CountingBitStep3Singular.lean](../SchubertCounting/Paper/CountingBitStep3Singular.lean))
- `Counting.BitStep.probeExS_output` ([SchubertCounting/Paper/CountingBitStep3Singular.lean](../SchubertCounting/Paper/CountingBitStep3Singular.lean))
- `Counting.BitStep.probeExS_minOrd` ([SchubertCounting/Paper/CountingBitStep3Singular.lean](../SchubertCounting/Paper/CountingBitStep3Singular.lean))
- `Counting.BitStep.probeExS_system` ([SchubertCounting/Paper/CountingBitStep3Singular.lean](../SchubertCounting/Paper/CountingBitStep3Singular.lean))
- `Counting.BitStep.probeExS_singular` ([SchubertCounting/Paper/CountingBitStep3Singular.lean](../SchubertCounting/Paper/CountingBitStep3Singular.lean))
- `Counting.BitStep.probeExS_solution` ([SchubertCounting/Paper/CountingBitStep3Singular.lean](../SchubertCounting/Paper/CountingBitStep3Singular.lean))

### Lemma 8.29 (`lem:scalar-blocks`)

Status: **formalized**

- `Counting.ProbePair.scalar_blocks_uni'` ([SchubertCounting/Paper/CountingProbePairBlocksClosed.lean](../SchubertCounting/Paper/CountingProbePairBlocksClosed.lean))
- `Counting.ProbePair.scalar_blocks_pair_uni` ([SchubertCounting/Paper/CountingProbePairBlocksClosed.lean](../SchubertCounting/Paper/CountingProbePairBlocksClosed.lean))
- `Counting.ProbePair.scalar_blocks` ([SchubertCounting/Paper/CountingProbePairBlocksLemma.lean](../SchubertCounting/Paper/CountingProbePairBlocksLemma.lean))
- `Counting.ProbePair.scalar_blocks_pair` ([SchubertCounting/Paper/CountingProbePairBlocksLemma.lean](../SchubertCounting/Paper/CountingProbePairBlocksLemma.lean))
- `Counting.ProbePair.scalar_blocks_uni` ([SchubertCounting/Paper/CountingProbePairBlocksLemma.lean](../SchubertCounting/Paper/CountingProbePairBlocksLemma.lean))
- `Counting.ProbePair.first_blocks` ([SchubertCounting/Paper/CountingProbePairBlocksFirst.lean](../SchubertCounting/Paper/CountingProbePairBlocksFirst.lean))
- `Counting.ProbePair.second_blocks` ([SchubertCounting/Paper/CountingProbePairBlocksSecond.lean](../SchubertCounting/Paper/CountingProbePairBlocksSecond.lean))
- `Counting.ProbePair.realYAlgebra` ([SchubertCounting/Paper/CountingProbePairBlocksRealGen.lean](../SchubertCounting/Paper/CountingProbePairBlocksRealGen.lean))
- `Counting.ProbePair.squareFit_realY` ([SchubertCounting/Paper/CountingProbePairBlocksFit.lean](../SchubertCounting/Paper/CountingProbePairBlocksFit.lean))

### Lemma 8.31 (`lem:two-solves`)

Status: **formalized**

Stated for every tuple with the property of Proposition 7.48 in place of $T\_Y$, over Laurent series in $\pi$ in place of rational functions in $\pi$.

- `Counting.ProbePair.two_solves_column_at` ([SchubertCounting/Paper/CountingProbePairSolves.lean](../SchubertCounting/Paper/CountingProbePairSolves.lean))
- `Counting.ProbePair.two_solves_row_at` ([SchubertCounting/Paper/CountingProbePairSolves.lean](../SchubertCounting/Paper/CountingProbePairSolves.lean))
- `Counting.ProbePair.two_solves_column` ([SchubertCounting/Paper/CountingProbePairSolves.lean](../SchubertCounting/Paper/CountingProbePairSolves.lean))
- `Counting.ProbePair.two_solves_row` ([SchubertCounting/Paper/CountingProbePairSolves.lean](../SchubertCounting/Paper/CountingProbePairSolves.lean))
- `Counting.ProbePair.two_solves_column_uni` ([SchubertCounting/Paper/CountingProbePairSolvesUni.lean](../SchubertCounting/Paper/CountingProbePairSolvesUni.lean))
- `Counting.ProbePair.two_solves_row_uni` ([SchubertCounting/Paper/CountingProbePairSolvesUni.lean](../SchubertCounting/Paper/CountingProbePairSolvesUni.lean))
- `Counting.ProbePair.two_solves_column_alg` ([SchubertCounting/Paper/CountingProbePairSolvesAlg.lean](../SchubertCounting/Paper/CountingProbePairSolvesAlg.lean))
- `Counting.ProbePair.two_solves_row_alg` ([SchubertCounting/Paper/CountingProbePairSolvesAlg.lean](../SchubertCounting/Paper/CountingProbePairSolvesAlg.lean))
- `Counting.ProbePair.LetterSplit` ([SchubertCounting/Paper/CountingProbePairSolvesSplit.lean](../SchubertCounting/Paper/CountingProbePairSolvesSplit.lean))
- `Counting.ProbePair.evalLetters` ([SchubertCounting/Paper/CountingProbePairSolvesSplit.lean](../SchubertCounting/Paper/CountingProbePairSolvesSplit.lean))
- `Counting.ProbePair.isUnit_genEval_of_letters` ([SchubertCounting/Paper/CountingProbePairSolvesSplit.lean](../SchubertCounting/Paper/CountingProbePairSolvesSplit.lean))
- `Counting.ProbePair.isIntMat_genOut_of_letters` ([SchubertCounting/Paper/CountingProbePairSolvesSplit.lean](../SchubertCounting/Paper/CountingProbePairSolvesSplit.lean))
- `Counting.ProbePair.genOut_eq_zero_of_letters` ([SchubertCounting/Paper/CountingProbePairSolvesSplit.lean](../SchubertCounting/Paper/CountingProbePairSolvesSplit.lean))
- `Counting.ProbePair.YAlgebra.letterSplit` ([SchubertCounting/Paper/CountingProbePairSolvesAlg.lean](../SchubertCounting/Paper/CountingProbePairSolvesAlg.lean))

### Equation (8.33) (`eq:residual`)

Status: **formalized**

- `Counting.ProbePair.border_column_residual` ([SchubertCounting/Paper/CountingProbePairSolvesBorder.lean](../SchubertCounting/Paper/CountingProbePairSolvesBorder.lean))
- `Counting.ProbePair.border_row_residual` ([SchubertCounting/Paper/CountingProbePairSolvesBorder.lean](../SchubertCounting/Paper/CountingProbePairSolvesBorder.lean))

### Proposition 8.35 (`prop:two-list-update`)

Status: **formalized**

- `Counting.ProbePair.two_list_update_uni` ([SchubertCounting/Paper/CountingProbePairUpdateUni.lean](../SchubertCounting/Paper/CountingProbePairUpdateUni.lean))
- `Counting.ProbePair.two_list_update` ([SchubertCounting/Paper/CountingProbePairUpdateXPair.lean](../SchubertCounting/Paper/CountingProbePairUpdateXPair.lean))
- `Counting.ProbePair.two_list_update_y` ([SchubertCounting/Paper/CountingProbePairUpdateYPair.lean](../SchubertCounting/Paper/CountingProbePairUpdateYPair.lean))
- `Counting.ProbePair.two_list_update_x` ([SchubertCounting/Paper/CountingProbePairUpdateXPair.lean](../SchubertCounting/Paper/CountingProbePairUpdateXPair.lean))
- `Counting.ProbePair.yUpdates_of` ([SchubertCounting/Paper/CountingProbePairUpdateYPair.lean](../SchubertCounting/Paper/CountingProbePairUpdateYPair.lean))
- `Counting.ProbePair.xUpdates_of` ([SchubertCounting/Paper/CountingProbePairUpdateXPair.lean](../SchubertCounting/Paper/CountingProbePairUpdateXPair.lean))
- `Counting.ProbePair.yStepWith` ([SchubertCounting/Paper/CountingProbePairUpdateStep.lean](../SchubertCounting/Paper/CountingProbePairUpdateStep.lean))
- `Counting.ProbePair.xStepWith` ([SchubertCounting/Paper/CountingProbePairUpdateStep.lean](../SchubertCounting/Paper/CountingProbePairUpdateStep.lean))

### Equation (8.39) (`eq:two-list-row-equation`)

Status: **formalized**

- `Counting.ProbePair.x_witness_row` ([SchubertCounting/Paper/CountingProbePairUpdateXWitRow.lean](../SchubertCounting/Paper/CountingProbePairUpdateXWitRow.lean))
- `Counting.ProbePair.two_solves_dsum_row` ([SchubertCounting/Paper/CountingProbePairUpdateSplit.lean](../SchubertCounting/Paper/CountingProbePairUpdateSplit.lean))

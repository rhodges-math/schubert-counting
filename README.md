# Lean verification of *The Weight of Three Flags*

This repository, `rhodges-math/schubert-counting` (release 1.2.0), contains a
Lean 4 formalization of *The Weight of Three Flags* (Reuven Hodges and Hanzhang
Yin, 2026), [arXiv:2612.45309](https://arxiv.org/abs/2612.45309).

All results of the paper are formalized. Let
$\mathrm{Schubert}(u,v;w)=c^w\_{u,v}$ be the type $A$ Schubert structure
constant of three permutations given in one-line notation. There is a
deterministic polynomial-time verifier whose accepting witnesses on a balanced
triple with $u\le w$ and $v\le w$ are the encodings of the pairs $(L,j)$, where
$L=(\mathcal P,\mathcal E)$ is a consistent label and
$1\le j\le\lvert\det\mathcal E\rvert$, so that $\mathrm{Schubert}$ is in
$\\#\mathrm{P}$ (Theorem 1.1); with the reduction from $\\#\mathrm{SAT}$ of
*A Schubert Sandwich: #P-Hardness and Conditional Completeness* (Reuven Hodges
and Hanzhang Yin, 2026),
[arXiv:2612.11453](https://arxiv.org/abs/2612.11453), it is
$\\#\mathrm{P}$-complete under polynomial-time Turing reductions
(Corollary 1.2), and in fact under polynomial-time metric reductions, the
stronger form stated after the corollary and formalized here. Over an algebraically closed
field of any characteristic, Schubert cells with respect to general complete
flags meet transversely at every point of their intersection, and when their
codimensions sum to $\dim\mathrm{Fl}(n)$ the intersection of the Schubert
varieties is finite, reduced and contained in the cells (Theorem 1.3); the same
holds on every partial flag variety (Corollary 1.4). For every basis $\omega$
satisfying the strict Monge inequalities, $c^w\_{u,v}$ is the sum of the weights
$\lvert\det\mathcal E\rvert$ of the labels consistent with respect to $\omega$,
and each weight is both the number of solutions of the generic Schubert problem
that carry the label and the ramification index of the extension they generate,
whose residue degree is one (Theorem 1.5).

The results that the paper cites are proved as well, among them the rank
criterion for the Bruhat order of permutations (Björner and Brenti), the
parametrization of Deodhar components of Marsh and Rietsch, the extension of
valuations to algebraic extensions, the length and reducedness of binomial
schemes (Eisenbud and Sturmfels), the local Bézout theorem for Henselian rings
of Alonso and Lombardi, the Bruhat normal form over division rings (Draxl) and
the properties of the valuation of the Dieudonné determinant that the paper
cites from Draxl and Oki, and the reduction from $\\#\mathrm{SAT}$ to
$\mathrm{Schubert}$ of *A Schubert Sandwich*, with the parsimonious Cook–Levin
theorem. Every other statement of the paper is formalized too: its
definitions, constructions, examples and remarks, its lemmas, propositions and
corollaries, and the 101 displayed equations that its proofs cite as results,
213 entries in all, listed in [docs/STATEMENTS.md](docs/STATEMENTS.md).

These results are proved with no hypotheses beyond Lean's standard axioms. The
development uses Lean **4.37.0**, a pinned version of **Mathlib**, and the
**Tau Ceti** library.

Its twenty-five general libraries are independent of the paper and may be of
use beyond it; see [Libraries](#libraries).

## AI assistance and verification

**I used GPT-6.2 Sol and Claude Opus 5.5 to help construct the Lean files.** I
reviewed all definitions, hypotheses, and theorem statements to check that they
faithfully express the intended mathematics, including the results of the paper
listed below.

The development was compiled with Lean, and the axiom dependencies of every
declaration were audited: they use only `propext`, `Classical.choice`, and
`Quot.sound`, with no `sorry`-based proofs or additional unproved axioms.
The mathematical review addresses the correspondence between the formal
statements and the paper, which Lean's proof checking alone does not establish.

## Main results

The entry point is
[SchubertCounting/Paper/Main.lean](SchubertCounting/Paper/Main.lean), which
imports every result of the paper; [docs/STATEMENTS.md](docs/STATEMENTS.md)
lists each statement of the paper with its Lean counterparts.

```lean
import SchubertCounting.Paper.Main

open Counting

#check Witness.exists_verifier
#check Witness.schubert_metricComplete
#check schubert_transversality_complete
#check schubert_transversality_partial
#check schubert_weight_formula_omega
#check monge_three_flag_span
#check ProbePair.probePairBlocksRawS_correct
#check VectorBlocks.vectorBlocksRaw_correct
#check AnchorPencil.consistencyBasisInP_anchorPencil
```

Names below are relative to the namespace `Counting` of the paper. Names in the
general libraries are written in full, with their namespaces, and so are the
classes `Complexity.FP` and `Complexity.P` of complexitylib.

### Notation

Permutations of $\[n\]$ are permutations of $\lbrace0,\ldots,n-1\rbrace$, the
value $i$ standing for $i+1$, and $w\_0$ is the reversal `Fin.revPerm`
(Mathlib). The length $\ell(w)$ and the Bruhat order are those of $S\_n$ as a
Coxeter group, and the rank criterion for the Bruhat order is proved
(`BruhatIntervals.TypeA.permutation_bruhat_iff_ranks`). The coefficient
$c^w\_{u,v}$ is $0$ when $\ell(w)\ne\ell(u)+\ell(v)$; otherwise it is the number
of points of a generic intersection of three translated Schubert varieties in
the complex flag variety. The paper defines $c^w\_{u,v}$ by the product of
Schubert classes in the cohomology of $\mathrm{Fl}(n)$, equivalently as the
coefficient of $\mathfrak S\_w$ in $\mathfrak S\_u\mathfrak S\_v$. The Lean
development proves that the generic count is this Schubert-polynomial structure
constant (`SchubertIntersections.schubertCoefficient_eq_structureConst`); the
cohomology ring itself is not formalized.

The lower triangular positions of an $n\times n$ matrix are `LowerPos n`. A
label $L=(\mathcal P,\mathcal E)$ records the partition $\mathcal P$ by the map
sending each position to the anchor of its block, and $\mathcal E$ by an integer
row for every position, zero at the anchors. A family $\omega$ of vectors of
$\mathbb Q^b$ indexed by the lower triangular positions is ordered
lexicographically; the paper's bases of $\mathbb Q^N$ are the case $b=N$. The
set $\mathrm{Lab}\_\omega(\mathbf w)$ of consistent labels is given by the
Cramer-ratio test of Lemma 2.42 over $\mathbb C$, and it is proved equal to the
set of Definition 2.38 over every algebraically closed field when $\omega$
satisfies the strict Monge inequalities (`valuationConsistentLabels_lex`,
`IsConsistentLabel`); the comparison of Definition 2.38 with the Cramer form of
Lemma 2.42 over one field is a separate step
(`consistentLabelsWrt_eq_valuation`). The chart permutations of the paper are
$w\_0u$, $w\_0v$ and $w\_0w$, which index the labels in Lean.

Inputs are bitstrings (`List Bool`). A triple is encoded as in Section 6.4: the
$3n$ entries of $u$, $v$ and $w$ in one-line notation, each a positive integer
with $b$ binary digits written as $1^b0$ followed by its digits. Running times
are those of complexitylib's deterministic multi-tape Turing machines on binary
inputs: a function is in `Complexity.FP` if such a machine computes it in
polynomial time, and a language is in `Complexity.P` if its indicator is in
`Complexity.FP`. A function in $\\#\mathrm{P}$ counts the witnesses of length
exactly $p(\lvert x\rvert)$, for a polynomial $p$, that a verifier in
`Complexity.P` accepts together with the input. A metric reduction of $f$ to
$g$ is a pair of functions in `Complexity.FP`, a query map $\varphi$ and a
finishing map $\psi$, with $f(x)=\psi(x,g(\varphi(x)))$, counts written in
binary.

| Paper | Lean |
| --- | --- |
| $u,v,w\in S\_n$ | `u v w : Equiv.Perm (Fin n)` |
| $\ell(w)$; $u\le w$; $w\_0$ | `(BruhatIntervals.TypeA.permutationCoxeterSystem n).length w`; `(BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE u w`; `Fin.revPerm` |
| A balanced triple with $u\le w$ and $v\le w$ | `Witness.Admissible u v w` |
| $c^w\_{u,v}$ | `SchubertIntersections.schubertCoefficient u v w` |
| $\mathfrak S\_w$; the coefficient of $\mathfrak S\_w$ in $\mathfrak S\_u\mathfrak S\_v$ | `SchubertPolynomial.schubert`; `SchubertPolynomial.structureConst` |
| $\mathrm{Schubert}$; the encoding of $(u,v;w)$ | `schubertCat`; `entryCode u v w` |
| The lower triangular positions | `LowerPos n` |
| A label $L=(\mathcal P,\mathcal E)$; its weight $\lvert\det\mathcal E\rvert$ | `Label`; `Label.weight` |
| A family $\omega$ satisfying the strict Monge inequalities (2.46) | `ω : LowerPos n → Fin b → ℚ` with `IsStrictMonge ω` |
| The valuation $\nu\_\omega$ on $\Bbbk(g)$ | `chartOmegaValuation n k ω` |
| $\mathrm{Lab}\_\omega(\mathbf w)$ | `consistentLabels (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω` |
| The basis (6.18); its consistent labels | `stdWeight`; `Witness.consLabels u v w` |
| The ramification index $e\_L$ and residue degree $f\_L$ | `chartRamificationIndex`; `chartResidueDegree` |
| $\mathrm{FP}$; $\mathrm{P}$ | `Complexity.FP`; `Complexity.P` |
| $\\#\mathrm{P}$; metric reductions; $\\#\mathrm{P}$-complete under them | `RelativizedClasses.SharpP`; `RelativizedClasses.MetricReduction`; `RelativizedClasses.MetricSharpPComplete` |

### Theorem 1.1: $\mathrm{Schubert}$ is in $\\#\mathrm{P}$

$\mathrm{Schubert}$ belongs to $\\#\mathrm{P}$. More precisely, there is a
deterministic polynomial-time verifier $V$ with the following property. Let
$\mathbf w=(u,v;w)\in S\_n^3$ be a balanced triple with $u\le w$ and $v\le w$ in
Bruhat order. Then the accepting witnesses of $V$ on input $\mathbf w$ are
precisely the binary encodings of the pairs

$$
(L,j),\qquad L=(\mathcal P,\mathcal E)\text{ a consistent label for }\mathbf w,\qquad j\in\lbrace1,\ldots,\lvert\det\mathcal E\rvert\rbrace.
$$

For all other inputs, $V$ accepts no witnesses.

Here the consistent labels are those for the basis (6.18) of Construction 6.17.
The verifier is a language in `Complexity.P` of pairs of an input and a
witness. The witness of $(L,j)$ is its code of Section 6.4 padded with zeros to
the length $p\_{\mathrm{wit}}(\lvert x\rvert)=3(\lvert x\rvert+1)^{10}$, distinct
pairs have distinct witnesses, and for every bitstring $x$ the number of
accepted witnesses of that length is $\mathrm{Schubert}(x)$, so that
$\mathrm{Schubert}$ is in `RelativizedClasses.SharpP`. Before padding, the code
of a pair has $O(n^4\log(n+1))$ bits, as in Section 6.4: at most
$40n^4\log\_2(n+1)$ for $n\ge1$ (`Witness.length_labelBits_le_log`). The
triples are those with $n\ge1$; on the empty string, which encodes no such
triple, $\mathrm{Schubert}$ is $0$.

The proof follows the paper: by Theorem 1.5 for the basis (6.18), which is
linearly independent and strictly Monge, the pairs $(L,j)$ number
$c^w\_{u,v}$; Theorem 6.16 decides consistency of a label for this basis in
polynomial time, and the code of the basis is computed from the code of the
triple in polynomial time.

These declarations are in `Counting` and `Counting.Witness`
([CountingWitnessMain.lean](SchubertCounting/Paper/CountingWitnessMain.lean),
[CountingWitnessTheorem.lean](SchubertCounting/Paper/CountingWitnessTheorem.lean),
[CountingWitnessVerifier.lean](SchubertCounting/Paper/CountingWitnessVerifier.lean),
[CountingWitnessCode.lean](SchubertCounting/Paper/CountingWitnessCode.lean),
[CountingWitnessCodeBits.lean](SchubertCounting/Paper/CountingWitnessCodeBits.lean),
[CountingInputCode.lean](SchubertCounting/Paper/CountingInputCode.lean),
[CountingWeights.lean](SchubertCounting/Paper/CountingWeights.lean),
[CountingConsistencyBasis.lean](SchubertCounting/Paper/CountingConsistencyBasis.lean)).

| Declaration | Result |
| --- | --- |
| `Witness.exists_verifier` | All of Theorem 1.1 |
| `Witness.schubert_mem_sharpP` | $\mathrm{Schubert}\in\\#\mathrm{P}$ |
| `Witness.verifier_iff` | The accepting witnesses on an admissible triple are the encodings of the pairs $(L,j)$ |
| `Witness.verifier_reject` | No accepting witnesses on other inputs |
| `Witness.witness_inj`, `Witness.length_witness` | Distinct pairs have distinct witnesses, all of length $p\_{\mathrm{wit}}(\lvert x\rvert)$ |
| `Witness.length_labelBits_le_log` | The code of a pair has $O(n^4\log(n+1))$ bits before padding |
| `Witness.schubert_eq_witnessCount` | $\mathrm{Schubert}(x)$ is the number of accepted witnesses |
| `Witness.consistency_mem_P` | Theorem 6.16 for the basis (6.18) |
| `stdWeight`, `linearIndependent_stdWeight`, `isStrictMonge_stdWeight` | Construction 6.17: the basis (6.18), linearly independent and strictly Monge |
| `AnchorBasis.stdCode_mem_FP` | The code of the basis (6.18) is computed in polynomial time |

### Corollary 1.2: $\\#\mathrm{P}$-completeness

$\mathrm{Schubert}$ is $\\#\mathrm{P}$-complete under polynomial-time Turing
reductions.

The Lean statement is the stronger form that the paper states right after the
corollary: $\mathrm{Schubert}$ is $\\#\mathrm{P}$-complete under polynomial-time
metric reductions, each of which is a Turing reduction with a single query. The
hardness, which the paper cites from *A Schubert Sandwich*, is proved here
by the reduction of that paper, in the
[SchubertHardness library](#the-schuberthardness-library). That paper writes
the rank $n$ in front of the entries of a triple; a polynomial-time map sends
each bitstring $x$ to the code of a third of the number of integer codes it
contains followed by $x$, which turns the encoding of Section 6.4 into that of
*A Schubert Sandwich*, and $\mathrm{Schubert}(x)$ is the value of its function
$\mathrm{Schubert}$ at the image, so each function reduces to the other with one
query.

These declarations are in `Counting` and `Counting.Witness`
([CountingWitnessMain.lean](SchubertCounting/Paper/CountingWitnessMain.lean),
[CountingInputCodeHard.lean](SchubertCounting/Paper/CountingInputCodeHard.lean),
[CountingHardness.lean](SchubertCounting/Paper/CountingHardness.lean),
[CountingInputCode.lean](SchubertCounting/Paper/CountingInputCode.lean)).

| Declaration | Result |
| --- | --- |
| `Witness.schubert_metricComplete` | Corollary 1.2, in its stronger form for metric reductions |
| `schubertCat_metricHard` | $\mathrm{Schubert}$ is $\\#\mathrm{P}$-hard under polynomial-time metric reductions |
| `schubert_metricHard` | The hardness of $\mathrm{Schubert}$ on the encoding of *A Schubert Sandwich* |
| `schubert_le_schubertCat`, `schubertCat_eq` | The two encodings reduce to each other with one query |
| `rankCode_mem_FP` | The translation of encodings is computed in polynomial time |

### Theorem 1.3: transversality of Schubert cells

Let $\Bbbk$ be an algebraically closed field of arbitrary characteristic. Let
$r\ge1$ and let $E^1\_\bullet,\ldots,E^r\_\bullet$ be general complete flags in
$\Bbbk^n$. For any permutations $\gamma\_1,\ldots,\gamma\_r\in S\_n$, consider the
Schubert cells $X^\circ\_{\gamma\_1}(E^1\_\bullet),\ldots,X^\circ\_{\gamma\_r}(E^r\_\bullet)$.
Then the following hold.

- (i) These cells meet transversely at every point of their intersection.
- (ii) If the codimensions of these cells sum to $\dim\mathrm{Fl}(n)$, then

$$
\bigcap\_{a=1}^r X\_{\gamma\_a}(E^a\_\bullet)=\bigcap\_{a=1}^r X^\circ\_{\gamma\_a}(E^a\_\bullet)
$$

as subschemes of $\mathrm{Fl}(n)$, and this common intersection is finite and
reduced.

Here $X^\circ\_\gamma(E\_\bullet)$ has dimension $\ell(\gamma)$, and
$\mathrm{Fl}(n)$ is the flag scheme over $\Bbbk$ of the
[FlagVarieties library](#the-flagvarieties-library).

The reference flags are $E^a\_\bullet=G\_aE\_\bullet$, where $G\_a$ is the matrix
of the big cell of $w\_0$ with coordinates $x\_a$
(`SchubertIntersections.cellMatrix`), and the flags are indexed by any finite type. A general choice is one at which a
fixed nonzero polynomial $q$ in all these coordinates does not vanish; the same
$q$ serves for every choice of permutations. The points of the cells are flags
$HE\_\bullet$ with $H$ invertible, and tangent vectors are given by points over
the dual numbers: transversality at $HE\_\bullet$ says that for every family of
matrices $d\_a$ there is one matrix $A$ such that, for every $a$, the first-order
motion of $HE\_\bullet$ by $A-d\_a$ stays in the $a$-th cell. The equality in (ii)
is stated as: the scheme-theoretic intersection of the Schubert varieties is
finite and reduced, and each of its points is a flag lying in every cell.

The proof follows the paper: some choice of cells fails to meet transversely
at a common point exactly when the reference flags lie under a nonzero point of
the conormal locus of Lemma 2.4, whose components have dimension at most
$r\dim\mathrm{Fl}(n)$ by the isotropy argument of Lemma 2.3, so these
reference flags form a proper closed subset; at expected dimension zero the
intersection then avoids the boundaries of the cells.

These declarations are in `Counting`
([CountingSchubertTransverseComplete.lean](SchubertCounting/Paper/CountingSchubertTransverseComplete.lean),
[CountingSchubertTransverseCellTangent.lean](SchubertCounting/Paper/CountingSchubertTransverseCellTangent.lean),
[CountingSchubertTransverseClosure.lean](SchubertCounting/Paper/CountingSchubertTransverseClosure.lean),
[CountingSchubertTransverseClosedScheme.lean](SchubertCounting/Paper/CountingSchubertTransverseClosedScheme.lean),
[CountingSchubertTransverseDual.lean](SchubertCounting/Paper/CountingSchubertTransverseDual.lean)).

| Declaration | Result |
| --- | --- |
| `schubert_transversality_complete` | All of Theorem 1.3 |
| `InTranslatedSchubertCell`, `translatedSchubertIdeal` | The cells $X^\circ\_\gamma(GE\_\bullet)$, and the scheme-theoretic intersection of the $X\_{\gamma\_a}(G\_aE\_\bullet)$ |
| `schubert_dual_cell_lift_iff` | A first-order motion stays in a cell exactly when its matrix lies in the sum of the two flag stabilizers |
| `translatedSchubert_finite_reduced` | (ii): the intersection is finite and reduced |
| `cotangent_dimension_of_global_vanishing`, `conormal_bound` | Lemmas 2.3 and 2.4 |

### Corollary 1.4: partial flag varieties

Both assertions of Theorem 1.3 hold for $\mathrm{Fl}(d\_1,\ldots,d\_s;n)$.

Here $\mathrm{Fl}(d\_1,\ldots,d\_s;n)$ is the image of $\mathrm{Fl}(n)$ in a
product of Grassmannians, and its cells and Schubert varieties are indexed by
permutations through their images; in (ii) the permutations are the minimal
representatives (`PartialSchubertMinimal`) and the codimensions are taken in
$\mathrm{Fl}(d\_1,\ldots,d\_s;n)$ (`partialFlagDimension`). The reference flags,
the general choice, the tangent vectors and the form of (ii) are as in
Theorem 1.3, and a single polynomial $q$ serves for every sequence of ranks.
The Lean statement allows any sequence $d\_1,\ldots,d\_s$ of ranks at most $n$.

These declarations are in `Counting`
([CountingSchubertTransversePartialFinite.lean](SchubertCounting/Paper/CountingSchubertTransversePartialFinite.lean),
[CountingSchubertTransversePartialCells.lean](SchubertCounting/Paper/CountingSchubertTransversePartialCells.lean),
[CountingSchubertTransversePartialClosure.lean](SchubertCounting/Paper/CountingSchubertTransversePartialClosure.lean)).

| Declaration | Result |
| --- | --- |
| `schubert_transversality_partial` | All of Corollary 1.4 |
| `InTranslatedPartialSchubertCell`, `translatedPartialSchubertIdeal` | The partial cells and the scheme-theoretic intersection of the partial Schubert varieties |
| `schubert_transversality_partial_cells` | (i) for partial flags |
| `translatedPartialSchubert_finite_reduced`, `translatedPartialSchubert_point_in_cells` | (ii) for partial flags |

### Theorem 1.5: the weight formula

Let $\mathbf w=(u,v;w)$ be a balanced triple with $u\le w$ and $v\le w$ in
Bruhat order. Let $\omega=(\omega\_p)\_p$ be a basis of $\mathbb Q^N$ indexed by
the lower triangular positions and satisfying the strict Monge inequalities.
Then

$$
c^w\_{u,v}=\sum\_{L\in\mathrm{Lab}\_\omega(\mathbf w)}e\_Lf\_L=\sum\_{(\mathcal P,\mathcal E)\in\mathrm{Lab}\_\omega(\mathbf w)}\lvert\det\mathcal E\rvert.\qquad(1.6)
$$

Moreover, for each consistent label $L=(\mathcal P,\mathcal E)$, exactly
$\lvert\det\mathcal E\rvert$ solutions carry $L$, and we have
$e\_L=\lvert\det\mathcal E\rvert$ and $f\_L=1$.

Here $\Bbbk$ is an algebraically closed field of arbitrary characteristic, $g$ is
the lower triangular matrix whose $N=\binom{n+1}{2}$ entries are independent
indeterminates, and $\nu\_\omega$ is the valuation of $\Bbbk(g)$ trivial on
$\Bbbk$ with $\nu\_\omega(g\_p)=\omega\_p$. A solution is the tuple $q$ of Deodhar
parameters of a point of the generic intersection, it carries the label of the
tuple of valuations $\nu(q\_i)$, and $e\_L$ and $f\_L$ are the index of the value
groups and the degree of the residue fields of $\Bbbk(g)\subseteq\Bbbk(g,q)$.

The Lean statement is more general than the paper's: $\omega$ may be any
linearly independent family in $\mathbb Q^b$ satisfying the strict Monge
inequalities. It gives an extension $\nu$ of $\nu\_\omega$ to the algebraic
closure of $\Bbbk(g)$, with each value a rational multiple of a value of
$\nu\_\omega$, and proves for it that each solution carries exactly one
consistent label, that the solutions carrying a consistent label $L$ form a
nonempty finite set of $\lvert\det\mathcal E\rvert$ elements, and that $e\_L$ and
$f\_L$ at each of them are $\lvert\det\mathcal E\rvert$ and $1$. The formula is
proved for every valuation on the algebraic closure of $\Bbbk(g)$ trivial on
$\Bbbk$ with $\nu(g\_p)=\omega\_p$, in particular for every extension of
$\nu\_\omega$, and a further version allows values in any totally ordered
$\mathbb Q$-vector space.

The proof follows the paper: the points of the intersection are pairs of flags
in open Richardson varieties (Proposition 2.6) whose Deodhar parameters lie in
the open components (Proposition 2.28), through the Marsh–Rietsch
parametrization (Construction 2.22); a solution carries at most one label,
which is consistent (Proposition 3.4), and the solutions carrying a consistent label are counted by
residue lifting and a binomial system (Lemmas 3.5 and 3.7, Proposition 3.8); by
Theorem 4.5 every solution carries a label, and Lemma 4.49 gives the
ramification index and residue degree.

These declarations are in `Counting`
([CountingWeightFormulaOmega.lean](SchubertCounting/Paper/CountingWeightFormulaOmega.lean),
[CountingWeightFormulaOmegaLabels.lean](SchubertCounting/Paper/CountingWeightFormulaOmegaLabels.lean),
[CountingWeightFormulaAllFields.lean](SchubertCounting/Paper/CountingWeightFormulaAllFields.lean),
[CountingConsistTermsMin.lean](SchubertCounting/Paper/CountingConsistTermsMin.lean),
[CountingAdmissible.lean](SchubertCounting/Paper/CountingAdmissible.lean),
[CountingLabel.lean](SchubertCounting/Paper/CountingLabel.lean)).

| Declaration | Result |
| --- | --- |
| `schubert_weight_formula_omega` | All of Theorem 1.5 and (1.6), for an extension of $\nu\_\omega$ |
| `schubert_weight_formula_omega_of` | The same for every valuation with $\nu(g\_p)=\omega\_p$ trivial on $\Bbbk$ |
| `ChartWeightFormula` | The formula, the labels carried, the number of solutions carrying each label, and $e\_L$ and $f\_L$ |
| `exists_chartOmegaValuation_extension` | Lemma 2.33: the extension of $\nu\_\omega$ to the algebraic closure |
| `schubert_weight_formula_all_fields`, `valuationConsistentLabels_lex` | The formula for values in a totally ordered $\mathbb Q$-vector space, and its labels for lexicographic values |
| `IsConsistentLabel`, `consistentLabelsWrt_eq_valuation` | Definition 2.38, and its agreement with the Cramer-ratio test |
| `exists_open_richardsonPair_scheme_count`, `IncMap.incidence_count` | Propositions 2.6 and 2.28 |
| `marshRietsch_deodharComponent` | Construction 2.22: the Marsh–Rietsch parametrization |
| `chartSolution_carries_label_iff`, `balanced_label_fiber_count` | Propositions 3.4 and 3.8 |
| `torus_binomial_count` | Lemma 3.7: the length and reducedness of the binomial system |
| `label_ramification_index_residue` | Lemma 4.49: $e\_L=\lvert\det\mathcal E\rvert$ and $f\_L=1$ |

### Theorem 4.5: three flags span the values

Let $(u,v;w)$ be a balanced triple and let $g\in B^-$ be Monge-generic. Then
$E\_\bullet$ and $gE\_\bullet$ are opposite. For every solution
$(F\_\bullet,G\_\bullet)$ of (2.7), let $H\_\bullet$ be the flag defined by (4.4).
The following hold.

- (i) The flags $F\_\bullet$, $G\_\bullet$ and $H\_\bullet$ lie in their respective
  open Deodhar components.
- (ii) The $N$ valuations of the Deodhar parameters of $F\_\bullet$, $G\_\bullet$
  and $H\_\bullet$ and of the diagonal entries $\Lambda\_{11},\ldots,\Lambda\_{nn}$
   form a basis of $\mathrm{Span}\_{\mathbb Q}\lbrace\omega\_p\rbrace$.

Here $g$ is Monge-generic if its entries below the diagonal are nonzero and the
valuations $\omega\_p=\nu(g\_p)$ are linearly independent over $\mathbb Q$ and
satisfy the strict Monge inequalities, for a valuation $\nu$ on a division ring.

The Lean statement is more general than the paper's: the valuations are composed
with any additive map from the value group to a rational vector space under
which the values of the entries of $g$ stay linearly independent. The solutions
are pairs of matrices $F$ and $G$ in the Richardson varieties
$R\_{w\_0u,w\_0w}$ and $R\_{w\_0v,w\_0w}$ with $gG=Fb$ for an upper triangular $b$,
and the conclusion gives the three Deodhar paths without descents, the
independence of the list of values and the equality of spans. The full-rank
tensor in the proof is the one attached to the factorization of $g$ along its
insertion chart, which over a field agrees with $\Theta$ of Lemma 4.21.

The proof follows the paper: a tensor of rank $N$ is built from the values of
the entries of $g$ (Construction 4.16, Lemma 4.21), and each solution gives a
second decomposition of it from the three flags with at most $N$ terms
(Lemma 4.41), with equality only in the open components.

These declarations are in `Counting`
([CountingTriangleLatticeTheorems.lean](SchubertCounting/Paper/CountingTriangleLatticeTheorems.lean),
[CountingSpanThreeFlags.lean](SchubertCounting/Paper/CountingSpanThreeFlags.lean),
[CountingSpanFlagDimension.lean](SchubertCounting/Paper/CountingSpanFlagDimension.lean)).

| Declaration | Result |
| --- | --- |
| `monge_three_flag_span` | All of Theorem 4.5 |
| `ThreeFlagSpanData` | The three open charts, the independent values and their span |
| `exists_threeFlagSpan` | (i) and (ii) for each solution |
| `threeFlagValueList_length` | Each descent removes two values from the three lists |
| `monge_target_rank_division` | Lemma 4.21: the tensor of rank $N$ |
| `omission_tensor_of_reduced_word` | Lemma 4.41: the decomposition from the three flags |

### Theorem 6.12: block orders of an inverse pencil

Let $K$ be a finite field of characteristic two, specified by the
multiplication table of a basis over $\mathbb F\_2$. Let $m\_F,m\_G\ge0$ and
$s\ge1$ be integers given in unary, and put $m=m\_F+m\_G$. Given these data
alone, one can compute a positive integer $h\_0$, both its value and the
running time bounded by a polynomial in the bit length of these data, for which
the following holds. Put $h=h\_0$, let
$\mathbf X=(\mathbf X\_1,\ldots,\mathbf X\_{m\_F})$ and
$\mathbf Y=(\mathbf Y\_1,\ldots,\mathbf Y\_{m\_G})$ be lists of $h\times h$
matrices whose entries are jointly algebraically independent over $K$, and
form $Z=(Z\_1,\ldots,Z\_m)$ as in (6.8). Given in addition an affine linear
pencil $A$ of size $t\le s$ in $m$ variables over $K$, by its coefficient
matrices, and integers $a\_1,\ldots,a\_m$ in binary, one can test whether $A(Z)$
is invertible and, if so, compute

$$
\min\_{1\le i,j\le h^2}\mathrm{ord}\_\pi\Bigl(\bigl\[A(\pi^{a\_1}Z\_1,\ldots,\pi^{a\_m}Z\_m)^{-1}\_{r,c}\bigr\]\_{ij}\Bigr)
$$

for every pair of block indices $1\le r,c\le t$, in deterministic time
polynomial in the total bit length of the input. Replacing $h\_0$ by any positive
multiple of $h\_0$ changes neither the invertibility of $A(Z)$ nor any of these
minima.

Here the input is one binary string, from which polynomial-time functions read
the multiplication table of the field and the integers $m\_F$, $m\_G$ and $s$.
The matrices $\mathbf X\_i$ and $\mathbf Y\_j$ are the generic matrices over the
field of rational functions in their entries (`TensorGenField`), and the
inverse is taken over the Laurent series in $\pi$ (`Laur`). In (6.8)
$\mathrm{vec}$ lists the entries of a matrix column by column, so the two tensor
factors are interchanged: $Z\_i=\mathrm{Id}\_h\otimes\mathbf X\_i$ and
$Z\_{m\_F+j}=\mathbf Y\_j\otimes\mathrm{Id}\_h$. The output is a bitstring whose
first bit is the invertibility of $A(Z)$, followed by the minima in words of a
fixed width.

The proof follows Sections 7 and 8: the generic matrices are replaced by explicit
matrices over $K$, built from the rectangular test of Proposition 7.16 and the
universal squares of Proposition 7.40, which preserve invertibility and the
minimal orders, and the exponents, which may be exponentially large, are
incorporated one bit at a time after doubling (Proposition 8.23), for both
lists of variables (Proposition 8.35). The
results of Sections 7 and 8 that the paper states over $\mathfrak B(\pi)$ are stated
over the Laurent series division ring $\mathfrak B((\pi))$.

These declarations are in `Counting.ProbePair`
([CountingProbePairRunBlocks.lean](SchubertCounting/Paper/CountingProbePairRunBlocks.lean),
[CountingProbePairCodeBlocks.lean](SchubertCounting/Paper/CountingProbePairCodeBlocks.lean),
[CountingProbePairCodeSizes.lean](SchubertCounting/Paper/CountingProbePairCodeSizes.lean)).

| Declaration | Result |
| --- | --- |
| `ProbePair.probePairBlocksRawS_correct` | All of Theorem 6.12 for one matrix size |
| `ProbePair.probePairBlocksRawS_FP` | The computation runs in polynomial time |
| `ProbePair.probePairH0`, `ProbePair.probePairH0_unary`, `ProbePair.probePairH0_pos` | $h\_0$, positive and computed in polynomial time |
| `ProbePair.probePairMinOrder_multiple` | Positive multiples of $h\_0$ give the same answers |
| `rectDiv_test` | Proposition 7.16: the rectangular test |
| `UniSquareData.full_test_generic` | Proposition 7.40 |
| `BitStep.probe_update` | Proposition 8.23: the update by one bit |
| `ProbePair.two_list_update_uni` | Proposition 8.35: the update for two lists |

### Corollary 6.13: block values of a Gauss valuation

With $K$, $m\_F$, $m\_G$, $s$ as in Theorem 6.12, one can compute a positive
integer $h$, with polynomial bounds, for which the following holds. Let
$\mathbf X$, $\mathbf Y$ and $Z$ be as in Theorem 6.12, let $q=(q\_1,\ldots,q\_m)$
be algebraically independent over $K(\mathbf X,\mathbf Y)$, and let
$\nu\colon K(\mathbf X,\mathbf Y)(q)^\times\to\mathbb Q^k$ be a Gauss valuation
trivial on $K(\mathbf X,\mathbf Y)$. Given in addition an affine linear pencil
$A$ of size $t\le s$ in $m$ variables over $K$, an integer $k\ge1$ in unary and
the rational coordinates of $\nu(q\_1),\ldots,\nu(q\_m)$ in binary, one can test
whether $A(qZ)$ is invertible and, if so, compute
$\min\_{1\le i,j\le h^2}\nu\bigl(\[A(qZ)^{-1}\_{r,c}\]\_{ij}\bigr)$ for every pair of
block indices $1\le r,c\le t$, in deterministic time polynomial in the total
bit length of the input.

The input is read as in Theorem 6.12, the values $\nu(q\_i)$ are given by their
numerators and denominators in words of a common width (`VectorBlocks.ratCode`),
and the matrix size is $h=h\_0$. The proof follows the paper: the values are
packed into one integer per variable by an order-preserving additive map, and
Theorem 6.12 is applied to these exponents.

These declarations are in `Counting.VectorBlocks`
([CountingVectorBlocksCorollary.lean](SchubertCounting/Paper/CountingVectorBlocksCorollary.lean),
[CountingVectorBlocksRunFP.lean](SchubertCounting/Paper/CountingVectorBlocksRunFP.lean),
[CountingVectorBlocks.lean](SchubertCounting/Paper/CountingVectorBlocks.lean)).

| Declaration | Result |
| --- | --- |
| `VectorBlocks.vectorBlocksRaw_correct` | All of Corollary 6.13 for the matrix size $h$ |
| `VectorBlocks.vectorBlocksRaw_FP` | The computation runs in polynomial time |
| `VectorBlocks.vbH_computable` | $h$ is positive and computed in polynomial time |
| `VectorBlocks.blockMinValue` | $\min\_{i,j}\nu(\[P\_{r,c}\]\_{ij})$ |

### Theorem 6.16: testing consistency

There is a deterministic algorithm, independent of the algebraically closed
ground field $\Bbbk$, with the following property. Given a balanced triple
$\mathbf w=(u,v;w)\in S\_n^3$ in one-line notation satisfying $u\le w$ and
$v\le w$, a label $L=(\mathcal P,\mathcal E)\in\mathrm{Lab}(\mathbf w)$ and a
strictly Monge basis $\omega=(\omega\_p)\_p$ of $\mathbb Q^N$ with rational
coordinates given in binary, the algorithm decides whether
$L\in\mathrm{Lab}\_\omega(\mathbf w)$ in time polynomial in the total bit length
of $\mathbf w$, $L$ and $\omega$.

The algorithm is a language in `Complexity.P` (`ConsistencyBasisInP`) on the
pairs of the code of the triple, with its rank in front, the code of the
partition and of $\mathcal E$, and the code of $\omega$. Here consistency is
tested with complex coefficients, which gives the consistent labels over every
algebraically closed field.

The proof follows the paper: Corollary 6.13 is applied over $\mathbb F\_2$ to the
anchor pencil of Lemma 6.10, and Proposition 5.36 and Lemma 5.22 show that the
resulting test decides consistency.

These declarations are in `Counting`, `Counting.AnchorPencil` and
`Counting.AnchorBlock`
([CountingAnchorPencilAdmissibility.lean](SchubertCounting/Paper/CountingAnchorPencilAdmissibility.lean),
[CountingConsistencyBasis.lean](SchubertCounting/Paper/CountingConsistencyBasis.lean),
[CountingAnchorBlockAccept.lean](SchubertCounting/Paper/CountingAnchorBlockAccept.lean),
[CountingAnchorBasisCode.lean](SchubertCounting/Paper/CountingAnchorBasisCode.lean)).

| Declaration | Result |
| --- | --- |
| `AnchorPencil.consistencyBasisInP_anchorPencil` | All of Theorem 6.16 |
| `ConsistencyBasisInP`, `DecidesConsistencyBasis` | A language in $\mathrm{P}$ deciding consistency for every strictly Monge basis |
| `basisCode` | The code of $\omega$ |
| `AnchorPencil.anchorPencilTest_mem_P`, `AnchorPencil.anchorPencilTest_decides` | The test runs in polynomial time and decides consistency |
| `AnchorBlock.lin_anchor_pencil` | Lemma 6.10: the anchor pencil |
| `OpTransfer.transfer_blocks` | Proposition 5.36 |
| `Spec.prime_label` | Lemma 5.22 |

### Every other statement

Every other statement of the paper is formalized as well. The formalized
statements comprise:

- the definitions of Sections 2 to 8, among them the incidence map and the incidence matrix, subexpressions, labels and the solutions that carry them, consistent labels, the pivot valuations and Gauss valuations;
- the constructions, examples and remarks of Sections 2 to 8, among them the two labels of Remark 4.54, which the paper found by a computer search;
- the lemmas, propositions and corollaries of Sections 2 to 8;
- the displayed equations that their proofs cite as results;
- the results it cites, among them the rank criterion for the Bruhat order (Björner and Brenti), the Marsh–Rietsch parametrization, the extension of valuations (Lang), the length and reducedness of binomial schemes (Eisenbud and Sturmfels), the local Bézout theorem of Alonso and Lombardi, the Bruhat normal form over division rings (Draxl), the valuation of the Dieudonné determinant (Draxl and Oki), and the reduction from $\\#\mathrm{SAT}$ of *A Schubert Sandwich*.

[docs/STATEMENTS.md](docs/STATEMENTS.md) lists each statement, in the order of
the paper, with its Lean declarations and a short note where the Lean
statement or proof differs from the paper.

Remark 4.48 is formalized through its three identities, proved for each
exchange of pivot vectors; its interpretation of these identities through the
spline modules of Lesnevich is outside the scope of the formalization.

## Computational examples

The Python script [verify_labels.py](verify_labels.py), which the paper cites,
checks the two examples of the paper exactly, in rational arithmetic: the
rank-fourteen triple of Remark 4.54, with two consistent labels of weights one
and two for the basis (6.18), and the rank-seven triple of Remark 5.26 and
Appendix A, with three consistent labels of weight one for the basis (6.18) and
two of weights one and two for a second basis. For each list it checks the
consistency and the weights of the labels, and it computes the Schubert
coefficient $3$ independently by Monk's rule, so that by Theorem 1.5 each list
is complete. It needs only the Python standard library and runs in a few
seconds:

```text
python verify_labels.py
```

The script is separate from the Lean development, which proves independently
that the triple of Remark 4.54 has exactly these two consistent labels
(`RankExample.example_labels_exact`).

## Libraries

The Lean library `SchubertCounting` is divided into twenty-six parts.
Twenty-five are general libraries and do not import the twenty-sixth, which
contains the paper. `LinearProgramming`, `RationalRotations`, `FlagVarieties`,
`AnalyticNullSets`, `PolynomialSystems`, `BruhatIntervals`, `SeriesFields`,
`TorusEquations` and `FreeField` import no other library. `Encodings`,
`Ellipsoid`, `FPLinearAlgebra` and `SkewFields` build on `LinearProgramming`;
`FPPolynomials` on `LinearProgramming` and `FPLinearAlgebra`; `FPFields` on
`LinearProgramming`, `FPLinearAlgebra` and `FPPolynomials`;
`RelativizedClasses` on `Encodings`; `Permanents` on `Encodings` and
`RelativizedClasses`; `Permutations` and `ReductiveGroups` on `FlagVarieties`;
`SchubertPolynomials` on `FlagVarieties` and `Permutations`;
`SchubertIntersections` on `FlagVarieties`, `Permutations`,
`SchubertPolynomials`, `AnalyticNullSets` and `PolynomialSystems`;
`CompactIncidence` on `FlagVarieties` and `RationalRotations`; `GroupActions`
on `FlagVarieties` and `ReductiveGroups`; `SchubertGeometry` on
`BruhatIntervals`, `ReductiveGroups` and `GroupActions`; and
`SchubertHardness` on `LinearProgramming`, `Encodings`, `RelativizedClasses`,
`Permanents`, `FlagVarieties`, `Permutations`, `SchubertPolynomials`,
`SchubertIntersections` and `CompactIncidence`. A project can use any of them by
importing the library, without the paper. Among their results are the rank
criterion for the Bruhat order of permutations (`BruhatIntervals`), the
reduction from $\\#\mathrm{SAT}$ to $\mathrm{Schubert}$ of *A Schubert Sandwich*
(`SchubertHardness`) with the parsimonious Cook–Levin theorem (`Permanents`),
Monk's rule, Macdonald's block-sum formula and the two-box column Pieri rule
(`SchubertPolynomials`), the equality of the generic intersection counts with
the structure constants of Schubert polynomials (`SchubertIntersections`), the
Bruhat decomposition, Schubert cells and Richardson varieties of a reductive
group (`ReductiveGroups`, `GroupActions`, `SchubertGeometry`), the
Newton–Puiseux theorem (`SeriesFields`), the count of solutions of monomial
equations on a torus (`TorusEquations`), Malcev–Neumann series and the Magnus
expansion of the free group (`SkewFields`), the ellipsoid method of Grötschel,
Lovász and Schrijver (`Ellipsoid`), and polynomial-time linear algebra,
polynomial arithmetic and constructions of finite fields (`FPLinearAlgebra`,
`FPPolynomials`, `FPFields`).

### The LinearProgramming library

[SchubertCounting/LinearProgramming/](SchubertCounting/LinearProgramming)
(namespace `LinearProgramming`, 19 files) develops polynomial-time arithmetic
on families of fixed-width integer words: sums, differences, products, powers,
factorials and quotients over polynomial ranges, searches for the least index
with a property and for a largest value, and vectors and matrices with
polynomial-time entries. On integer matrices it gives the fraction-free
Bareiss elimination for determinants, run on stored matrices in polynomial
time, Hadamard's inequality and the bounds on minors that it gives, the
positivity of the leading principal minors of the Gram matrix of independent
rows, and exact inverses of nonsingular integer matrices with the common
denominator $(\det B)^2$, computed from bordered Gram minors, with a
polynomial-time test of nonsingularity.

| Declaration | Result |
| --- | --- |
| `LinearProgramming.WordFn`, `LinearProgramming.WordFn.sum`, `LinearProgramming.WordFn.prod` | Integer families computable in polynomial time, closed under sums and products over polynomial ranges |
| `LinearProgramming.WordFn.pow`, `LinearProgramming.WordFn.factorial`, `LinearProgramming.WordFn.tdiv` | Powers, factorials and truncated quotients of words in polynomial time |
| `LinearProgramming.det_eq_mul_det_schur`, `LinearProgramming.bareiss_int_eq_borderedMinor` | One step of Gaussian elimination; the Bareiss entries are bordered minors and the pivots leading principal minors |
| `LinearProgramming.bareissStrLoop_mem_FP`, `LinearProgramming.bareissStrLoop_eq` | Fraction-free elimination on stored matrices in polynomial time, exact at a sufficient word width |
| `LinearProgramming.abs_det_le_prod_column_norm` | Hadamard's inequality $\lvert\det A\rvert\le\prod\_j\lVert a\_j\rVert$ for the columns $a\_j$ of $A$ |
| `LinearProgramming.gram_leadMinor_pos` | The Gram matrix of independent integer rows has positive leading principal minors |
| `LinearProgramming.inverseDen_eq_det_sq`, `LinearProgramming.inverseNum_div_den` | The inverse of a nonsingular integer matrix with the common denominator $(\det B)^2$ |
| `LinearProgramming.inverseNonsingular_fpPred`, `LinearProgramming.safeInverseNum_wordFn` | Nonsingularity decided in polynomial time, and the inverse numerators as polynomial-time words |

### The Encodings library

[SchubertCounting/Encodings/](SchubertCounting/Encodings) (namespace
`Encodings`, 26 files) develops binary encodings and their polynomial-time
parsing: self-delimiting positive integers and streams of them, bounded lists
of natural numbers, records of indexed values, unary encodings, integers and
finite integer linear systems, and triples of permutations in one-line
notation, both as encoded lists and in the rank-prefixed code of positive
one-based entries, with their validation and translation. It also computes in
polynomial time the inversion count of a permutation, the steps of sorting by
least adjacent descents and the entries of the reversed sorting word, bit
lengths and binary ceiling logarithms.

| Declaration | Result |
| --- | --- |
| `Encodings.positiveIntCode`, `Encodings.positiveToken_fpPred`, `Encodings.tokenTail_reconstruct` | Self-delimiting positive integers, their validation in polynomial time, and the reconstruction of a validated stream |
| `Encodings.permutationCode`, `Encodings.paperTripleValid_iff` | The rank-prefixed code of three permutations, and the strings that are valid codes |
| `Encodings.paperTripleValid_fpPred`, `Encodings.paperTripleToInternal_mem_FP` | Valid codes recognized and translated in polynomial time |
| `Encodings.validPermutationTriple_fpPred`, `Encodings.parsedPermutation_encodeTriple_ofFn` | Encoded permutation triples recognized in polynomial time, and parsed back to the original permutations |
| `Encodings.naturalInversionCount_eq_card`, `Encodings.boundedTripleInversionCount_unary` | Inversion counts, computed in polynomial time |
| `Encodings.adjacentSortingIterStr_vecStr`, `Encodings.adjacentSortingQueryStr_unary` | Sorting by least adjacent descents on fixed-width words, and the entries of the reversed sorting word in polynomial time |
| `Encodings.intDataEncode`, `Encodings.IntPolyhedron` | Integers and finite systems of integer linear inequalities as binary data |
| `Encodings.clog_two_eq_size_pred`, `Encodings.natClogTwo_unary` | $\lceil\log\_2 n\rceil$ is the bit length of $n-1$, computed in polynomial time |

### The RelativizedClasses library

[SchubertCounting/RelativizedClasses/](SchubertCounting/RelativizedClasses)
(namespace `RelativizedClasses`, 15 files) defines counting classes over
complexitylib's polynomial-time classes: $\\#\mathrm{P}$ as counts of accepted
witnesses of polynomial length, with zero padding of witnesses and witness
lengths computed in polynomial time; polynomial-time metric reductions, which
make one exact query, with their composition and $\\#\mathrm{P}$-hardness and
completeness under them; and randomized exact counting
$\mathrm{BP}\cdot\\#\mathrm{P}$. It also fixes the canonical binary form of
counts, with the polynomial-time computation of their residues modulo powers
of two and their quotients by them, and identifies polynomial-time predicates
with complexitylib's class $\mathrm{P}$.

| Declaration | Result |
| --- | --- |
| `RelativizedClasses.SharpP`, `RelativizedClasses.witnessCount_zeroPadding` | $\\#\mathrm{P}$, and zero padding of witnesses |
| `RelativizedClasses.mem_SharpP_of_unary_length` | Counts of witnesses of a polynomial-time computable length are in $\\#\mathrm{P}$ |
| `RelativizedClasses.MetricReduction`, `RelativizedClasses.MetricReduces.trans`, `RelativizedClasses.MetricSharpPComplete` | Metric reductions, by one polynomial-time query and polynomial-time postprocessing of the exact answer; their transitivity; and $\\#\mathrm{P}$-completeness under them |
| `RelativizedClasses.BPSharpP` | $\mathrm{BP}\cdot\\#\mathrm{P}$: exact counts on at least two thirds of the seeds |
| `RelativizedClasses.residueCountAnswer_pair`, `RelativizedClasses.shiftCountAnswer_pair` | A binary count modulo $2^k$ and its quotient by $2^k$ |
| `RelativizedClasses.mem_P_of_fpPred`, `RelativizedClasses.fpPred_of_mem_P` | Polynomial-time predicates are the languages in $\mathrm{P}$ |

### The Permanents library

[SchubertCounting/Permanents/](SchubertCounting/Permanents) (namespace
`Permanents`, 156 files) studies counting problems around the permanent: the
permanent of zero-one matrices as the number of perfect matchings, the
parsimonious Cook–Levin theorem that turns every function in $\\#\mathrm{P}$
into the number of satisfying assignments of a CNF formula, or of a $3$-CNF
formula, computed in polynomial time, and $\\#\mathrm{SAT}$ on encoded $3$-CNF
formulas. It also develops exactly-one constraints with parsimonious gates,
orientations of labeled graphs with prescribed indegrees, whose number is
congruent modulo $2^s$ to the number of satisfying assignments of a formula,
allocations of labeled jobs to sites within allowed intervals, with two jobs
at each site, whose number has the same residue, and interval matrices, whose
permanents count allocations.

| Declaration | Result |
| --- | --- |
| `Permanents.permanent01`, `Permanents.permanent01_eq_card` | The zero-one permanent, as the number of perfect matchings |
| `Permanents.sharpP_parsimonious_formula`, `Permanents.sharpP_parsimonious_threeCNF` | Parsimonious Cook–Levin: every function in $\\#\mathrm{P}$ counts the satisfying assignments of polynomial-time CNF, and $3$-CNF, formulas |
| `Permanents.threeCNFCount`, `Permanents.validThreeCNFCode_fpPred` | $\\#\mathrm{SAT}$ on encoded $3$-CNF formulas, $0$ on other strings, with validity decided in polynomial time |
| `Permanents.exactlyOneCNF_count` | Exactly-one constraints with the same number of satisfying assignments |
| `Permanents.cnfOrientationCount_modEq` | Satisfying assignments and target orientations of a simple bipartite graph, congruent modulo $2^s$ |
| `Permanents.orientationTwo_congr` | Target orientations and interval allocations with two jobs at each site, congruent modulo $2^s$ |
| `Permanents.satAllocation_spec` | For a $3$-CNF formula $F$, interval allocations read from its encoding, with count $\equiv\\#\mathrm{SAT}(F)\pmod{2^s}$ |
| `Permanents.permanent01_labelledAllocationMatrix`, `Permanents.allocationPolynomial_coeff` | Allocation counts as permanents, up to the factor $\prod\_s c\_s!$, and as coefficients of a product of linear forms |

### The RationalRotations library

[SchubertCounting/RationalRotations/](SchubertCounting/RationalRotations)
(namespace `RationalRotations`, 3 files) defines the unitary $2\times2$
rotation $\mathcal R(z)$ with disk parameter $z\in\mathbb{C}$, whose entries are
rational functions of the real and imaginary parts of $z$, and its form in
polar coordinates $z=re^{2\pi i\theta}$, given by the radial functions
$(1-r^2)/(1+r^2)$ and $2r/(1+r^2)$, with elementary bounds on these functions.

| Declaration | Result |
| --- | --- |
| `RationalRotations.rotationBlock`, `RationalRotations.rotationBlock_mem_unitaryGroup` | The rotation $\mathcal R(z)$, with diagonal entries $(1-\lvert z\rvert^2)/(1+\lvert z\rvert^2)$ and off-diagonal entries $2z/(1+\lvert z\rvert^2)$ and $-2\bar z/(1+\lvert z\rvert^2)$, which is unitary |
| `RationalRotations.rotationBlock_zero` | $\mathcal R(0)=I$ |
| `RationalRotations.radialA`, `RationalRotations.radialU` | The radial functions $(1-r^2)/(1+r^2)$ and $2r/(1+r^2)$ |
| `RationalRotations.polarRotation`, `RationalRotations.polarRotation_eq` | The entries of $\mathcal R(re^{2\pi i\theta})$ in terms of the radial functions and $e^{2\pi i\theta}$ |
| `RationalRotations.two_abs_le_denominator`, `RationalRotations.radial_numerator_abs_le` | $2\lvert r\rvert\le1+r^2$ and $\lvert1-r^2\rvert\le1+r^2$ |

### The FlagVarieties library

[SchubertCounting/FlagVarieties/](SchubertCounting/FlagVarieties) (namespaces
`FlagVarieties`, `Schubert` and `SchubertIntersections`, 319 files) develops the
complete flag scheme $\mathrm{Fl}\_n$ over $\mathrm{Spec}\\,R$ for a commutative
ring $R$, glued from affine incidence charts, as the scheme representing
complete flags of locally free quotients of $\mathcal{O}^n$: its points with
values in an $R$-algebra $A$ are the complete flags of $A^n$ with finite
projective quotients, and it is separated, quasi-compact, locally of finite
type and proper over $\mathrm{Spec}\\,R$, with the action of $\mathrm{GL}\_n$.
The same gluing gives the Grassmannian of locally free quotients of rank $d$ of
$\mathcal{O}^n$, which is separated and carries the action of $\mathrm{GL}\_n$.
The big cells of $\mathrm{Fl}\_n$, indexed by permutations, cover it, and over
each of them the orbit map $g\mapsto gE\_\bullet$ of $\mathrm{GL}\_n$ is a product
with the Borel subgroup $B$ of upper triangular matrices, the stabilizer of the
standard flag. Schubert varieties are the scheme-theoretic images of the orbit
maps $b\mapsto bwE\_\bullet$ of $B$, with their boundaries; when the coordinate
ring of $B$ is flat over $R$, for example over a field, the orbit map is flat
and the preimage of $X\_w$ in $\mathrm{GL}\_n$ is the closure of $BwB$. The
library also proves the Bruhat decomposition of invertible matrices over a
field, and that a separated morphism over an algebraically closed field, with
source locally of finite type, that is injective on closed points is
universally injective. Its combinatorial part treats permutations: length as
the number of inversions, adjacent transpositions and reduced words, the strong
Bruhat order defined by rank matrices, its grading by length, its covers by
transpositions and the subword property, covers crossing a cut and two-box
column steps; and divided differences on the polynomial ring in $n$ variables,
with their braid and commutation relations.

| Declaration | Result |
| --- | --- |
| `FlagVarieties.FlagScheme`, `FlagVarieties.FlagScheme.pointEquiv` | The flag scheme over $\mathrm{Spec}\\,R$, whose $A$-points are the complete flags of $A^n$ with finite projective quotients |
| `FlagVarieties.FlagScheme.classify`, `FlagVarieties.Foundations.QuotientCharts.globalQuotientFlagUniversal_existsUnique` | Every complete flag of locally free quotients of $\mathcal{O}\_X^n$ is pulled back from the universal flag along a unique morphism $X\to\mathrm{Fl}\_n$ |
| `FlagVarieties.FlagScheme.isProper_toSpec` | $\mathrm{Fl}\_n$ is proper over $\mathrm{Spec}\\,R$ |
| `FlagVarieties.Foundations.QuotientCharts.selectedChartScheme`, `FlagVarieties.Foundations.QuotientCharts.globalLocallyFreeQuotientMorphism_unique` | The Grassmannian of locally free quotients of rank $d$ of $\mathcal{O}^n$, and the uniqueness of its classifying morphisms |
| `FlagVarieties.exists_mem_bigCell`, `FlagVarieties.bigCellTrivialization` | The big cells cover $\mathrm{Fl}\_n$, and the preimage of each in $\mathrm{GL}\_n$ is its product with $B$ |
| `FlagVarieties.schubertVariety`, `FlagVarieties.schubertBoundary` | $X\_w$, the closure of $BwB/B$, and its boundary |
| `FlagVarieties.flat_orbitMap`, `FlagVarieties.preimageIdeal_schubertVariety` | If the coordinate ring of $B$ is flat over $R$, the orbit map is flat and the preimage of $X\_w$ in $\mathrm{GL}\_n$ is the closure of $BwB$ |
| `FlagVarieties.Foundations.TypeA.exists_upper_perm_upper_of_det_ne_zero` | Every invertible matrix is a product of an upper triangular, a permutation and an upper triangular matrix |
| `Schubert.FinPermutation.StrongBruhatLE`, `Schubert.FinPermutation.length_le_of_strongBruhatLE` | The strong Bruhat order of permutations, compatible with length |
| `Schubert.FinPermutation.exists_reduced_adjacent_subword` | The subword property: every $u\le w$ has a reduced word that is a subword of a given reduced word of $w$ |

### The Permutations library

[SchubertCounting/Permutations/](SchubertCounting/Permutations) (namespaces
`FinitaryPerm`, `Schubert` and `SchubertIntersections`, 49 files) develops
finitary permutations, those generated by transpositions, and in particular the
permutations of the positive integers fixing all but finitely many points, into
which every symmetric group $S\_n$ embeds: one-line notation, longest elements
and lengths relative to them, inversion length, reduced words in adjacent
transpositions, their exchange property and the lexicographically least reduced
word, Matsumoto's theorem on the evaluation of reduced words in a monoid,
descents, records and the numbers of non-records in suffixes, the criterion for
a transposition to raise the length by one, the change in the number of cycles
under multiplication by a transposition, and the weighted identity for chains
of two covers behind the two-box column Pieri rule.

| Declaration | Result |
| --- | --- |
| `FinitaryPerm`, `FinitaryPerm.finiteEquiv` | Finitary permutations, and $S\_n$ as the finitary permutations of the positive integers fixing every $j\gt n$ |
| `FinitaryPerm.length`, `FinitaryPerm.length_ofFinite` | Length as the number of inversions, which agrees with the length in $S\_n$ |
| `FinitaryPerm.exists_reducedWordIn` | A permutation fixing every $j\gt n$ has a reduced word in $s\_1,\ldots,s\_{n-1}$ |
| `FinitaryPerm.length_eq_longest_iff`, `FinitaryPerm.length_inv_mul_longest` | $w\_0$ is the unique permutation of maximal length in $S\_n$, and $\ell(w^{-1}w\_0)+\ell(w)=\ell(w\_0)$ |
| `FinitaryPerm.reducedWord_eval_eq` | Matsumoto's theorem: an assignment of the $s\_i$ to a monoid satisfying the braid and commutation relations takes the same value on all reduced words of a permutation |
| `FinitaryPerm.length_exchange_cover_iff` | For $q\lt r$, $\ell(wt\_{qr})=\ell(w)+1$ if and only if $w(q)\lt w(r)$ and no position between $q$ and $r$ has a value between $w(q)$ and $w(r)$ |
| `SchubertIntersections.cycleCount_swap_join`, `SchubertIntersections.cycleCount_swap_split` | Multiplying by $(x\\,y)$ lowers the number of cycles by one if $x$ and $y$ lie in different cycles, and raises it by one if they are distinct and lie in the same cycle |
| `Schubert.FinPermutation.twoCoverWeight_sum` | The weighted count of chains of two covers from $u$ to $w$ is $2$ if $w$ is a two-box column step from $u$, and $0$ otherwise |

### The SchubertPolynomials library

[SchubertCounting/SchubertPolynomials/](SchubertCounting/SchubertPolynomials)
(namespace `SchubertPolynomial`, 65 files) develops divided differences on
polynomials in the variables $x\_1,x\_2,\ldots$ over a commutative ring, with the
nil-Coxeter relations and the operators $\partial\_w$ of finitary permutations,
independent of the reduced word, and the Schubert polynomials $\mathfrak S\_w$ of
finitary permutations, defined by divided differences of a staircase monomial:
their stability, their divided differences, their homogeneity of degree
$\ell(w)$, and the fact that they form a basis of the polynomial ring. In $n$
variables, the Schubert polynomials of $S\_n$ form a basis of the span of the
monomials $x^a$ with $a\_i\le n-i$, Artin's basis, and their classes form a basis
of the coinvariant algebra, the quotient of $R\[x\_1,\ldots,x\_n\]$ by the ideal
generated by the symmetric polynomials without constant term. The library
studies the structure constants $c^w\_{u,v}$ of products of Schubert
polynomials: Monk's rule, the two-box column Pieri rule and the products of
column factors at separated cuts, Macdonald's block-sum formula and the
products at spaced cuts, and the uniqueness of families of coefficients
compatible with multiplication by the classes of $x\_1+\cdots+x\_i$.

| Declaration | Result |
| --- | --- |
| `SchubertPolynomial.schubert`, `SchubertPolynomial.divided_schubert` | $\mathfrak S\_w=\partial\_{w^{-1}w\_0}x^\delta$, and $\partial\_i\mathfrak S\_w$ is $\mathfrak S\_{ws\_i}$ at a descent and $0$ otherwise |
| `SchubertPolynomial.schubert_isHomogeneous` | $\mathfrak S\_w$ is homogeneous of degree $\ell(w)$ |
| `SchubertPolynomial.schubertBasis` | The Schubert polynomials form a basis of $R\[x\_1,x\_2,\ldots\]$ over every commutative ring $R$ |
| `SchubertPolynomial.finiteSchubertBasis`, `SchubertPolynomial.coinvariantSchubertBasis` | For $w\in S\_n$, the $\mathfrak S\_w$ form a basis of the span of the $x^a$ with $a\_i\le n-i$, and their classes a basis of the coinvariant algebra |
| `SchubertPolynomial.structureCoefficients`, `SchubertPolynomial.structureConst` | The coefficients of $\mathfrak S\_u\mathfrak S\_v$ in the Schubert basis, and the integer structure constants $c^w\_{u,v}$ |
| `SchubertPolynomial.structureConst_simple` | Monk's rule: $\mathfrak S\_{s\_i}\mathfrak S\_u$ is the sum of $\mathfrak S\_{ut\_{qr}}$ over $q\le i\lt r$ with $\ell(ut\_{qr})=\ell(u)+1$ |
| `SchubertPolynomial.structureConst_column` | The two-box column Pieri rule: $c^w\_{u,\\,s\_{k-1}s\_k}$ is $1$ for a two-box column step and $0$ otherwise |
| `SchubertPolynomial.structureConst_separated_columns` | For cuts at mutual distance at least $3$, the coefficient of a product of column factors is the number of sequences of two-box column steps |
| `SchubertPolynomial.schubert_mul_of_disjoint_intervals` | Macdonald's block-sum formula: $\mathfrak S\_{uv}=\mathfrak S\_u\mathfrak S\_v$ when $u$ fixes every $j\gt m$ and $v$ fixes every $j\le m$ |

### The AnalyticNullSets library

[SchubertCounting/AnalyticNullSets/](SchubertCounting/AnalyticNullSets)
(namespace `AnalyticNullSets`, 2 files) proves that a map from fewer real or
complex coordinates to more, differentiable over $\mathbb{R}$ on a set, maps
that set to a Lebesgue null set: extended by dummy coordinates to a map between
spaces of equal dimension, it has a singular derivative, and the easy case of
Sard's theorem applies. In particular, a polynomial map from $\mathbb{C}^m$ to
$\mathbb{C}^N$ with $m\lt N$ has a null image.

| Declaration | Result |
| --- | --- |
| `AnalyticNullSets.volume_image_of_card_lt` | A map from fewer real or complex coordinates, differentiable over $\mathbb{R}$, has a null image |
| `AnalyticNullSets.volume_image_of_complex_card_lt` | The same for complex differentiable maps |
| `AnalyticNullSets.volume_polynomial_image_of_card_lt` | A polynomial map $\mathbb{C}^m\to\mathbb{C}^N$ with $m\lt N$ maps every set to a null set |

### The PolynomialSystems library

[SchubertCounting/PolynomialSystems/](SchubertCounting/PolynomialSystems)
(namespace `PolynomialSystems`, 4 files) studies square systems of real or
complex polynomial equations at their simple roots, the common zeros with
invertible Jacobian matrix: the formal Jacobian is the strict derivative of the
evaluation map, so it gives a linear isomorphism at a simple root. It also
proves that the nonzero locus of a nonzero complex polynomial in any number of
variables is path connected and dense, by restriction to complex lines.

| Declaration | Result |
| --- | --- |
| `PolynomialSystems.IsSimpleRoot`, `PolynomialSystems.systemJacobian` | Simple roots: common zeros with invertible Jacobian |
| `PolynomialSystems.system_hasStrictFDerivAt` | The formal Jacobian is the strict derivative of the evaluation map |
| `PolynomialSystems.IsSimpleRoot.derivativeEquiv` | At a simple root the derivative is a continuous linear isomorphism |
| `PolynomialSystems.isPathConnected_nonzeroLocus` | The nonzero locus of a nonzero complex polynomial is path connected |
| `PolynomialSystems.dense_nonzeroLocus` | The nonzero locus of a nonzero complex polynomial is dense |

### The SchubertIntersections library

[SchubertCounting/SchubertIntersections/](SchubertCounting/SchubertIntersections)
(namespace `SchubertIntersections`, 178 files) develops intersections of
translated Schubert varieties in the complex flag variety: Schubert cells in
coordinates and the rank conditions satisfied by Schubert varieties, the
compact Hausdorff topology on complete flags given by unitary frames, unique up
to a diagonal unitary matrix, the incidence of three Schubert varieties with
pairs of invertible matrices and the properness of its projection to the pairs,
the exceptional locus of pairs as a null set inside the zero set of a nonzero
polynomial in the matrix entries, and the type $A$ Schubert structure constants
as generic intersection counts. For balanced lengths, generic translates meet
only in the open cells, transversally, in a number of points independent of the
translates, and the pairs at which this holds form a path-connected set. The
library proves that the coefficient with the identity is a Kronecker delta and
that the counts satisfy the convolution identity with covers crossing a cut,
through a pencil of Plücker sections, and deduces that they equal the structure
constants of Schubert polynomials.

| Declaration | Result |
| --- | --- |
| `SchubertIntersections.schubertCoefficient`, `SchubertIntersections.schubertCoefficient_spec` | $c^w\_{u,v}$, zero unless $\ell(w)=\ell(u)+\ell(v)$, and the generic count off the zero set of a nonzero polynomial |
| `SchubertIntersections.schubertCoefficient_eq_structureConst` | The intersection count equals the structure constant of Schubert polynomials |
| `SchubertIntersections.intersectionCount_spec` | For $n\ge2$, generic intersections are finite, in the open cells, and transverse |
| `SchubertIntersections.isProperMap_schubertIncidenceProjection` | The projection of the Schubert incidence to the pairs of matrices is proper |
| `SchubertIntersections.exists_exceptionalPolynomial`, `SchubertIntersections.volume_exceptionalParameterEntries` | The exceptional pairs lie in the zero set of a nonzero polynomial and form a null set |
| `SchubertIntersections.isPathConnected_goodParameters` | The non-exceptional pairs form a path-connected set |
| `SchubertIntersections.schubertCoefficient_identity` | $c^w\_{u,1}$ is $1$ if $u=w$ and $0$ otherwise |
| `SchubertIntersections.schubertCoefficient_cutConvolution` | $\sum\_y c^w\_{u,y}$ over covers $v\to y$ crossing a cut equals $\sum\_z c^z\_{u,v}$ over covers $z\to w$ crossing it |
| `SchubertIntersections.unitaryFlag_eq_iff`, `SchubertIntersections.completeFlagCompactSpace` | Two unitary frames give the same flag if and only if their ratio is diagonal, and the flag variety is compact |

### The CompactIncidence library

[SchubertCounting/CompactIncidence/](SchubertCounting/CompactIncidence)
(namespace `CompactIncidence`, 6 files) builds unitary matrices from disk
rotations: the insertion of a matrix into selected coordinates, which preserves
products, adjoints and unitarity, the rotations $\mathcal R(z)$ acting on two
adjacent coordinates and their ordered products along words, and the
invariance of the Frobenius norm under unitary multiplication. It defines the
compact incidence map, which sends radii, angles and two vectors of diagonal
phases to a pair of unitary matrices built from three such words, and the
canonical reduced words of $w\_0u$, $w\_0v$ and $w$ that it uses for a triple of
permutations.

| Declaration | Result |
| --- | --- |
| `CompactIncidence.blockEmbed`, `CompactIncidence.blockEmbed_mul`, `CompactIncidence.blockEmbed_mem_unitaryGroup` | A matrix on selected coordinates, extended by the identity, multiplicatively and preserving unitarity |
| `CompactIncidence.diskRotation`, `CompactIncidence.diskWord`, `CompactIncidence.diskWord_mem_unitaryGroup` | The rotation $\mathcal R(z)$ on two adjacent coordinates, and the unitary products of such rotations along a word |
| `CompactIncidence.frobenius_norm_unitary_mul` | $\lVert UA\rVert=\lVert A\rVert$ in the Frobenius norm for unitary $U$ |
| `CompactIncidence.incidenceMap`, `CompactIncidence.frameIncidence_mem_unitaryGroup` | The map to pairs $(\rho V\_1D\_2V\_2^\*,\rho V\_1D\_3V\_3^\*)$ of unitary matrices, with $V\_i$ words in polar coordinates and $D\_i$ diagonal phases |
| `CompactIncidence.schubertWords`, `CompactIncidence.schubertWords_size` | The reduced words of $w\_0u$, $w\_0v$ and $w$, with $n(n-1)$ letters in all when $\ell(w)=\ell(u)+\ell(v)$ |

### The SchubertHardness library

[SchubertCounting/SchubertHardness/](SchubertCounting/SchubertHardness)
(namespace `Sandwich`, 63 files) contains the hardness reduction of *A
Schubert Sandwich: #P-Hardness and Conditional Completeness* (Reuven Hodges
and Hanzhang Yin, 2026), [arXiv:2612.11453](https://arxiv.org/abs/2612.11453),
whose Lean formalization is the public repository
[rhodges-math/schubert-sandwich](https://github.com/rhodges-math/schubert-sandwich).
The function $\mathrm{Schubert}$ (`Sandwich.schubert`) returns the Schubert
structure constant $c^w\_{u,v}$ on the rank-prefixed code of a triple
$(u,v;w)$ and $0$ on every other string. A single-cycle Pieri input is a valid
code of a triple in which $v$ is a product of factors $s\_{k-1}s\_k$ whose
indices $k$ differ pairwise by at least three, and $u^{-1}w$ is a single cycle
of length $\ell(w)-\ell(u)+1$. Theorem 1.1 of that paper is proved here: given
$(F,1^s)$, where $F$ is a $3$-CNF formula and $s\ge1$, a single-cycle Pieri
input $\mathbf w=(u,v;w)$ with $c^w\_{u,v}\equiv\\#\mathrm{SAT}(F)\pmod{2^s}$
is constructed in deterministic polynomial time, and $\\#\mathrm{SAT}$ on
$3$-CNF formulas admits a polynomial-time metric reduction to
$\mathrm{Schubert}$ using a single exact query on a single-cycle Pieri input.
The proof turns the interval allocations of the `Permanents` library into
the chains counted by the two-box column Pieri rule for one coefficient. The
library also defines the inputs whose second permutation is a product of
simple reflections at pairwise nonadjacent cuts, and reads the canonical
reduced words of the three permutations of a valid input in polynomial time.

| Declaration | Result |
| --- | --- |
| `Sandwich.schubert`, `Sandwich.schubertCoefficient_inputCode` | $\mathrm{Schubert}$, and its value $c^w\_{u,v}$ on the code of $(u,v;w)$ |
| `Sandwich.SingleCyclePieriCode`, `Sandwich.IsSingleCyclePieri` | Single-cycle Pieri inputs |
| `Sandwich.NonadjacentSchubertCode`, `Sandwich.schubertNonadj` | Inputs whose second permutation is a product of simple reflections at nonadjacent cuts, and $\mathrm{Schubert}$ restricted to them |
| `Sandwich.pieriCoefficient_eq_count`, `Sandwich.pieriTripleCode_spec` | A single-cycle Pieri input whose coefficient is the number of allocations of $2S$ labeled interval jobs to $S$ sites, two at each site |
| `Sandwich.satPieriQuery_mem_FP`, `Sandwich.satPieriQuery_spec` | From $(F,1^s)$, in polynomial time, a single-cycle Pieri input with $c^w\_{u,v}\equiv\\#\mathrm{SAT}(F)\pmod{2^s}$ |
| `Sandwich.satCountingMetricReduction`, `Sandwich.satCountingMetricReduction_restricted` | The metric reduction from $\\#\mathrm{SAT}$ on $3$-CNF formulas to $\mathrm{Schubert}$, with its query on a single-cycle Pieri input |
| `Sandwich.canonicalReducedWord_query` | Entries of the canonical reduced word of a permutation by sorting queries |

### The BruhatIntervals library

[SchubertCounting/BruhatIntervals/](SchubertCounting/BruhatIntervals)
(namespace `BruhatIntervals`, 46 files) develops Coxeter systems, in the sense
of Mathlib, with a geometric realization by reflections on a real vector space:
the geometric representation, roots, positive roots and their bijection with
reflections, the sign of a root and the faithfulness of every realization,
inversion sets, and the action of alternating words on two simple roots;
subexpressions of words, their distinguished and positive forms, the subword
property and the descent recurrence for Bruhat comparisons, supports, reduced
words on two generators, parabolic decompositions and the Bruhat order on
minimal coset representatives; Demazure products of words and the binary
Demazure product, greedy reduced subwords, and the greatest element of a
standard parabolic subgroup below a given element; Bruhat intervals, which are
finite; the Bruhat graph with its root labels, the real span of the labels of
an interval and its algebraic dimension; and the symmetric group as a Coxeter
group, realized by consecutive coordinate differences, with its Bruhat order
by rank counts.

| Declaration | Result |
| --- | --- |
| `BruhatIntervals.Realization`, `BruhatIntervals.geometricRealization` | Realizations of a Coxeter system, and the geometric realization |
| `BruhatIntervals.Realization.root_sign`, `BruhatIntervals.Realization.action_injective` | Every root is positive or negative, and every realization is faithful |
| `BruhatIntervals.Realization.rootReflectionEquiv` | Positive roots correspond to reflections |
| `BruhatIntervals.subword_property`, `BruhatIntervals.subexpression_subword_property` | The subword property |
| `BruhatIntervals.positive_subexpression_unique` | Unique positive distinguished subexpressions (Marsh–Rietsch) |
| `BruhatIntervals.right_parabolic_decomposition` | Unique length-additive factorization $w=w^Jw\_J$ with $w\_J\in W\_J$ |
| `BruhatIntervals.demazureProduct`, `BruhatIntervals.bruhatLE_demazureProduct_iff`, `BruhatIntervals.demazureMul_spec` | Demazure products: the lower interval of the product of a word is the set of its subword products, and $u\star v$ is the greatest product $ab$ with $a\le u$, $b\le v$ |
| `BruhatIntervals.parabolicProjection_spec` | The greatest element of $\[e,w\]\cap W\_I$ |
| `BruhatIntervals.bruhatGraph`, `BruhatIntervals.edgeLabel`, `BruhatIntervals.labelSpan`, `BruhatIntervals.algebraicDim` | The Bruhat graph, its root labels, $\mathrm{AD}(u,v)$ and $\mathrm{ad}(u,v)$ |
| `BruhatIntervals.TypeA.permutation_bruhat_iff_ranks` | The Bruhat order of permutations by rank counts |

### The ReductiveGroups library

[SchubertCounting/ReductiveGroups/](SchubertCounting/ReductiveGroups)
(namespace `ReductiveGroups`, 492 files) develops reductive groups over a
field, given by their coordinate Hopf algebras with a Borel subgroup and a
split maximal torus: rational points and their Zariski topology; tori and their
characters, diagonalizable groups, centralizers and normalizers of tori,
solvable and unipotent subgroups and their triangularization, additive
one-parameter subgroups, root subgroups and their additive parameters, the
opposite unipotent subgroup, the adjoint representation and the tangent Lie
algebra; the quotient of the Lie algebra by its center, with its nondegenerate
Killing form, its Cartan subalgebra and the root system of $G$ relative to $T$,
the base determined by $B$, Chevalley systems and the homomorphisms from
$\mathfrak{sl}\_2$ attached to simple roots; the Weyl group of a root system as
a Coxeter group on the simple reflections, with the exchange and word
properties, inversion sets and lengths, the longest element, the Bruhat order
by subwords, standard parabolic subgroups, parabolic decompositions and their
longest elements, and supports of positive roots; Bruhat systems, which give
the multiplication rule, the disjointness and the closure relations of Bruhat
double cosets, with the Bruhat system of every reductive group; and the general
linear group, reductive over every field, with its diagonal torus, its upper
triangular Borel subgroup and the symmetric group as its Weyl group.

| Declaration | Result |
| --- | --- |
| `ReductiveGroups.ReductiveGroupData` | A reductive group with a Borel subgroup and a split maximal torus |
| `ReductiveGroups.ReductiveGroupData.rootSystem`, `ReductiveGroups.ReductiveGroupData.rootBase` | The root system of $(G,T)$ and the base determined by $B$ |
| `ReductiveGroups.ReductiveGroupData.tangent_eq_torus_sup_roots`, `ReductiveGroups.ReductiveGroupData.rootWeightSpace_finrank` | $\mathfrak{g}$ is spanned by $\mathfrak{t}$ and the root spaces, each of dimension one |
| `ReductiveGroups.ReductiveGroupData.existsUnique_rootParameter` | Each vector of a root space is the differential of a unique homomorphism $\mathbb{G}\_a\to G$ |
| `ReductiveGroups.ReductiveGroupData.exists_chevalleySystem` | Chevalley systems |
| `ReductiveGroups.weylCoxeterSystem`, `ReductiveGroups.weylCoxeterPresentationEquiv` | The Weyl group has the Coxeter presentation on its simple reflections |
| `ReductiveGroups.weylCoxeterSystem_word_property` | Two reduced words of the same element are joined by braid moves |
| `ReductiveGroups.rootInversionCount_longest`, `ReductiveGroups.bruhat_longest_mul_iff` | $w\_0$ inverts every positive root, and $w\_0u\le w\_0v$ iff $v\le u$ |
| `ReductiveGroups.IsBruhatSystem.doubleCoset_mul`, `ReductiveGroups.IsBruhatSystem.eq_of_doubleCoset_inter`, `ReductiveGroups.reductive_isBruhatSystem` | $BwB\cdot Bs\_iB\subseteq Bws\_iB\cup BwB$ and disjointness of double cosets, for every reductive group |
| `ReductiveGroups.GLn.groupData`, `ReductiveGroups.GLn.permutationWeylEquiv` | $\mathrm{GL}\_n$ with its diagonal torus and upper triangular Borel subgroup, and $W\cong S\_n$ |

### The GroupActions library

[SchubertCounting/GroupActions/](SchubertCounting/GroupActions) (namespaces
`GroupActions` and `SchubertGeometry`, 156 files) develops varieties over a
field, as reduced separated schemes of finite type, with their rational points,
dimensions and function fields: the dimension as the transcendence degree of
the function field, dimensions of products, of images of dominant morphisms and
of their generic fibres, constructible sets and closed points, tangent spaces,
differentials and smooth and étale morphisms, and projective space as a proper
scheme; actions of group varieties on varieties: orbits, which are locally
closed, orbit varieties and the smoothness of orbit maps in characteristic
zero, and stabilizers as closed subvarieties; and, over an algebraically closed
field of characteristic zero, the variety of a reductive group, which is
integral, with its torus, Borel, opposite Borel, opposite unipotent and root
subgroups, the big cell and the cover of $G$ by its translates, the generation
of $G$ by the opposite unipotent subgroup and $B$, and the Bruhat decomposition
of the points of $G$ with the closures of its double cosets. It also defines
the moment map of a projective complex torus representation, with values in
the weight polytope.

| Declaration | Result |
| --- | --- |
| `GroupActions.Variety` | Varieties over a field |
| `GroupActions.Variety.natDim_functionField` | $\dim X$ is the transcendence degree of $K(X)$ |
| `GroupActions.Variety.productVariety_dim`, `GroupActions.Variety.exists_open_dim_add_of_affine` | $\dim(X\times Y)=\dim X+\dim Y$, and the fibre dimension of a dominant morphism over a dense open subset |
| `GroupActions.orbit_locallyClosed`, `GroupActions.orbitProjection_smooth` | Orbits are locally closed, and orbit maps of irreducible groups are smooth in characteristic zero |
| `GroupActions.stabilizerVariety`, `GroupActions.stabilizerPointsEquiv` | The stabilizer as a closed subvariety, with the stabilizer subgroup as its points |
| `GroupActions.reductiveVariety`, `GroupActions.reductiveVarietyIntegral` | The variety of a reductive group, which is integral |
| `SchubertGeometry.bigCellMorphism_isOpen`, `SchubertGeometry.bigCellCover` | $U^-\times B\to G$ is an open immersion, and its translates cover $G$ |
| `SchubertGeometry.bruhatDecomposition`, `SchubertGeometry.bruhatDecomposition_unique` | Each point of $G$ lies in exactly one double coset $BwB$ |
| `SchubertGeometry.bruhat_doubleCoset_closure` | $\overline{BwB}=\bigcup\_{v\le w}BvB$ |
| `GroupActions.momentMap`, `GroupActions.momentMap_mem_weightPolytope` | The moment map, with values in the weight polytope |

### The SchubertGeometry library

[SchubertCounting/SchubertGeometry/](SchubertCounting/SchubertGeometry)
(namespace `SchubertGeometry`, 131 files) develops the flag variety of a
reductive group over an algebraically closed field of characteristic zero:
$G/B$ as a scheme glued from translates of the opposite unipotent chart, a
separated integral variety whose rational points are the cosets of $B$, with
the action of $G$ and with $B$ as the stabilizer of the base flag; Schubert
cells, identified with their inversion-root subgroups and of dimension
$\ell(w)$, the Schubert decomposition, and Schubert varieties, which are
integral, with the cells below $w$ as their points; opposite Schubert cells and
varieties and the opposite decomposition; Richardson varieties and their open
strata, with their nonemptiness, integrality, density of the open stratum and
dimension; Deodhar components of open Richardson strata, indexed by the
distinguished subexpressions of a reduced word, with their parameter varieties
and the dimensions of the positive ones; and the flags of $\mathrm{GL}\_n$ as
complete flags of column spans of invertible matrices, with the upper
triangular matrices as stabilizers.

| Declaration | Result |
| --- | --- |
| `SchubertGeometry.flagVariety`, `SchubertGeometry.flagVarietyIntegral`, `SchubertGeometry.flagVarietyPointsEquiv` | The flag variety, integral, with $G/B$ as its rational points |
| `SchubertGeometry.flagVarietyAction`, `SchubertGeometry.borelStabilizerIso` | The action of $G$, and $B$ as the stabilizer of the base flag |
| `SchubertGeometry.schubertCells_cover`, `SchubertGeometry.schubertCells_disjoint` | Every point lies in exactly one Schubert cell |
| `SchubertGeometry.schubertCellIso`, `SchubertGeometry.schubertCell_dim` | $X^\circ\_w$ is isomorphic to its inversion-root subgroup, of dimension $\ell(w)$ |
| `SchubertGeometry.schubertVarietyIntegral`, `SchubertGeometry.schubertVariety_points_cells` | $X\_w$ is integral, and its rational points are $\bigcup\_{v\le w}X^\circ\_v$ |
| `SchubertGeometry.oppositeSchubertCells_cover`, `SchubertGeometry.oppositeSchubertCells_disjoint` | Every point lies in exactly one opposite Schubert cell |
| `SchubertGeometry.richardsonVariety_nonempty_iff`, `SchubertGeometry.richardsonVariety_integral`, `SchubertGeometry.richardsonVariety_dim` | $\mathcal{R}\_{v,w}$ is nonempty iff $v\le w$, and then integral of dimension $\ell(w)-\ell(v)$ |
| `SchubertGeometry.richardsonCellToVariety_dominant` | The open Richardson stratum is dense |
| `SchubertGeometry.deodharRichardson_cover`, `SchubertGeometry.positiveParameters_dim` | The Deodhar components of a reduced word cover $\mathcal{R}^\circ\_{v,w}$, and a positive subexpression of a word of length $n$ with product $v$ has parameters of dimension $n-\ell(v)$ |
| `SchubertGeometry.MatrixFlags.glFlagEquiv`, `SchubertGeometry.MatrixFlags.matrixFlag_eq_iff_upperTriangular` | The flags of $\mathrm{GL}\_n$ are the complete flags, and $A$, $B$ give the same flag iff $A^{-1}B$ is upper triangular |

### The Ellipsoid library

[SchubertCounting/Ellipsoid/](SchubertCounting/Ellipsoid) (namespace
`Ellipsoid`, 40 files) develops the ellipsoid method of Grötschel, Lovász and
Schrijver for maximizing an integer objective over a bounded rational
polyhedron $P=\lbrace x\mid Cx\le b\rbrace$ with nonempty interior, given by a
separation oracle: ellipsoids of positive semidefinite forms, the central-cut
step and its determinant, rounded steps, the determinant bound for ellipsoids
containing a simplex, the bound $(dmU^2)^d$ on the numerators and denominators
of vertices, the Krein–Milman theorem for bounded rational polyhedra, large
simplices at every vertex, a unique optimal vertex by lexicographic
perturbation of the objective, and the exact recovery of the optimal vertex
from a nearly optimal point by continued-fraction convergents, computed by the
Euclidean algorithm. The method is run on dyadic states with integer
arithmetic and an integer separation oracle, and this integer algorithm
returns an optimal vertex exactly. With division, comparison and integer
square roots on words, the run on strings is polynomial-time whenever the
instance and the oracle are, and it stores the last state of the integer run
when the oracle answers correctly.

| Declaration | Result |
| --- | --- |
| `Ellipsoid.mem_cut`, `Ellipsoid.det_cutMatrix`, `Ellipsoid.cutFactor_le_exp` | The central cut: the half-ellipsoid lies in $E(A',a')$, with $\det A'=\left(\frac{d^2}{d^2-1}\right)^d\frac{d-1}{d+1}\det A\le e^{-1/(d+1)}\det A$ |
| `Ellipsoid.sq_det_le` | An ellipsoid $E(A,a)$ containing $v\_0$ and $v\_0+m\_j$ for the columns $m\_j$ of $M$ has $(\det M)^2\le(4d)^d\det A$ |
| `Ellipsoid.isSmall_of_extreme`, `Ellipsoid.convexHull_extremePoints` | Vertices are points $N/D$ with $0\lt D\le H$ and $\lvert N\_j\rvert\le H$ for $H=(dmU^2)^d$; Krein–Milman for bounded rational polyhedra |
| `Ellipsoid.exists_unique_lex_max` | The perturbed objective $T^dc\_j+T^j$, $T=2H^2+1$, has a unique maximizing vertex, which maximizes $c$ |
| `Ellipsoid.recover`, `Ellipsoid.convergent_eq_euRun` | A point within $1/(2H^2)$ of a vertex gives each coordinate as its closest convergent with denominator at most $H$; convergents by the Euclidean algorithm |
| `Ellipsoid.exact_optimum` | A long rounded run reaches a nearly optimal centre, from which the optimal vertex is recovered |
| `Ellipsoid.dyOpt_spec` | The integer ellipsoid method returns the numerators and denominators of an optimal vertex |
| `Ellipsoid.EllData.PolyTime.ellOpt`, `Ellipsoid.EllData.run_eq` | The algorithm on strings is polynomial-time, and its run stores the last state of the integer run |
| `Ellipsoid.sqrtW_eq`, `Ellipsoid.WordFn.sqrtW` | Integer square roots $\lfloor\sqrt n\rfloor$ of words in polynomial time |

### The FPLinearAlgebra library

[SchubertCounting/FPLinearAlgebra/](SchubertCounting/FPLinearAlgebra)
(namespace `FPLinearAlgebra`, 21 files) develops Gauss–Jordan elimination over
an arbitrary field, for matrices read on an $m\times n$ rectangle: the reduced
echelon form it produces, the rank as its number of pivots, a kernel basis from
its free columns, and the solution of a linear system through the augmented
matrix. It introduces fields with polynomial-time codes, families of fields
indexed by the input whose elements are strings of one width, with
polynomial-time subtraction, multiplication, inversion and zero test, and runs
the elimination on codes in polynomial time, computing the rank, a kernel
basis, and a solution or its absence. The coded fields include the prime
fields $\mathbb F\_p$, with unary representatives, and the simple extensions
$K\[X\]/(q)$ of any coded field $K$ by an irreducible monic $q$, whose inverses
are found by solving a linear system over $K$, so that towers of finite fields
are coded fields. String arithmetic on coordinates is also given for the fields
$\mathbb F\_p\[X\]/(q)$.

| Declaration | Result |
| --- | --- |
| `FPLinearAlgebra.echInv_gjRun`, `FPLinearAlgebra.rank_toMat_eq` | Gauss–Jordan elimination ends in reduced echelon form, and the rank is its number of pivots |
| `FPLinearAlgebra.rowsKill_kerMat`, `FPLinearAlgebra.eq_sum_kerMat` | The kernel vectors of the free columns span the solutions of $Mx=0$ |
| `FPLinearAlgebra.solves_solveVec`, `FPLinearAlgebra.not_solves` | $Ax=y$ is solvable exactly when the last column of $\[A\mid y\]$ is free, and then a solution is read off |
| `FPLinearAlgebra.FieldCode` | Fields with codes of polynomial width and polynomial-time arithmetic |
| `FPLinearAlgebra.FieldCode.gjRunS_matEnc`, `FPLinearAlgebra.FieldCode.gjRunS_FP` | Gauss–Jordan elimination on codes, in polynomial time |
| `FPLinearAlgebra.FieldCode.rankS_matEnc`, `FPLinearAlgebra.FieldCode.kerS_matEnc`, `FPLinearAlgebra.FieldCode.solveS_enc` | The rank, a kernel basis and the solution of a system on codes |
| `FPLinearAlgebra.FieldCode.rankS_unary`, `FPLinearAlgebra.FieldCode.kerS_FP`, `FPLinearAlgebra.FieldCode.solveS_FP` | The same computations in polynomial time |
| `FPLinearAlgebra.zmodCode`, `FPLinearAlgebra.FieldCode.extCodeOver` | The codes of $\mathbb F\_p$, and of $K\[X\]/(q)$ for $q$ irreducible over a coded field $K$ |

### The FPPolynomials library

[SchubertCounting/FPPolynomials/](SchubertCounting/FPPolynomials) (namespace
`FPPolynomials`, 14 files) develops polynomial arithmetic over a field with
polynomial-time codes. A polynomial is written by the codes of its first $N$
coefficients, and sums, scalar multiples, shifts, truncated products, the
degree and the leading coefficient, long division, the greatest common
divisor by Euclid's algorithm and its monic form, the extended Euclidean
algorithm with its Bezout coefficients, and powers $b^e$ modulo a polynomial
by repeated squaring, with $e$ written in binary, are computed on codes in
polynomial time. The library also computes the determinant of a square matrix
by Gauss–Jordan elimination, as the product of the pivots with their signs,
on codes in polynomial time, and each coefficient of the inverse of a power
series from the lower ones.

| Declaration | Result |
| --- | --- |
| `FPPolynomials.polyEnc`, `FPPolynomials.mulP_poly`, `FPPolynomials.mulP_FP` | Codes of polynomials on $N$ coefficients, and truncated products in polynomial time |
| `FPPolynomials.divRunS_poly`, `FPPolynomials.divRunS_FP` | Quotient and remainder on codes, in polynomial time |
| `FPPolynomials.gcdMonic_poly`, `FPPolynomials.gcdS_FP` | The monic greatest common divisor by Euclid's algorithm on codes, in polynomial time |
| `FPPolynomials.xRun_spec`, `FPPolynomials.xgcdRunS_eq`, `FPPolynomials.xgcdRunS_FP` | The extended Euclidean algorithm, $\gcd(f,g)=sf+tg$ with $\deg s,\deg t\lt N$, on codes in polynomial time |
| `FPPolynomials.powModS_poly`, `FPPolynomials.powModS_FP` | $b^e\bmod q$ by repeated squaring on codes, in polynomial time |
| `FPPolynomials.det_eq_detRun`, `FPPolynomials.detRunS_matEnc`, `FPPolynomials.detRunS_FP` | The determinant as the product of the signed pivots of Gauss–Jordan elimination, or $0$, on codes in polynomial time |

### The FPFields library

[SchubertCounting/FPFields/](SchubertCounting/FPFields) (namespace
`FPFields`, 40 files) constructs finite fields and computes in them in
polynomial time. A finite field of degree $N$ over $\mathbb F\_p$ is given by
the structure constants of a basis $b\_0=1,b\_1,\ldots,b\_{N-1}$ over
$\mathbb F\_p$ and its elements by their coordinates; products, inverses and
the iterated Frobenius $x\mapsto x^{p^k}$ are computed on coordinates. The
library constructs monic irreducible polynomials of every prime degree $l$
over such a field: for $l=p$ the Artin–Schreier polynomial $X^p-X-c$ with $c$
of nonzero trace, and for $l\ne p$ a primitive $l$-th root of unity from an
irreducible factor of $1+X+\cdots+X^{l-1}$, an irreducible Kummer binomial
$X^l-c$, and the minimal polynomial of an element of degree $l$ fixed by a
power of the Frobenius, read from a linear dependence of its powers.
Irreducible factors of squarefree polynomials are found by Berlekamp's
method, from the fixed space of the $p$-th power map on $K\[X\]/(f)$, computed
as a kernel over $\mathbb F\_p$. From these it builds in polynomial time the
extension of any prescribed degree by its prime factors, with a relative
basis, the Frobenius over the base, of order the degree, and the transfer of
coordinates between the levels of the tower, and working fields of
cardinality above a given bound by successive quadratic extensions, with
distinct trial scalars indexed by their base $p$ digits.

| Declaration | Result |
| --- | --- |
| `FPFields.ValidTab`, `FPFields.robCode` | Finite fields given by the structure constants of a basis over $\mathbb F\_p$, as fields with polynomial-time codes |
| `FPFields.tfrob_enc`, `FPFields.tfrob_FP` | The iterated Frobenius $x\mapsto x^{p^k}$ on coordinates, in polynomial time |
| `FPFields.asPoly_irreducible`, `FPFields.asPolyS_spec` | Artin–Schreier: $X^p-X-c$ is irreducible when the trace of $c$ is nonzero, and such a polynomial is computed |
| `FPFields.irreducible_binom_of_frobenius`, `FPFields.kummerPolyS_spec` | Kummer: $X^l-c$ without a root is irreducible over a field with a primitive $l$-th root of unity; a monic irreducible polynomial of prime degree $l\ne p$ is computed |
| `FPFields.exists_proper_gcd`, `FPFields.facRun_spec` | Berlekamp's splitting by an element fixed by the $p$-th power map, and a monic irreducible factor of a squarefree polynomial on codes |
| `FPFields.primeExtPolyS_spec`, `FPFields.adjoinTable_valid` | A monic irreducible polynomial of any prime degree, and the structure constants of its quotient field |
| `FPFields.towerTable_valid`, `FPFields.towerTable_FP`, `FPFields.towerExtension_with_basis` | The extension of degree $H$ in polynomial time, with a relative basis, a Frobenius of order $H$ and the coordinate transfers |
| `FPFields.workTable_valid`, `FPFields.lt_workCard`, `FPFields.trialElt_inj` | Working fields of cardinality above a given bound, and distinct trial scalars in them |

### The SeriesFields library

[SchubertCounting/SeriesFields/](SchubertCounting/SeriesFields) (namespace
`SeriesFields`, 16 files) develops the field $\mathbb{F}$ of iterated Puiseux
series over $\mathbb{C}$. For a field $k$ the Puiseux field
$\bigcup\_{a\ge1}k((t^{1/a}))$ is realized inside the Hahn series, and it is
algebraically closed when $k$ is algebraically closed of characteristic zero
(the Newton–Puiseux theorem), by Hensel lifting of square polynomial systems
and of coprime factorizations over power series rings. Adjoining
$s\_b,\dots,s\_1$ in turn gives $\mathbb{F}$, which is algebraically closed, with
its valuation with values in $\mathbb{Q}^b$ ordered lexicographically, its
valuation ring, its residue map to $\mathbb{C}$ and its lowest terms. The
library proves the unique lifting of residue solutions of square systems with
invertible Jacobian to the valuation ring, defines the Euler derivations
$\partial\_i=s\_i\\,\partial/\partial s\_i$, and shows that elements with values
linearly independent over $\mathbb{Q}$ are algebraically independent over
$\mathbb{C}$, and that $\mathbb{F}$ is isomorphic to $\mathbb{C}$ over every
countable subfield.

| Declaration | Result |
| --- | --- |
| `SeriesFields.puiseux`, `SeriesFields.puiseux_isAlgClosed` | The Puiseux field, algebraically closed over an algebraically closed field of characteristic zero (Newton–Puiseux) |
| `SeriesFields.existsUnique_powerSeries_zero`, `SeriesFields.exists_monic_factors_lift` | Unique lifting of zeros with invertible Jacobian over $R\[\[X\]\]$, and lifting of coprime factorizations |
| `SeriesFields.IterPuiseux`, `SeriesFields.IterPuiseux.isAlgClosed` | The iterated Puiseux fields, algebraically closed |
| `SeriesFields.IterPuiseux.val`, `SeriesFields.IterPuiseux.mem_integers_iff` | The valuation $\nu$ with values in $\mathbb{Q}^n$, and the valuation ring as the elements of nonnegative value |
| `SeriesFields.IterPuiseux.residue`, `SeriesFields.IterPuiseux.existsUnique_lift` | The residue map, and unique lifting of residue solutions with invertible Jacobian |
| `SeriesFields.IterPuiseux.euler`, `SeriesFields.IterPuiseux.residue_euler_div` | The Euler derivations, and the residue of $\partial\_if/f$ is $(\nu f)\_i$ |
| `SeriesFields.IterPuiseux.algebraicIndependent_of_valVec` | Elements with values independent over $\mathbb{Q}$ are algebraically independent over $\mathbb{C}$ |
| `SeriesFields.IterPuiseux.mk_eq_continuum`, `SeriesFields.IterPuiseux.exists_ringEquiv_fix` | $\mathbb{F}$ has the cardinality of the continuum, and $\mathbb{F}\cong\mathbb{C}$ over a countable subfield |

### The TorusEquations library

[SchubertCounting/TorusEquations/](SchubertCounting/TorusEquations) (namespace
`TorusEquations`, 4 files) proves that a system of monomial equations $x^P=c$
on the torus $(K^\times)^d$, for an integer $d\times d$ matrix $P$ with
$\det P\ne0$ over an algebraically closed field of characteristic zero, has
exactly $\lvert\det P\rvert$ solutions. The proof uses the Smith normal form of
$P$: the column operations are monomial changes of torus coordinates, and the
diagonal system is solved by roots of unity. The library also writes the system
as binomial equations and computes their Jacobian at each solution.

| Declaration | Result |
| --- | --- |
| `TorusEquations.monomialMap`, `TorusEquations.monomialEquiv` | Monomial maps $x\mapsto x^P$, and the automorphisms of the torus given by invertible integer matrices |
| `TorusEquations.card_monomialMap_eq` | $x^P=c$ has exactly $\lvert\det P\rvert$ solutions in $(K^\times)^d$ |
| `TorusEquations.binomial`, `TorusEquations.eval_binomial_eq_zero_iff` | The binomials $x^{P^+\_i}-c\_ix^{P^-\_i}$, whose zeros on the torus are the solutions |
| `TorusEquations.jacobian_eq` | At a solution the Jacobian is $\mathrm{diag}(x^{P^+\_i})\\,P\\,\mathrm{diag}(x\_j^{-1})$ |

### The SkewFields library

[SchubertCounting/SkewFields/](SchubertCounting/SkewFields) (namespace
`SkewFields`, 92 files) develops linear algebra over the free skew field. It
proves that the Malcev–Neumann series $R((G))$ over a group with a two-sided
invariant total order form a division ring when $R$ is one, using Higman's
lemma for the geometric series; it develops power series in noncommuting
variables, the Magnus expansion of the free group $F$ and its injectivity, and
the order on $F$ at integer costs, by primary value and then in the Magnus
order, with a comparison computable from the word. The free skew field
$\mathbb{D}$ is the rational closure of $k$ and the letters in $k((F))$, and its
elements are the values of rational expressions. The library proves the affine
rank formula: the nullity of an affine pencil $B\_0+\sum\_iB\_iU\_i$ over $k((F))$,
or over the rational closure, is the largest $\dim L-\dim\sum\_jB\_jL$ over
subspaces $L$, also for coefficients in a division ring and with an outer
Laurent variable. It follows that whether a rational expression is defined or
vanishes does not depend on the order, which gives isomorphisms between the
rational closures for different costs, and that ranks are unchanged by
extending the constants. The library also treats right ranks over division
rings and Gaussian elimination by pivots; linear representations of the
coefficient functions of series and their Hankel ranks, with the bound for the
entries of the inverse of an affine matrix; full canonical representations,
their computation and their test, and the representations of products and
inverses; the fact that every series with a full canonical representation lies
in the rational closure; and successive free extensions of a division ring.

| Declaration | Result |
| --- | --- |
| `SkewFields.MNSeries`, `SkewFields.MNSeries.instDivisionRing` | Malcev–Neumann series $R((G))$, a division ring over a division ring $R$ |
| `SkewFields.magnus`, `SkewFields.magnus_injective` | The Magnus expansion $U\_i\mapsto1+\xi\_i$ is injective |
| `SkewFields.CostGroup`, `SkewFields.CostGroup.lt_iff`, `SkewFields.CostGroup.mul_lt_mul_left_of_lt`, `SkewFields.CostGroup.mul_lt_mul_right_of_lt` | The free group ordered by primary value and then in the Magnus order, a two-sided invariant order |
| `SkewFields.rationalClosure`, `SkewFields.FreeSkewField`, `SkewFields.mem_rationalClosure_iff` | The rational closure, $\mathbb{D}$, and its elements as values of rational expressions |
| `SkewFields.isGreatest_rightNullity_series`, `SkewFields.isGreatest_rightNullity_closure` | The affine rank formula over $k((F))$ and over the rational closure |
| `SkewFields.letterNullity_series` | The affine rank formula with coefficients in a division ring |
| `SkewFields.orderChange`, `SkewFields.rightNullity_map_orderChange`, `SkewFields.rightNullity_map_extendConst` | Rational closures for different costs are isomorphic, and ranks do not depend on the costs or the constants |
| `SkewFields.hankelRank_inv_le` | The entries of the inverse of an invertible $m\times m$ matrix $Q\_0+\sum\_\ell Q\_\ell\[\ell\]$ over the $2r$ letters $U\_i^{\pm1}$ have Hankel rank at most $(1+2r)m$ |
| `SkewFields.canonForm_isFullCanon`, `SkewFields.LinRep.wordCoeff_mul`, `SkewFields.LinRep.isFullCanon_invCanon` | Computation of full canonical representations, and the representations of products and inverses |
| `SkewFields.mem_rationalClosure_of_isFullCanon` | A series with a full canonical representation lies in the rational closure |

### The FreeField library

[SchubertCounting/FreeField/](SchubertCounting/FreeField) (namespace
`FreeField`, 3 files) constructs division rings of Hahn series with twisted
monomial coefficients. For units $B\_g$ of an algebra $R$ over a field $K$,
indexed by an ordered group, with $B\_0=1$ and $B\_gB\_h\in K\\,B\_{g+h}$, the Hahn
series whose coefficient at $g$ lies on the line $K\\,B\_g$ form a division
ring, whose inverses are built from the leading term and a geometric series.
For a primitive additive character $\chi$ of $\mathbb{Z}/d$, every
$d\times d$ matrix is a combination of the Weyl monomials $D^aS^b$ with
explicit Fourier coefficients, and it lifts into the division ring of twisted
Hahn series over $\mathbb{Z}\times\mathbb{Z}$ ordered lexicographically, which
acts on $d\times d$ matrices over the Hahn field. The files
`QuantumSeries.lean` and `QuantumMatrices.lean` are adapted from OpenAI's Lean
sources; see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

| Declaration | Result |
| --- | --- |
| `FreeField.QuantumSeries.coefficientRing`, `FreeField.QuantumSeries.divisionRing` | Hahn series with coefficients on the lines $K\\,B\_g$, a division ring |
| `FreeField.HahnGeometric.one_sub_self_mul_hsum_geometricPowers` | $(1-x)\sum\_nx^n=1$ for a series of positive order |
| `FreeField.QuantumMatrices.weyl_mul` | $D^aS^b\cdot D^cS^e=\chi(-cb)\\,D^{a+c}S^{b+e}$ |
| `FreeField.QuantumMatrices.fourier_reconstruction` | Every matrix is the sum of its Fourier coefficients times the Weyl monomials |
| `FreeField.QuantumLift.lift`, `FreeField.QuantumLift.lift_mem`, `FreeField.QuantumLift.representation` | The lift of a matrix into the twisted Hahn division ring, and its representation on matrices over the Hahn field |

Each of the twenty-five general libraries is at version 0.1.0. Each imports
only Mathlib and the packages it depends on (Lean core, Batteries, Aesop and
ImportGraph), Tau Ceti, the vendored complexitylib files and the libraries it
builds on. [LIBRARY_MANIFEST.json](LIBRARY_MANIFEST.json) records their
folders, their namespaces and the SHA-256 hash of every file.

### The paper

[SchubertCounting/Paper/](SchubertCounting/Paper) (namespace `Counting`, 2234
files) contains every result of the paper, as described above. Its files cover
the transversality of Schubert cells and the Marsh–Rietsch parametrization of
Section 2, with labels and consistent labels; the recovery of labels and the
counts of solutions of Section 3; the tensors of rank $N$, the three flags and
the ramification of Section 4; the transfer to generic matrices in
characteristic two of Section 5; the anchor pencils, the vector valuations and
the verifier of Section 6; the substitutions preserving invertibility and orders
of Section 7; and the computation of orders in polynomial time of Section 8.
The general geometric, algebraic and complexity-theoretic results that the
paper uses are proved in the libraries.

## Build and verify

Install [Lean and Lake through elan](https://lean-lang.org/install/) and
[Python 3](https://www.python.org/downloads/). Git must also be available.
The `lean-toolchain` file selects Lean 4.37.0 automatically, and
`lake-manifest.json` pins Mathlib, Tau Ceti and their public dependencies.

From the repository directory, run:

```text
lake exe cache get
python build.py --jobs 3
lake env lean SchubertCounting/Paper/Audit.lean
```

On Windows, `py -3` can replace `python`; a short project path is recommended.
The first setup requires internet access and space for Lean and Mathlib.
The first command downloads public dependency caches. The Python helper first
has Lake build the Tau Ceti modules used here and the vendored complexitylib
files, then recompiles all **4194 local Lean modules** in dependency
order, and exits with a nonzero status if a module fails. With
`--jobs 16 --parallel-kernel` the full build took about 24 minutes
on a 16-core machine; fewer jobs use less memory and take longer. The modules that check certificates by kernel evaluation
(`decide +kernel`) can need about 12 GB each, so by default the helper compiles
each of them alone, with no other module running. On a machine with enough
memory, `--parallel-kernel` compiles them like the other modules, `--jobs` at a
time:

```text
python build.py --jobs 3 --parallel-kernel
```

To resume an interrupted build, or to check that every module was compiled
from the current sources:

```text
python build.py --jobs 3 --resume
python build.py --check
```

A standard `lake build` target is also configured.

The audit prints the transitive axiom dependencies of every declaration listed
in [docs/STATEMENTS.md](docs/STATEMENTS.md), 837 declarations in all.
The expected axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

Recorded checks:

- [provenance/BUILD_CHECK.json](provenance/BUILD_CHECK.json)
- [provenance/ENDPOINT_AUDIT.txt](provenance/ENDPOINT_AUDIT.txt)

To check the distributed snapshot's hashes, the local import completeness and
the vendored files against their upstream hashes:

```text
python verify_bundle.py
```

`SHA256SUMS.json` describes this release snapshot. Intentional edits require
updating the hash inventory before that integrity check can pass again.

## Source layout

- `SchubertCounting/<Library>/`: the twenty-five general libraries described
  above, one folder each.
- `SchubertCounting/Paper/`: the paper. The main results are in
  `CountingWitnessMain.lean` (Theorem 1.1 and Corollary 1.2),
  `CountingSchubertTransverseComplete.lean` (Theorem 1.3),
  `CountingSchubertTransversePartialFinite.lean` (Corollary 1.4),
  `CountingWeightFormulaOmega.lean` (Theorem 1.5),
  `CountingTriangleLatticeTheorems.lean` (Theorem 4.5),
  `CountingProbePairRunBlocks.lean` (Theorem 6.12),
  `CountingVectorBlocksCorollary.lean` (Corollary 6.13) and
  `CountingAnchorPencilAdmissibility.lean` (Theorem 6.16). Supporting files are
  grouped by name: among them, those beginning with `CountingSchubertTransverse`
  serve Section 2.1, `CountingMarshRietsch` the Marsh–Rietsch parametrization
  (Construction 2.22 and Lemma 4.38), `CountingTriangleLattice` and
  `CountingSpan` Section 4, `CountingAnchorPencil`,
  `CountingAnchorBlock` and `CountingVectorBlocks` Section 6, and
  `CountingRectDiv` and `CountingUniSquare` Section 7, and `CountingProbePair`
  and `CountingBitStep` Section 8.
- `SchubertCounting/Paper/Main.lean`: imports every result of the paper.
- `SchubertCounting/Paper/Audit.lean`: the audit described above.
- `verify_labels.py`: the computational check of the two examples of the paper.
- `vendor/complexitylib/`: 228 vendored source files of complexitylib, with
  their upstream records (and the exact diffs of the four edited files) in
  `UPSTREAM_SOURCES.json`.
- `LIBRARY_MANIFEST.json`: the version, folders and file hashes of the general
  libraries.
- `docs/STATEMENTS.md`: the statements of the paper and their Lean
  counterparts.
- `provenance/`: source inventory and verification records.

## Attribution and licensing

This repository is licensed under the [Apache License 2.0](LICENSE).
Redistributions must retain the [NOTICE](NOTICE) file. If you use or adapt
this code, please cite this repository; citation metadata is in
[CITATION.cff](CITATION.cff).

The 228 files in [vendor/complexitylib/](vendor/complexitylib) are sources
of [complexitylib](https://github.com/SamuelSchlesinger/complexitylib), under
the **Apache License 2.0**, the license of this repository: 141 files from
commit d29dc5d8d97de36b7425ded7fd046931a4b6d9fb, and 87 files from commit
1d31cd7627ebca5290ae808c15ed74a49d227baa of its dev branch, which contains the
Cook–Levin theorem. 224 of them are unmodified. The other four carry
proof-only edits for Lean 4.37.0 and the Mathlib it pins, and each begins with
a notice saying so. Their upstream copyright notices are retained, the
upstream license is in
[vendor/complexitylib/LICENSE](vendor/complexitylib/LICENSE), and
[vendor/complexitylib/UPSTREAM_SOURCES.json](vendor/complexitylib/UPSTREAM_SOURCES.json)
records each file with its upstream commit and SHA-256 hash, and each edited
file with its hash and the exact diff from the upstream file.

The files
[QuantumSeries.lean](SchubertCounting/FreeField/QuantumSeries.lean) and
[QuantumMatrices.lean](SchubertCounting/FreeField/QuantumMatrices.lean) in
`SchubertCounting/FreeField/` are adapted from OpenAI's Lean proof of the
hitting-list theorem for rational formulas in
[openai/math](https://github.com/openai/math), under the **Apache License
2.0**, the license of this repository. The upstream license is in
[SchubertCounting/FreeField/LICENSE](SchubertCounting/FreeField/LICENSE), and
[SchubertCounting/FreeField/NOTICE.md](SchubertCounting/FreeField/NOTICE.md)
states the changes made to them.

The file
[GeneralLinearRawLaws.lean](SchubertCounting/FlagVarieties/Foundations/Schemes/GeneralLinearRawLaws.lean)
in `SchubertCounting/FlagVarieties/` is adapted from
`TauCeti/Algebra/AlgebraicGroup/GeneralLinear/Scheme.lean` of
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) at commit
48fe7a5f9ba49e3b1c11a72f54f665abc128b36a, under the **Apache License 2.0**, the
license of this repository: the raw-coordinate group laws of the general linear
group scheme, which later Tau Ceti commits no longer contain, moved into the
namespace `FlagVarieties.Foundations.GeneralLinearRaw` and ported to Lean
4.37.0. Its header states its source and the changes, and keeps the Tau Ceti
copyright notice.

Mathlib, Tau Ceti and their dependencies are downloaded by Lake at pinned
revisions and keep their own licenses; see
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

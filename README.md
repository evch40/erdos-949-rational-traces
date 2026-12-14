# Rational traces of sum-free sets at a singular continuum

**Evyavan Choudhary**  
Electrical Engineering, Georgia Institute of Technology · 14 December 2026

## Abstract

We characterize the finite patterns that recur in a counterexample to the avoidance assertion of [Erdős Problem 949](https://www.erdosproblems.com/949). Starting from ZFC with GCH, we construct a forcing extension with $\mathfrak c=\aleph_{\omega_1}$ and a symmetric sum-free set $S\subseteq\mathbb R$ admitting no continuum-sized avoiding set. A nonempty finite set $T$ has $\mathfrak c$ translates in $S$ if and only if $(P-P)\cap S=\varnothing$, where $P$ is the rational convex hull of $T$.

The criterion follows from a realization theorem for rationally convex semilinear traces. We derive the corresponding dyadic criterion for Neroli’s earlier construction and distinguish the two by the pattern $\lbrace 0,3t\rbrace$ with $t\in S$. A separate construction retains the rational criterion while meeting each coset of every finitely generated additive subgroup in only finitely many points.

The companion Lean proof gives a structural alternative for every sum-free set $S\subseteq\mathbb R$. If no continuum-sized set avoids $S$, there is a subfield $H\subseteq\mathbb R$ of size less than $\mathfrak c$ such that every coset of $H$ contains a direction $d$ for which $S\cap(-S)$ contains $\mathfrak c$ translates of the dyadic segment from $0$ to $d$.

[Paper (PDF, 27 pages)](paper/Rational-Traces.pdf) · [LaTeX source](paper/typeset.tex) · [Lean theorem](lean/Solution.lean#L2718) · [Reproduction](#reproduction)

## The problem

Let $S\subseteq\mathbb R$ be **sum-free**, meaning $S\cap(S+S)=\varnothing$. A set $A$ **avoids** $S$ if neither its elements nor the sums of two of its elements belong to $S$. Equal summands are allowed: in particular, $2a$ must miss $S$ for every $a\in A$.

[Erdős Problem 949](https://www.erdosproblems.com/949) asks whether every such $S$ admits an avoiding set of cardinality $\mathfrak c=2^{\aleph_0}$.

## Results of the paper

The [relative consistency argument](paper/Rational-Traces.pdf#page=27) recovers the independence of the avoidance question: if ZFC is consistent, both answers are consistent with ZFC. The following results describe the finite configurations in two particular counterexamples.

**[Trace realization (Theorem A)](paper/Rational-Traces.pdf#page=21).** Starting from ZFC with the generalized continuum hypothesis, the paper constructs a forcing extension with $\mathfrak c=\aleph_{\omega_1}$ and a symmetric sum-free set $S$ with no continuum-sized avoiding set. For a finite-dimensional rational subspace $W\subseteq\mathbb R$, the trace on a coset $x+W$ is $(S-x)\cap W$.

Every such trace is semilinear, meaning it is a finite union of regions defined by rational linear equalities and inequalities. For each $W$, the trace is rationally convex except on fewer than $\mathfrak c$ cosets. Conversely, every rationally convex semilinear set $C\subseteq W$ satisfying $(C-C)\cap S=\varnothing$ occurs as the trace on $\mathfrak c$ distinct cosets, with suitable representatives.

**[Finite patterns (Corollary B)](paper/Rational-Traces.pdf#page=23).** For this $S$, take any nonempty finite set $T\subseteq\mathbb R$ and let $P$ be its convex hull using rational coefficients. Then

```math
\bigl|\{x\in\mathbb R:x+T\subseteq S\}\bigr|=\mathfrak c
\quad\Longleftrightarrow\quad
(P-P)\cap S=\varnothing.
```

**[A separate bounded construction (Theorem D)](paper/Rational-Traces.pdf#page=25).** A second forcing retains the finite-pattern criterion and the failure of avoidance, while making each trace a finite union of rational polytopes. In this model $S$ meets every coset of every finitely generated additive subgroup in only finitely many points. This local finiteness property belongs to the second construction, which does not realize the unbounded traces of Theorem A.

## Comparison with prior work

[Ziyu Neroli’s earlier preprint](https://doi.org/10.5281/zenodo.25158089) gives a symmetric counterexample at the same continuum and the relative independence of the original question (Theorem 6.1 and Corollary 8.1; see the [earlier public record](https://github.com/Nero-17/Our-Erdos-Problems/commit/f5f16aa3ac7ed154c27c0c542c4026081a50e031)). We developed the rational construction independently before learning of that preprint. The affirmative result for a regular continuum is due to [Dominik-O22](https://github.com/Dominik-O22/erdos949-regular/blob/5af72c59bdfd7ffc9d4456bb90699fb93e0ef9c6/docs/zfc.md). The contribution here concerns the geometry of the counterexamples.

**[Separation of the rational and dyadic criteria (Proposition C)](paper/Rational-Traces.pdf#page=23).** Consider $T=\{0,3t\}$ with $t\in S$. Its rational convex hull contains $t$, since $t$ is one third of the way from $0$ to $3t$. So $t\in P-P$, and Corollary B rules out continuum many translates of this pair inside $S$.

For Neroli’s particular generic set, the corresponding criterion uses dyadic coefficients. The paper shows that continuum many choices of $t$ in that set admit continuum many translates of the pair. The distinction is a concrete restriction on the patterns in these particular sets, not a stronger independence theorem.

## Proof outline

1. **Prepare the coordinates.** A matrix of ranks and finite codes selects pairs of compatible supports. The preparation uses the side-condition method of [Koszmider](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2002/0009/0004/MRL-2002-0009-0004-a015.pdf) as a starting point.
2. **Join finite descriptions.** Each condition fixes membership on the rational span of its support. The amalgamation lemmas preserve sum-freeness and allow the construction to defeat every candidate name for a continuum-sized avoiding set.
3. **Recover the trace criterion.** To realize $T$, translate its rational hull so that it contains zero, then apply the trace theorem. Conversely, if continuum many translates of $T$ lie in $S$, one of them lies high enough in the coordinate filtration that the entire translated hull belongs to $S$. Sum-freeness then excludes every element of $S$ from $P-P$.

## A separate theorem checked in Lean

[`E949.avoidance_or_dyadic_cover`](lean/Solution.lean#L2718) proves a structural alternative for **every** sum-free $S\subseteq\mathbb R$, with no assumption that the continuum is regular. Either a continuum-sized avoiding set exists, or there is one subfield $H\subseteq\mathbb R$ of size less than $\mathfrak c$ such that every coset $x+H$ contains a direction $d$ with the following property: continuum many starting points $z$ satisfy

```math
z+td\in S\cap(-S)
\qquad\text{for every dyadic rational } t\in[0,1].
```

For each direction the same starting points work at every dyadic depth. Under failure of avoidance, the proof first obtains many pairs of endpoints in the symmetric part of $S$, then controls the missing midpoints simultaneously. See the [detailed proof outline](https://github.com/evch40/dyadic-directions-lean/tree/6cb545a5af5f1d87d0286bc328972a99544c1ac8#proof-outline-keyed-to-solutionlean) and [source and attribution record](lean/formalization.yaml).

**Verification boundary.** The Lean package proves this alternative, not the forcing construction, the trace theorems or relative independence. The [full mechanical preflight](https://github.com/evch40/dyadic-directions-lean/actions/runs/49207739841) passed for the [original Lean snapshot](https://github.com/evch40/dyadic-directions-lean/tree/6cb545a5af5f1d87d0286bc328972a99544c1ac8). That check does not constitute registry acceptance or a priority award.

## Reproduction

From the repository root, `sha256sum -c SHA256SUMS` verifies the distributed PDF, its source and the Lean package. Run this before rebuilding the PDF, since timestamps and engine versions can change its bytes.

### Paper

The bibliography is embedded in [`typeset.tex`](paper/typeset.tex). Use XeLaTeX with the AMS article class and Latin Modern fonts. Run twice to resolve the references.

```sh
cd paper
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error -jobname=Rational-Traces typeset.tex
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error -jobname=Rational-Traces typeset.tex
```

### Lean

Starting again at the repository root with Git and [Elan](https://github.com/leanprover/elan) installed, use the pinned Lean 4.36.0 toolchain and Mathlib revision:

```sh
cd lean
lake exe cache get --cache-from=master Mathlib.Analysis.Real.Cardinality Mathlib.SetTheory.Cardinal.Regular Mathlib.SetTheory.Cardinal.Subfield Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build Challenge Solution
printf '%s\n' 'import Solution' '#print axioms E949.avoidance_or_dyadic_cover' | lake env lean --stdin
```

[`Challenge.lean`](lean/Challenge.lean) states the comparison target with one deliberate `sorry`. [`Solution.lean`](lean/Solution.lean) does not import the challenge and contains no admissions. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The [Comparator configuration](lean/comparator.json) records the exact target.

## Acknowledgments and license

ChatGPT was used in the development of this paper. The work also draws on [C. Davis and OpenAI Codex’s research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/950). The [formalization record](lean/formalization.yaml) gives the individual sources, including the prior results attributed to Cinna Davis and GPT-6.2 Astra.

The files under [`lean/`](lean/) are unchanged from the [pinned source](https://github.com/evch40/dyadic-directions-lean/tree/6cb545a5af5f1d87d0286bc328972a99544c1ac8) and are distributed under the [Apache License 2.0](lean/LICENSE). That license applies only to the Lean package. No separate license is granted here for the paper or its LaTeX source.

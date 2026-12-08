_Independent review by Claude Sonnet (Anthropic), 8 December 2026, of SignCollapse/Challenge.lean against the companion paper. Written before any changes it prompts._

Scope and method. I read Challenge.lean, Defs.lean, Solution.lean (statements only), comparator.json, README.md, formalization.yaml, numerics/README.md, numerics/signcollapse_check.py, its output file, and the paper. I re-ran numerics/signcollapse_check.py (all six checks pass, counts as stated). I diffed the definition block of Challenge.lean against Defs.lean, and the 19 theorem statements of Challenge.lean against Solution.lean as text (identical after whitespace normalisation). I checked DDHL (arXiv:2306.11875v5) formulas (8.13), (3.2) to (3.5), (3.8), (3.12), (1.2) against a fetched copy of the paper. I did not run `lake comparator` (needs bubblewrap) and my attempt to elaborate Challenge.lean with `pp.coercions` was killed by a timeout on a loaded machine, so the cast structure of the abstract statements was judged from the source, not from pretty-printed terms.

## Results table

| Paper result | Challenge item | Verdict | Comment |
|---|---|---|---|
| Sec. 3 definitions, Defs list | `lam3`, `oneLam3`, `Primary`, `quarter`, `e`, `C` | MATCH | `lam3 = -2+2i`, `oneLam3 = 1+lam3 = -1+2i`, `Primary x := lam3 ∣ x-1`. `quarter` is `Int` Euclidean division by 4, exact on primary x (N = 1 mod 4); only used at primary arguments. `e` uses `Int` emod, N >= 0 so no sign issue. |
| Thm 3.3 exponent | `collapseExp` | MATCH | Four terms and prefactor agree with DDHL (8.13) as fetched: summand sign `C(d,dαβ)+C(d,dα)`; `(-1/d)_4` as `quarter d`; branch sign `quarter(dαβ)` iff `e d' = 1` (equivalent to `α/d ≡ 1+λ³ mod 4` by `class_dichotomy`); prefactor `C(α,αβ)`. Argument order `d*α*β`, `d*α` is right. See note N1 on composite d. |
| Lemma 3.1 | `primary_iff` | MATCH | Int `%` with positive modulus, so `re % 2 = 1` means odd for negative re too. Equivalent to the paper's "(a-1)/2 = b/2 mod 2" because b is even. |
| Prop. 3.2, N = 1 mod 4 | `norm_mod_four` | MATCH | Hypothesis `Primary x`; not vacuous (x = 1). |
| Prop. 3.2, N = 1 or 5 mod 8 | `norm_mod_eight` | MATCH | |
| Prop. 3.2, (N-1)/4 = e(x) | `quarter_eq_e` | MATCH | Cast of the integer quotient to `ZMod 2`; legitimate because N-1 is divisible by 4 for primary x. |
| Prop. 3.2, e(x) = Im x / 2 | `e_eq_im` | MATCH | `x.im / 2` is exact because Im x is even for primary x. |
| Prop. 3.2, closure | `primary_mul` | MATCH | |
| Prop. 3.2, additivity | `e_mul` | MATCH | Equation in `ZMod 2`, as in the paper. |
| Prop. 3.2, two classes | `class_dichotomy` | MATCH | `4 ∣ x - oneLam3` with `oneLam3 = -1+2i`; I checked a = 3 mod 4, b = 2 mod 4 gives divisibility. Exactly one disjunct holds since `e` is 0 or 1. |
| Thm 3.3 / Thm A(2) | `sign_collapse` | MATCH WITH A HARMLESS DIFFERENCE | Lean quantifies over primary β, d, d' only. It does not assume α squarefree, d and d' coprime, or ν coprime to α, which the paper's setting has. The statement is therefore stronger than needed. I recomputed the paper's (u,v,w) algebra by hand: the total is 0. Not vacuous at any boundary: `Primary 0` is false, so no zero-division issue, and no hypothesis is contradictory. |
| Prop. 3.4 / Thm A(3) | `class_return` | MATCH | Two implications; the hypothesis on `e d'` is a premise, so each conjunct is a real congruence statement. |
| Prop. 3.5 first identity | `mobius_sum` | MATCH WITH A HARMLESS DIFFERENCE | Lean has no hypothesis `n π > 1` (the identity holds for all real n, including n = 0 under Lean's `0⁻¹ = 0`). Stronger than the paper. Empty S gives 1 = 1. |
| Prop. 3.5 second identity / Thm A(4) | `sieve_factor` | MATCH WITH A HARMLESS DIFFERENCE | Lean states the sum form (the one in Theorem A(4)). Prop. 3.5 in the paper states the product form `∏(1-n⁻²)⁻¹ ∏(1-n⁻¹) = ∏(1+n⁻¹)⁻¹`, which is not a Challenge theorem; it follows from `mobius_sum` and `sieve_factor` in one line. Hypothesis `1 < n π` is used; precedence `(n π)⁻¹ ^ 2` parses as `((n π)⁻¹)^2`. Not vacuous. |
| Prop. 4.1 | `sq_of_twisted_mul` | MATCH WITH A HARMLESS DIFFERENCE | In Lean σ depends on (π, S), in the paper it is written as a single σ. That is the correct reading (σ = (π/c)_4 (c/π)_4 depends on c). Hypotheses are satisfiable by the actual g̃: `G ∅ = 1` (g̃(1) = 1), `G{π}^2 = -u π` (DDHL (1.2), numerics at 74 primes, and the inert case from Thm 4.2), `σ^2 = 1` (see R3), `hmul` is normalised (3.5). At S = ∅, `hmul` forces σ π ∅ = 1 or G{π} = 0; true for the actual sums (σ = 1 at c = 1). Numerics test σ^2 = 1 only with |S| = 1. |
| Thm 4.2 (a) | `neg_one_eq_pow_succ` | MATCH WITH A HARMLESS DIFFERENCE | Lean assumes only `Odd q`, `3 ≤ q`, `card F = q^2`; the paper assumes q = 3 mod 4 and q the characteristic. Strictly more general and true (the paper's proof only uses q odd). `3 ≤ q` is redundant but harmless. |
| Thm 4.2 (b) | `char_neg_one` | MATCH WITH A HARMLESS DIFFERENCE | `p` is a natural number with `card F = p^2`, `p % 4 = 3`; not required to be prime or the characteristic. More general and true (needs only 4 ∣ p+1). |
| Thm 4.2 (c) | `star_gaussSum_inert` | MATCH | `[Fact p.Prime] [CharP F p]`, `card F = p^2`, `p % 4 = 3`, `χ^4 = 1`, ψ Frobenius invariant (`ψ (x^p) = ψ x`). Mathlib `gaussSum χ ψ = ∑ a, χ a * ψ a` agrees with the paper; for χ = 1 Mathlib has χ 0 = 0, so the sum is over F^×, still real. `star` on ℂ is conjugation. The hypothesis on ψ is satisfied by ψ(d) = e(-Tr(d)/q) since Tr(d^q) = Tr(d). No primitivity needed, as in the paper's proof. |
| Thm 4.2 (d) | `gaussSum_inert_sq` | MATCH | Adds `χ ≠ 1`, `ψ.IsPrimitive`; `/ p` is the cast of `p : ℕ`, p ≠ 0 since p % 4 = 3. Not vacuous: ψ = e(-Tr/q) is primitive, χ a quartic residue character is nontrivial; numerics confirm g̃(-q)^2 = 1 at 24 primes. |
| Prop. 5.1 | `liouville_pointwise` | MATCH | Hypotheses exactly those of the paper (λ = ±1, |u| = 1, n > 0, g² = λ u n, r⁴ = 1, g_ν = conj r · g). Lean casts `lamL n : ℝ` into ℂ. Hypotheses are satisfiable (g = g_4(1,c), u = c/|c|, n = N(c), r = (ν/c)_4). n > 0 is needed so that g ≠ 0. I re-derived the conclusion by hand. |
| Prop. 5.2 | `liouville_series` | MATCH | Hypotheses are the paper's. Reindexing needs `hbar`, `hinv`, `hlambar`, `hwbar`; all appear. ε is unconstrained in Lean (|ε| = 1 is forced when some g c ≠ 0), which is fine. Satisfiable on M = {squarefree primary c in class β with N(c) ≤ X}; NOT satisfiable on all primary c of the class (see R1). |
| Thm A "consequence" | none | NOT IN PAPER AS A LEAN STATEMENT | The residue formula itself, the identification of divisors with subsets (μ(d) = (-1)^|T|, N(d) = ∏ N(π)), Theorems B and C as statements about g_4 are not formalized. The paper's ledger says so (Sec. 7). |

## Definitions

1. Challenge.lean's seven definitions (`lam3`, `oneLam3`, `Primary`, `quarter`, `e`, `C`, `collapseExp`), with their docstrings, are byte-identical to Defs.lean (checked with `diff` on the range from `lam3` to the end of `collapseExp`; the only difference is one extra blank line after `collapseExp` in Challenge.lean). Verbatim: confirmed.
2. Pattern check of `collapseExp` against DDHL (8.13), as fetched: prefactor `(-1)^{C(α,αβ)} Δ(5/4,0;α)^{-1} N(α)^{-1}`; summand `μ(d)(-1)^{C(d,dαβ)+C(d,dα)} N(d)^{-1} (-1/d)_4`; branch `ψ_{dαβ}(ν)` if `α/d ≡ 1 mod 4`, `(-1)^{(N(dαβ)-1)/4} ψ_{(1+λ³)dαβ}(ν)` if `α/d ≡ 1+λ³ mod 4`; `C` from (3.3). All four sign factors and the prefactor are in `collapseExp` with the right arguments. `Δ(s,0;α) = ∏(1 - N(π)^{3-4s})` gives `∏(1 - N(π)^{-2})` at s = 5/4, as the paper says.
3. N1. For composite d, `(-1/d)_4 = ∏ (-1/π)_4 = (-1)^{Σ e(π)} = (-1)^{e(d)} = (-1)^{(N(d)-1)/4}` uses multiplicativity of the symbol, A(1) at primes, and additivity of e. The paper (Sec. 2.2) states `(-1/π)_4 = (-1)^{(N(π)-1)/4}` only for primes. Add one sentence for composite d (suggested).
4. The Lean statements about `collapseExp` fix α = d*d' and do not mention squarefreeness; that is a generalisation, not a gap.

## Comparator coverage

- `comparator.json` lists 19 theorem names, in the same order as the 19 `theorem` declarations of Challenge.lean (checked by script): every Challenge theorem is listed and nothing else is. `definition_names` is empty; every definition is used (directly or through `collapseExp`) by some listed statement (`lam3` via `Primary`, `oneLam3` via `class_dichotomy` and `class_return`, `quarter`, `e`, `C` via `collapseExp`, `quarter_eq_e`, `e_eq_im`), so none is left unchecked.
- Solution.lean declares the same 19 names, with statement text identical to Challenge.lean after whitespace normalisation. No extra theorem in Solution.lean outside the namespace list.
- `permitted_axioms` are the three standard ones. `enable_nanoda: true` is popped by `scripts/verify-comparator.sh` (Palomar ignores it); harmless but see S7.
- Toolchain `leanprover/lean4:v4.35.0` satisfies the script's requirement of v4.35.0-rc2 or later.
- I did not run the comparator.

## README and yaml

Flagged items (R = required, S = suggested; see the final section for the full list).

1. README, "Degree-two case": "the hypothesis of `sq_of_twisted_mul` at the primes of degree two is proved, not assumed." Overstated. What is proved in Lean is the statement for an abstract finite field F with q² elements, an abstract χ with χ⁴ = 1 and an abstract ψ. The identification of Z[i]/(q) with F_{q²}, of the quartic residue symbol with χ, and of d ↦ e(-Tr(d)/q) with ψ is informal (paper Sec. 2.3) and the yaml scope itself lists it as not formalized. Reword (R).
2. Paper abstract: "Everything is proved in Lean 4 with Mathlib and checked by Lean's comparator in three independent kernels." Also intro: "Every statement is proved formally in the Lean development." The residue formula, Theorems B and C as statements about g_4, and the divisor-to-subset step are not Lean theorems. The same paper (Sec. 7) and the yaml scope say so correctly. Reword abstract and intro (R).
3. Paper Sec. 6 says the comparator checks the two files "agree, definition bodies included". README and yaml say, correctly, that `definition_names` is empty and a definition is compared only through the selected theorems that use it. Make the paper agree with README/yaml (R). (As noted above all seven definitions are used by selected theorems, so the substance is fine.)
4. yaml `source` note and paper fact (2): "quadratic reciprocity (3.2)". DDHL (3.2) is quartic (biquadratic) reciprocity, `(α/γ)_4 = (-1)^{C(α,γ)} (γ/α)_4`. Then `(c/c')_4 (c'/c)_4 = (-1)^{C(c,c')} (c'/c)_4²`, whose square is `(c'/c)_4⁴ = 1`. The claim σ² = 1 is true; the name is wrong (R).
5. yaml note and paper fact (3): "the modulus (3.8)" and "|g_4(c)| = N(c)^{1/2} for squarefree c [DDHL (3.8)]". DDHL (3.8) is only for primes of degree 2. The squarefree statement is DDHL (3.12): `|g_4(c)| = μ²(c) N(c)^{1/2}` for c ≡ 1 mod λ³. Fix the citation in the paper and in the yaml (R). (3.12) also yields g_4(1,c) = 0 for non-squarefree c, which R1 needs.
6. yaml `status.axioms: []` while the proofs use `propext`, `Quot.sound`, `Classical.choice`. If the field means "axioms beyond the standard three" say so in a comment, otherwise list the three (S).
7. yaml `fidelity.divergences` omits: (a) in `mobius_sum` and `sieve_factor` the norms n_π are abstract reals indexed by an arbitrary type, and the correspondence divisor of α with subset of primes, μ(d), N(d) is not formalized; (b) `neg_one_eq_pow_succ`, `char_neg_one` are stated more generally than the paper (odd q; p not nec. prime); (c) the Lean `sign_collapse` and `class_return` do not assume squarefree or coprime hypotheses. Add (S).
8. yaml alignment numbering: Lemma 3.1, Props 3.2, 3.4, 3.5, 4.1, 5.1, 5.2, Thms 3.3, 4.2, Thm A(1) to (4) all agree with the paper's counters (theorem, proposition, lemma share a counter per section: 3.1 lemma, 3.2 prop, 3.3 theorem, 3.4 prop, 3.5 prop; 4.1 prop, 4.2 theorem; 5.1, 5.2 props). No wrong numbering found. One nuance: the alignment ties `sieve_factor` to "Proposition 3.5" while Prop. 3.5's second displayed identity is the product form (see table); the tie is acceptable via Theorem A(4).
9. yaml scope sentence "Theorem A(1) to (4), ... Theorems 3.3 and 4.2 of the companion paper" is accurate. README statement list matches Challenge.lean and uses correct Lean names. README "19 theorems" is correct.
10. README and yaml state honestly that no external human reviewer has checked the formalization and the Lean code was AI-drafted. No issue.

## Numerics

I ran the script; its output matches signcollapse_check_out.txt.

- Part 1 labelled exact: integer arithmetic for the primary and sign checks (correct), `Fraction` for the sieve checks (correct). Part 2 labelled floating point with tolerance 1e-9: all `assert`s use 1e-9, `abs(g.imag) < 1e-9` for the inert check. No claim of exactness for floating point found.
- Ranges and counts all verified by running: 729 elements in -13..13, 91 primary among them; 35 primary elements of norm at most 85 give 35³ = 42875 triples; 74 split primary primes of norm below 400 (37 primes p = 1 mod 4, two primary primes each); 24 inert primes q < 200 with q = 3 mod 4; 84 pairs of split primary primes of distinct norms below 60 (14 primes, 91 pairs, 7 of equal norm removed). Five ν values as stated.
- Statements listed as checked vs tested:
  - `primary_iff` on the ±13 box; `norm_mod_four`, `norm_mod_eight`, `quarter_eq_e`, `e_eq_im`, `class_dichotomy` on the 91 primary elements: tested.
  - `primary_mul`, `e_mul`: tested on pairs (README lumps them with "all triples"; harmless).
  - `sign_collapse`, `class_return`: tested, but the script writes the exponent out by hand from (8.13) rather than evaluating the Lean `collapseExp`; this is an independent transcription, which is good, but the README should say it is a separate Python transcription (S).
  - `mobius_sum`, `sieve_factor`: tested on three norm lists in exact rationals (lists include 2 and 9, which are norms of λ and 3; fine since only n > 1 is needed).
  - `neg_one_eq_pow_succ`, `char_neg_one`: NOT tested, yet the first sentence of numerics/README.md says the script "checks the statements of `SignCollapse/Challenge.lean`". Only `liouville_series` is excused in the last line. Reword (S): list the untested statements.
  - `star_gaussSum_inert`, `gaussSum_inert_sq`: only their conclusion for the one actual character and ψ = e(-2a/q), not the Frobenius-invariance hypothesis (S, minor).
  - `sq_of_twisted_mul`, `liouville_pointwise`: tested only at moduli that are products of two split primary primes of distinct norms; σ² = 1 tested only for |S| = 1 (S = one prime plus one prime). Numerics never test inert primes inside a product, or three or more primes.
  - Twist rule: only integral ν are tested, whereas DDHL's index set is ν ∈ λ^{-2}Z[i]; the paper's Theorem C is stated "for every index ν" (S, see Paper section).
- The paper Sec. 6 says the script "checks the Gaussian-integer statements exhaustively on a box (42,875 triples ...)". The 42,875 triples are over the primary elements of norm at most 85, not the ±13 box. Reword (S).
- The residue symbol at split primes is implemented as `d^{(p-1)/4} mod p` in terms of the image of i, which is right; the inert symbol as `d^{(q²-1)/4}` in F_{q²} represented by pairs, right. d runs over rational integers 0..N-1, valid since Z[i]/(c) = Z/N(c) for products of split primes of distinct norms (the reason for that restriction; the script comment could say so).

## Paper

I checked the algebra of the proofs in the paper and found no error in the following: Lemma 3.1 (solvability criterion), Prop. 3.2, Thm 3.3 (the (u,v,w) computation, total 0), Prop. 3.4 ((1+λ³)² = -3-4i = 1 mod 4), Prop. 4.1, Thm 4.2 (all steps), Prop. 5.1, Prop. 5.2, the consequence of Theorem A (with Δ(5/4;α) = ∏(1-N(π)^{-2})), the degree-one derivation of g̃(c)² = -c/|c| from Ireland-Rosen (I checked that the factor `-(π̄/|π|)^{-1}(-1/π)_4 (π̄/π)_4^{-2}` of DDHL (1.2) at k = 2 equals `-π/|π|`: π̄ = 2a mod π, so `(π̄/π)_4^{-2} = (2a/π)_2 = (2a/p) = (-1)^{(p-1)/4} = (-1/π)_4`). The Ireland-Rosen proposition number (9.9.4) I could not verify.

Errors and gaps found:

- P1 (Theorem C series, the one substantive gap). The proof of the series statement applies Prop. 5.2 "to the moduli of norm at most X in the class". Prop. 5.2 and `liouville_series` require `g(c)² = λ(c) u(c) n(c)` for every c in M, which fails for non-squarefree c (for instance g_4(1,c) = 0 at c = π², and I checked numerically that g_4(1, (-1+2i)²) = 0 to 1e-14). `λ_L` is defined in the paper only for squarefree c. The theorem as stated sums over all c ≡ β. The fix is to restrict M to squarefree primary c (a set closed under conjugation, with the class, norm and λ_L preserved), and to add that g_4(1,c) = 0 for non-squarefree primary c by DDHL (3.12), so that the two full series equal the squarefree ones; or to state Theorem C with sums over squarefree c.
- P2. Fact (3) cites (3.8) for |g_4(c)| = N(c)^{1/2} on squarefree c; the correct reference is (3.12) (see README/yaml item 5).
- P3. Fact (2) and ledger call (3.2) "quadratic reciprocity"; it is quartic reciprocity (see item 4).
- P4. Abstract and intro overstate (see item 2). Abstract also says Theorem C is the Liouville twist "up to a sign fixed by the class"; correct, but only on squarefree moduli.
- P5. Twist rule (3.4) is quoted "for r prime to c". DDHL's index set is ν ∈ λ^{-2}Z[i], so in Theorem C `(ν/c)_4` for non-integral ν needs λ invertible mod c; one sentence would settle it. The Lean statement is unaffected (r is just a complex number with r⁴ = 1).
- P6. Sec. 2.2 fact (4) says (1.2) is "in the case of a prime of norm = 1 mod 4, once its two symbol factors are evaluated". Say what the evaluation is (the identity just verified) so the reader can check it without leaving the paper.
- P7. Sec. 2.2: "every element prime to λ has exactly one primary associate": correct. "-q lies in the class 1": correct (q² = 1 mod 8).
- P8. Typographic: the paper uses `\bar c`, `c̄` for complex conjugate and for the conjugate modulus in `liouville_series` (`bar`); consistent. No other issue. The bibliography has `\bibitem{Lean4}` and `\bibitem{Mathlib}` that I could not find cited in the text (tex compile would still pass; either cite or remove) (S).

## Summary of required and suggested changes

Required (must fix before submission):

- R1. Paper, Theorem C (series) and its proof: restrict to squarefree primary c, or add the vanishing of g_4(1,c) for non-squarefree c (DDHL (3.12)) and apply Prop. 5.2 to squarefree c only. As written, the hypothesis `g(c)² = λ u n` of Prop. 5.2 and `liouville_series` fails on part of the set it is applied to.
- R2. Paper (Sec. 2.2 fact (3)) and formalization.yaml source note: cite DDHL (3.12), not (3.8), for |g_4(c)| = N(c)^{1/2} on squarefree c; (3.8) covers degree-2 primes only.
- R3. Paper (Sec. 2.2 fact (2), Sec. 7) and formalization.yaml: DDHL (3.2) is quartic (biquadratic) reciprocity, not quadratic reciprocity. Optionally record why σ² = 1: σ = (-1)^{C(c,c')}(c'/c)_4², so σ² = (c'/c)_4⁴ = 1.
- R4. Reword overstatements: paper abstract ("Everything is proved in Lean 4 ...") and intro ("Every statement is proved formally ..."); README sentence "the hypothesis of `sq_of_twisted_mul` at the primes of degree two is proved, not assumed". State that the Lean theorems are for an abstract finite field, character and additive character, and that the identification with Z[i]/(q) is informal.
- R5. Paper Sec. 6: remove "definition bodies included" or say, as README and yaml do, that definitions are compared through the selected theorems that use them (`definition_names` is empty).

Suggested:

- S1. Paper Prop. 3.5: state the sum form that `sieve_factor` proves (or note that the product form follows from `mobius_sum` and `sieve_factor`).
- S2. yaml `fidelity.divergences`: add that `mobius_sum`/`sieve_factor` use abstract real norms and the divisor/subset correspondence is not formalized; that `neg_one_eq_pow_succ` (odd q) and `char_neg_one` (p not nec. prime) are more general than the paper; that `sign_collapse` and `class_return` carry no squarefree or coprimality hypotheses.
- S3. yaml `status.axioms: []`: clarify or list `propext`, `Quot.sound`, `Classical.choice`.
- S4. numerics/README.md first sentence: replace "checks the statements of Challenge.lean" by the list of what is tested; list `neg_one_eq_pow_succ`, `char_neg_one` and `liouville_series` as untested; say that sign_collapse/class_return are tested through an independent Python transcription of (8.13), not through Lean's `collapseExp`; say that σ² = 1 is tested only for two-prime moduli and the twist rule only for integral ν; say why distinct norms are needed (Z[i]/(c) = Z/N(c)).
- S5. Paper Sec. 6 numerics sentence: the 42,875 triples are over primary elements of norm at most 85, not "a box".
- S6. Paper Sec. 2.2: add the composite-d justification of `(-1/d)_4 = (-1)^{(N(d)-1)/4}` (multiplicativity, A(1), additivity), and the evaluation of the two symbol factors in (1.2) (P6); add one sentence on `(ν/c)_4` for ν in λ^{-2}Z[i] (P5).
- S7. comparator.json: `enable_nanoda` is stripped by the verification script and ignored by Palomar; removing it avoids any chance of a submission-time rejection (the script rejects only `external_kernels`).
- S8. Paper bibliography: `Lean4` and `Mathlib` entries appear uncited; cite them in Sec. 6 or remove them. The Ireland-Rosen proposition number (9.9.4) should be checked against the book (I could not).

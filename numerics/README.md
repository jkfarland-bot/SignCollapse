# Numerical checks

`signcollapse_check.py` (Python 3, standard library only) checks most statements of `SignCollapse/Challenge.lean`, and the hypotheses of its abstract statements on the Gauss sums of David, Dunn, Hamieh and Lin. It is not part of the formal verification. Output: `signcollapse_check_out.txt`.

```
python3 signcollapse_check.py > signcollapse_check_out.txt
```

Part 1, exact integer and rational arithmetic:

- `primary_iff` on all `x = a + bi` with `-13 ≤ a, b ≤ 13` (729 elements); `norm_mod_four`, `norm_mod_eight`, `quarter_eq_e`, `e_eq_im` and `class_dichotomy` on the 91 primary elements among them.
- `primary_mul`, `e_mul`, `sign_collapse` and `class_return` on all triples `(β, d, d')` of primary elements of norm at most 85 (42875 triples). The sign exponent is an independent Python transcription of DDHL (8.13), not Lean's `collapseExp` itself.
- `mobius_sum`, `sieve_factor` for the norm lists `{2, 5}`, `{5, 13, 17}` and `{9, 13, 29, 37}`, in rational arithmetic.

Part 2, floating point (double precision), tolerance `1e-9`. Quartic Gauss sums `g₄(ν, c)` are computed from their definition, the residue symbol from `d^{(N(c)-1)/4}` modulo `c`:

- `g̃(π)² = -π/|π|` at the 74 split primary primes of norm below 400 (the hypothesis of `sq_of_twisted_mul` at degree one).
- `g̃(-q)` real and `g̃(-q)² = 1` at the 24 inert primes `q < 200`, from the sum over `F_{q²}` (the conclusion of `star_gaussSum_inert` and `gaussSum_inert_sq`, which are proved in Lean for every such field).
- On the 84 products `c = π₁π₂` of two split primary primes of distinct norms below 60 (distinct norms make `c` primitive, so `Z[i]/(c) = Z/N(c)Z` and the residues are represented by `0, …, N(c) - 1`): twisted multiplicativity `g̃(c) = σ g̃(π₁) g̃(π₂)` with `σ² = 1`; `g̃(c)² = c/|c|` (`sq_of_twisted_mul` with `λ_L = 1`); and for `ν ∈ {1, i, 1 + i, 3, 1 + 2i}` prime to `c`, the twist rule `g̃(ν, c) = r̄ g̃(c)` with `r = (ν/c)₄` and the identity `g̃(ν, c) c̄/|c| = r² conj(g̃(ν, c))` of `liouville_pointwise`.

Not tested: `neg_one_eq_pow_succ` and `char_neg_one` (only through their consequence at the inert primes), and `liouville_series`. The symbol of twisted multiplicativity is tested only for two-prime moduli, and the twist rule only for integral `ν`, while DDHL allow `ν ∈ λ⁻²Z[i]`.

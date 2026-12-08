# SignCollapse

Lean 4 / Mathlib formalization of the sign bookkeeping and the Liouville twist for normalized quartic Gauss sums over `Z[i]`, in the setting of C. David, A. Dunn, A. Hamieh and H. Lin, *Quartic Gauss sums over primes and metaplectic theta functions* (arXiv:2306.11875v5), here DDHL.

`λ = 1 + i`. An element `x` of `Z[i]` is primary if `x ≡ 1 (mod λ³)`, and then `x ≡ 1` or `1 + λ³ (mod 4)`, the two classes `β`. `e(x) = [N(x) ≡ 5 (mod 8)]`, and `C(x, y) = ((N(x) - 1)/4)((N(y) - 1)/4)` is DDHL's (3.3).

## Statements

Primary elements (`SignCollapse/Primary.lean`):

- `primary_iff`: `x` is primary iff `Re x` is odd, `Im x` is even and `Re x + Im x ≡ 1 (mod 4)`.
- `norm_mod_four`, `norm_mod_eight`: `N(x) ≡ 1 (mod 4)`, hence `≡ 1` or `5 (mod 8)`.
- `quarter_eq_e`, `e_eq_im`: `(N(x) - 1)/4 ≡ e(x) ≡ Im x / 2 (mod 2)`.
- `primary_mul`, `e_mul`: primary elements are closed under products, and `e` is additive on them.
- `class_dichotomy`: `x ≡ 1 (mod 4)` with `e(x) = 0`, or `x ≡ 1 + λ³ (mod 4)` with `e(x) = 1`.

The sign collapse. In the residue formula (8.13) of DDHL, Prop. 8.2, at level `α` (squarefree, primary) and class `β`, the summand of a divisor `d` of `α = d d'` carries `(-1)^{C(d, dαβ) + C(d, dα)}`, the symbol `(-1/d)₄ = (-1)^{(N(d) - 1)/4}`, and, when `d' ≡ 1 + λ³ (mod 4)`, the branch sign `(-1)^{(N(dαβ) - 1)/4}`; the prefactor is `(-1)^{C(α, αβ)}`. `collapseExp α β d d'` is the total exponent modulo `2`.

- `sign_collapse`: `collapseExp (d d') β d d' = 0` for all primary `β`, `d`, `d'`: every sign cancels, in both classes.
- `class_return`: if `e(d') = 0` then `dαβ ≡ β (mod 4)`, and if `e(d') = 1` then `(1 + λ³) dαβ ≡ β (mod 4)`: both branches return the class `β`, so no class mixing occurs.

The sieve factor (`SignCollapse/Sieve.lean`), for the divisors of a squarefree `α` indexed by subsets of its prime factors, with norms `n_π > 1`:

- `mobius_sum`: `Σ_{T ⊆ S} (-1)^{|T|} ∏_{π ∈ T} n_π⁻¹ = ∏_π (1 - n_π⁻¹)`.
- `sieve_factor`: `∏_π (1 - n_π⁻²)⁻¹ · Σ_{T ⊆ S} (-1)^{|T|} ∏_{π ∈ T} n_π⁻¹ = ∏_π (1 + n_π⁻¹)⁻¹`.

So the residue at level `α` is `μ²(α) N(α)⁻¹ ∏_{π | α} (1 + N(π)⁻¹)⁻¹ ψ_β(ν)`.

Squares and the Liouville twist (`SignCollapse/Squares.lean`), with abstract hypotheses as in QuarticPairing:

- `sq_of_twisted_mul`: if `G(∅) = 1`, `G({π})² = -u_π` at each prime and `G(insert π S) = σ G({π}) G(S)` with `σ² = 1`, then `G(S)² = (-1)^{|S|} ∏_{π ∈ S} u_π`. With `u_π = π/|π|`: `g̃(c)² = λ_L(c) c/|c|` on squarefree primary `c`, `λ_L(c) = (-1)^{ω(c)}`.
- `liouville_pointwise`: if `g(c)² = λ u n` with `λ = ±1`, `|u| = 1`, `n > 0`, and `g(ν, c) = r̄ g(c)` with `r⁴ = 1`, then `g(ν, c) ū = λ r² conj(g(ν, c))`, where `r² = (ν/c)₂`.
- `liouville_series`: over a finite set of moduli closed under an involution `c ↦ c̄` preserving `λ` and the weights, with `conj(g(c)) = ε g(c̄)`, `Σ_c g(c) ū_c w_c = ε Σ_c λ(c) g(c) w_c`: the `ℓ = 1` series is `ε` times the Liouville twist of the `ℓ = 0` series.

The degree-two case (`SignCollapse/Inert.lean`). For an inert prime `q ≡ 3 (mod 4)`, `Z[i]/(q)` is a field with `q²` elements, the quartic residue symbol is a character `χ` with `χ⁴ = 1`, and the additive character `d ↦ e(-Tr(d)/q)` of `g₄(1, -q)` is invariant under the Frobenius. For any finite field `F` with `q²` elements, `q ≡ 3 (mod 4)` its characteristic:

- `neg_one_eq_pow_succ`: `-1 = y^{q+1}` for some `y ∈ F`.
- `char_neg_one`: `χ(-1) = 1` for every `χ` with `χ⁴ = 1`.
- `star_gaussSum_inert`: if `ψ(x^q) = ψ(x)` for all `x`, the Gauss sum `g(χ, ψ)` is real.
- `gaussSum_inert_sq`: if moreover `χ ≠ 1` and `ψ` is primitive, `(g(χ, ψ)/q)² = 1`.

So `g̃(-q) = ±1` and `g̃(-q)² = 1 = -c/|c|` at `c = -q`: the hypothesis of `sq_of_twisted_mul` at the primes of degree two is proved, not assumed.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 check/statements.py
```

The comparator replays `Solution` against `Challenge` in the Lean, nanoda and con-ron kernels. No `sorry`, no `native_decide`; the axioms are `propext`, `Quot.sound` and `Classical.choice`.

`check/statements.py` checks the Gaussian-integer statements exhaustively on a box (42875 triples for the sign collapse), and computes quartic Gauss sums from the definition to check the hypotheses and conclusions of the abstract statements: `g̃(π)² = -π/|π|` at 74 split primary primes of norm below 400 and at the 24 inert primes below 200, and twisted multiplicativity, the squares and the Liouville identity on 84 products of two split primes with five twists.

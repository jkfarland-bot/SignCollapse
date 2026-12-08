module

public import Mathlib

@[expose] public section

/-!
# The sign collapse and the Liouville twist for quartic Gauss sums (statements)

This file is the statement surface for Lean's comparator. It imports only Mathlib. It restates the
definitions of `SignCollapse/Defs.lean` verbatim and states each result with `sorry`;
`SignCollapse/Solution.lean` proves every statement with the same name and type, using the
development in `SignCollapse/`. Comparator checks the theorems listed in `comparator.json`, together
with the definitions their statements use, against the development.
-/

open ComplexConjugate

noncomputable section

namespace SignCollapse

/-- `λ³ = (1 + i)³ = -2 + 2i`. -/
def lam3 : GaussianInt := ⟨-2, 2⟩

/-- `1 + λ³ = -1 + 2i`. -/
def oneLam3 : GaussianInt := ⟨-1, 2⟩

/-- `x` is primary: `x ≡ 1 (mod λ³)`. -/
def Primary (x : GaussianInt) : Prop := lam3 ∣ x - 1

/-- `(N(x) - 1)/4`. -/
def quarter (x : GaussianInt) : ℤ := (x.norm - 1) / 4

/-- `e(x) = [N(x) ≡ 5 (mod 8)]`. -/
def e (x : GaussianInt) : ZMod 2 := if x.norm % 8 = 5 then 1 else 0

/-- `C(x, y) = ((N(x) - 1)/4)((N(y) - 1)/4)`. -/
def C (x y : GaussianInt) : ℤ := quarter x * quarter y

/-- The exponent, modulo `2`, of the product of the four signs attached to the divisor `d` of
`α = d d'` at class `β`: the summand sign `C(d, dαβ) + C(d, dα)`, the symbol `(-1/d)₄`, whose
exponent is `(N(d) - 1)/4` for primary `d`, the branch sign `(N(dαβ) - 1)/4` when
`d' = α/d ≡ 1 + λ³ (mod 4)`, that is when `e(d') = 1`, and the prefactor `C(α, αβ)`. This is the
sign pattern of the residue formula (8.13) of David, Dunn, Hamieh and Lin, Prop. 8.2. -/
def collapseExp (α β d d' : GaussianInt) : ZMod 2 :=
  ((C d (d * α * β) + C d (d * α) : ℤ) : ZMod 2) + ((quarter d : ℤ) : ZMod 2) +
    (if e d' = 1 then ((quarter (d * α * β) : ℤ) : ZMod 2) else 0) +
    ((C α (α * β) : ℤ) : ZMod 2)


/-- **Primary elements in coordinates.** -/
theorem primary_iff (x : GaussianInt) :
    Primary x ↔ x.re % 2 = 1 ∧ x.im % 2 = 0 ∧ (x.re + x.im) % 4 = 1 := by
  sorry

/-- `N(x) ≡ 1 (mod 4)` for primary `x`. -/
theorem norm_mod_four {x : GaussianInt} (hx : Primary x) : x.norm % 4 = 1 := by
  sorry

/-- `N(x) ≡ 1` or `5 (mod 8)` for primary `x`. -/
theorem norm_mod_eight {x : GaussianInt} (hx : Primary x) : x.norm % 8 = 1 ∨ x.norm % 8 = 5 := by
  sorry

/-- `(N(x) - 1)/4 ≡ e(x) (mod 2)` for primary `x`. -/
theorem quarter_eq_e {x : GaussianInt} (hx : Primary x) : ((quarter x : ℤ) : ZMod 2) = e x := by
  sorry

/-- `e(x)` is `Im x / 2` modulo `2`. -/
theorem e_eq_im {x : GaussianInt} (hx : Primary x) : e x = ((x.im / 2 : ℤ) : ZMod 2) := by
  sorry

/-- Primary elements are closed under multiplication. -/
theorem primary_mul {x y : GaussianInt} (hx : Primary x) (hy : Primary y) : Primary (x * y) := by
  sorry

/-- `e(xy) = e(x) + e(y)` for primary `x`, `y`. -/
theorem e_mul {x y : GaussianInt} (hx : Primary x) (hy : Primary y) : e (x * y) = e x + e y := by
  sorry

/-- **The two classes.** A primary `x` is `≡ 1 (mod 4)` with `e(x) = 0`, or `≡ 1 + λ³ (mod 4)` with
`e(x) = 1`. -/
theorem class_dichotomy {x : GaussianInt} (hx : Primary x) :
    (e x = 0 ∧ (4 : GaussianInt) ∣ x - 1) ∨ (e x = 1 ∧ (4 : GaussianInt) ∣ x - oneLam3) := by
  sorry

/-- **The sign collapse.** For primary `β`, `d`, `d'` and `α = d d'`, the four signs attached to
the divisor `d` in the residue formula at level `α` and class `β` multiply to `1`. -/
theorem sign_collapse {β d d' : GaussianInt} (hβ : Primary β) (hd : Primary d)
    (hd' : Primary d') : collapseExp (d * d') β d d' = 0 := by
  sorry

/-- **Both branches return the class.** With `α = d d'`: if `e(d') = 0` then `dαβ ≡ β (mod 4)`,
and if `e(d') = 1` then `(1 + λ³) dαβ ≡ β (mod 4)`. -/
theorem class_return {β d d' : GaussianInt} (hβ : Primary β) (hd : Primary d)
    (hd' : Primary d') :
    (e d' = 0 → (4 : GaussianInt) ∣ d * (d * d') * β - β) ∧
      (e d' = 1 → (4 : GaussianInt) ∣ oneLam3 * (d * (d * d') * β) - β) := by
  sorry

/-- The Möbius sum over the divisors of a squarefree element, indexed by subsets of its primes. -/
theorem mobius_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (n : ι → ℝ) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ π ∈ T, (n π)⁻¹ = ∏ π ∈ S, (1 - (n π)⁻¹) := by
  sorry

/-- **The sieve factor.** For norms `n_π > 1`,
`∏_π (1 - n_π⁻²)⁻¹ ∑_{T ⊆ S} (-1)^{|T|} ∏_{π ∈ T} n_π⁻¹ = ∏_π (1 + n_π⁻¹)⁻¹`. -/
theorem sieve_factor {ι : Type*} [DecidableEq ι] (S : Finset ι) (n : ι → ℝ)
    (hn : ∀ π ∈ S, 1 < n π) :
    (∏ π ∈ S, (1 - (n π)⁻¹ ^ 2)⁻¹) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ π ∈ T, (n π)⁻¹ =
      ∏ π ∈ S, (1 + (n π)⁻¹)⁻¹ := by
  sorry

/-- **Squares under twisted multiplicativity.** -/
theorem sq_of_twisted_mul {P : Type*} [DecidableEq P] (G : Finset P → ℂ) (u : P → ℂ)
    (σ : P → Finset P → ℂ) (h0 : G ∅ = 1) (hp : ∀ π, G {π} ^ 2 = -u π)
    (hσ : ∀ π S, σ π S ^ 2 = 1)
    (hmul : ∀ π S, π ∉ S → G (insert π S) = σ π S * G {π} * G S) (S : Finset P) :
    G S ^ 2 = (-1) ^ S.card * ∏ π ∈ S, u π := by
  sorry

/-- **The Liouville twist, at one modulus.** -/
theorem liouville_pointwise (g gν u r : ℂ) (lamL n : ℝ) (hlam : lamL = 1 ∨ lamL = -1) (hu : ‖u‖ = 1)
    (hn : 0 < n) (hg : g ^ 2 = lamL * u * n) (hr : r ^ 4 = 1) (htw : gν = conj r * g) :
    gν * conj u = lamL * r ^ 2 * conj gν := by
  sorry

/-- **The Liouville twist of the series.** -/
theorem liouville_series {ι : Type*} (M : Finset ι) (bar : ι → ι)
    (hbar : ∀ c ∈ M, bar c ∈ M) (hinv : ∀ c ∈ M, bar (bar c) = c)
    (g u : ι → ℂ) (lamL n w : ι → ℝ) (ε : ℂ)
    (hlam : ∀ c ∈ M, lamL c = 1 ∨ lamL c = -1) (hu : ∀ c ∈ M, ‖u c‖ = 1) (hn : ∀ c ∈ M, 0 < n c)
    (hg : ∀ c ∈ M, g c ^ 2 = lamL c * u c * n c)
    (hconj : ∀ c ∈ M, conj (g c) = ε * g (bar c))
    (hlambar : ∀ c ∈ M, lamL (bar c) = lamL c) (hwbar : ∀ c ∈ M, w (bar c) = w c) :
    ∑ c ∈ M, g c * conj (u c) * w c = ε * ∑ c ∈ M, lamL c * g c * w c := by
  sorry

/-- In a field with `q²` elements, `q` odd, `-1` is a `(q + 1)`-th power. -/
theorem neg_one_eq_pow_succ {F : Type*} [Field F] [Fintype F] {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hcard : Fintype.card F = q ^ 2) :
    ∃ y : F, y ^ (q + 1) = -1 := by
  sorry

/-- **`χ(-1) = 1`** for a character with `χ⁴ = 1` on a field with `q²` elements, `q ≡ 3 (mod 4)`. -/
theorem char_neg_one {F : Type*} [Field F] [Fintype F] {p : ℕ} (hcard : Fintype.card F = p ^ 2)
    (hp4 : p % 4 = 3) {χ : MulChar F ℂ}
    (hχ : χ ^ 4 = 1) : χ (-1) = 1 := by
  sorry

/-- **The Gauss sum at an inert prime is real.** For a field `F` with `q²` elements, `q ≡ 3 (mod 4)`
its characteristic, a character `χ` with `χ⁴ = 1`, and an additive character `ψ` invariant under
the Frobenius, `conj(g(χ, ψ)) = g(χ, ψ)`. -/
theorem star_gaussSum_inert {F : Type*} [Field F] [Fintype F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ 2) (hp4 : p % 4 = 3)
    {χ : MulChar F ℂ} (hχ : χ ^ 4 = 1) {ψ : AddChar F ℂ} (hψ : ∀ x, ψ (x ^ p) = ψ x) :
    star (gaussSum χ ψ) = gaussSum χ ψ := by
  sorry

/-- **`g̃(-q)² = 1`.** For `χ ≠ 1` and `ψ` primitive, `(g(χ, ψ)/q)² = 1`. -/
theorem gaussSum_inert_sq {F : Type*} [Field F] [Fintype F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ 2) (hp4 : p % 4 = 3)
    {χ : MulChar F ℂ} (hχ : χ ^ 4 = 1) (hχ1 : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ∀ x, ψ (x ^ p) = ψ x) (hprim : ψ.IsPrimitive) :
    (gaussSum χ ψ / p) ^ 2 = 1 := by
  sorry

end SignCollapse

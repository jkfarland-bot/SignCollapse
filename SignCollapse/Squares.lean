module

public import SignCollapse.Sieve

@[expose] public section

/-!
# Squares of quartic Gauss sums, and the Liouville twist

Abstract hypotheses, as in QuarticPairing. A function `G` on squarefree moduli, indexed by the
finite sets `S` of their prime factors, with `G ∅ = 1`, `G({π})² = -u_π` at each prime, and twisted
multiplicativity `G(insert π S) = σ · G({π}) G(S)` with a symbol `σ` of square `1`:

* `sq_of_twisted_mul'`: `G(S)² = (-1)^{|S|} ∏_{π ∈ S} u_π`; with `u_π = π/|π|` this is
  `g̃(c)² = λ_L(c) c/|c|`, `λ_L(c) = (-1)^{ω(c)}`.

For one squarefree modulus, with `g(c)² = λ u n`, `λ = ±1`, `|u| = 1`, `n > 0`, and the twist rule
`g(ν, c) = r̄ g(c)` with `r⁴ = 1`:

* `liouville_pointwise'`: `g(ν, c) ū = λ r² conj(g(ν, c))`, where `r² = (ν/c)₂`.

Over a finite set of moduli closed under an involution `c ↦ c̄` that preserves `λ` and the weights,
with `conj(g(c)) = ε g(c̄)`:

* `liouville_series'`: `∑_c g(c) ū_c w_c = ε ∑_c λ(c) g(c) w_c`.
-/

noncomputable section

namespace SignCollapse

open ComplexConjugate

/-- **Squares under twisted multiplicativity.** -/
theorem sq_of_twisted_mul' {P : Type*} [DecidableEq P] (G : Finset P → ℂ) (u : P → ℂ)
    (σ : P → Finset P → ℂ) (h0 : G ∅ = 1) (hp : ∀ π, G {π} ^ 2 = -u π)
    (hσ : ∀ π S, σ π S ^ 2 = 1)
    (hmul : ∀ π S, π ∉ S → G (insert π S) = σ π S * G {π} * G S) (S : Finset P) :
    G S ^ 2 = (-1) ^ S.card * ∏ π ∈ S, u π := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert π S hπ ih =>
    rw [hmul π S hπ, Finset.card_insert_of_notMem hπ, Finset.prod_insert hπ, mul_pow, mul_pow,
      hσ, hp, ih, pow_succ]
    ring

/-- **The Liouville twist, at one modulus.** -/
theorem liouville_pointwise' (g gν u r : ℂ) (lamL n : ℝ) (hlam : lamL = 1 ∨ lamL = -1) (hu : ‖u‖ = 1)
    (hn : 0 < n) (hg : g ^ 2 = lamL * u * n) (hr : r ^ 4 = 1) (htw : gν = conj r * g) :
    gν * conj u = lamL * r ^ 2 * conj gν := by
  have hlam2 : (lamL : ℂ) ^ 2 = 1 := by rcases hlam with h | h <;> simp [h]
  have huu : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have hr1 : ‖r‖ = 1 := by
    have : ‖r‖ ^ 4 = 1 := by rw [← norm_pow, hr, norm_one]
    have h0 : 0 ≤ ‖r‖ := norm_nonneg r
    nlinarith [sq_nonneg (‖r‖ - 1), sq_nonneg (‖r‖ + 1), sq_nonneg (‖r‖ ^ 2 - 1)]
  have hrr : r * conj r = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr1]; simp
  have hgg : g * conj g = n := by
    have h1 : ‖g‖ ^ 2 = n := by
      have := congrArg (fun z : ℂ => ‖z‖) hg
      simp only [norm_pow, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs] at this
      rcases hlam with h | h <;> simp [h, abs_of_pos hn] at this <;> exact this
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  have hg0 : g ≠ 0 := by
    intro h; rw [h, zero_mul] at hgg; exact hn.ne' (by exact_mod_cast hgg.symm)
  have hcu : conj u = lamL * n / g ^ 2 := by
    rw [hg]
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hlam0 : (lamL : ℂ) ≠ 0 := by rcases hlam with h | h <;> simp [h]
    field_simp
    linear_combination huu
  have hcg : conj g = n / g := by
    field_simp; rw [mul_comm]; exact hgg
  have hr3 : conj r = r ^ 3 := by
    have hr0 : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
    have : conj r = 1 / r := by field_simp; rw [mul_comm]; exact hrr
    rw [this]; field_simp; rw [← hr]
  rw [htw, map_mul, Complex.conj_conj, hcu, hcg, hr3]
  field_simp

/-- **The Liouville twist of the series.** -/
theorem liouville_series' {ι : Type*} (M : Finset ι) (bar : ι → ι)
    (hbar : ∀ c ∈ M, bar c ∈ M) (hinv : ∀ c ∈ M, bar (bar c) = c)
    (g u : ι → ℂ) (lamL n w : ι → ℝ) (ε : ℂ)
    (hlam : ∀ c ∈ M, lamL c = 1 ∨ lamL c = -1) (hu : ∀ c ∈ M, ‖u c‖ = 1) (hn : ∀ c ∈ M, 0 < n c)
    (hg : ∀ c ∈ M, g c ^ 2 = lamL c * u c * n c)
    (hconj : ∀ c ∈ M, conj (g c) = ε * g (bar c))
    (hlambar : ∀ c ∈ M, lamL (bar c) = lamL c) (hwbar : ∀ c ∈ M, w (bar c) = w c) :
    ∑ c ∈ M, g c * conj (u c) * w c = ε * ∑ c ∈ M, lamL c * g c * w c := by
  have hpt : ∀ c ∈ M, g c * conj (u c) = lamL c * conj (g c) := by
    intro c hc
    have := liouville_pointwise' (g c) (g c) (u c) 1 (lamL c) (n c) (hlam c hc) (hu c hc) (hn c hc)
      (hg c hc) (by norm_num) (by simp)
    simpa using this
  calc ∑ c ∈ M, g c * conj (u c) * w c
      = ∑ c ∈ M, ε * ((lamL (bar c) : ℂ) * g (bar c) * w (bar c)) := by
        refine Finset.sum_congr rfl (fun c hc => ?_)
        rw [hpt c hc, hconj c hc, hlambar c hc, hwbar c hc]; ring
    _ = ε * ∑ c ∈ M, lamL c * g c * w c := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_nbij' bar bar hbar hbar hinv hinv (fun c _ => rfl)

end SignCollapse

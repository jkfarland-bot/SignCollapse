module

public import SignCollapse.Squares

@[expose] public section

/-!
# The degree-two case: Gauss sums at inert primes

For an inert prime `q ≡ 3 (mod 4)` of `Z[i]`, `Z[i]/(q)` is a field with `q²` elements, the quartic
residue symbol is a multiplicative character `χ` with `χ⁴ = 1`, and the additive character of
`g₄(1, -q)` is `d ↦ e(-Tr(d)/q)`, which is invariant under the Frobenius `d ↦ d^q`. In that setting:

* `neg_one_eq_pow_succ'`: `-1 = y^{q+1}` for some `y` (the norm map onto `F_q^×` reaches `-1`);
* `char_neg_one'`: `χ(-1) = 1`;
* `star_gaussSum_inert'`: the Gauss sum is real, `conj(g(χ, ψ)) = g(χ, ψ)`;
* `gaussSum_inert_sq'`: for `χ ≠ 1` and `ψ` primitive, `(g(χ, ψ)/q)² = 1`.

So `g̃(-q) = ±1` and `g̃(-q)² = 1 = -c/|c|` at `c = -q`: the hypothesis of `sq_of_twisted_mul` at the
primes of degree two.
-/

noncomputable section

namespace SignCollapse

/-- In a field with `q²` elements, `q` odd, `-1` is a `(q + 1)`-th power. -/
theorem neg_one_eq_pow_succ' {F : Type*} [Field F] [Fintype F] {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hcard : Fintype.card F = q ^ 2) :
    ∃ y : F, y ^ (q + 1) = -1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  obtain ⟨k, rfl⟩ := hq
  have hq1 : 1 ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  set N := (2 * k + 1) ^ 2 - 1 with hN
  have hN2 : N = 2 * (k * (2 * k + 2)) := by rw [hN]; ring_nf; omega
  set z : Fˣ := g ^ (k * (2 * k + 2)) with hz
  have hz2 : z ^ 2 = 1 := by
    rw [hz, ← pow_mul, show k * (2 * k + 2) * 2 = N by rw [hN2]; ring, ← hord, pow_orderOf_eq_one]
  have hz1 : z ≠ 1 := by
    rw [hz]
    apply pow_ne_one_of_lt_orderOf
    · have : 1 ≤ k := by omega
      positivity
    · rw [hord, hN2]
      have : 1 ≤ k := by omega
      have : 0 < k * (2 * k + 2) := by positivity
      omega
  have hzF : ((z : Fˣ) : F) = -1 := by
    have h := (mul_self_eq_one_iff (a := ((z : Fˣ) : F))).mp (by
      rw [← Units.val_mul, ← sq, hz2, Units.val_one])
    rcases h with h | h
    · exact absurd (Units.ext h) hz1
    · exact h
  refine ⟨((g ^ k : Fˣ) : F), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← hzF, hz,
    show k * (2 * k + 1 + 1) = k * (2 * k + 2) by ring]

lemma char_pow_four {F : Type*} [Field F] {χ : MulChar F ℂ} (hχ : χ ^ 4 = 1) {x : F} (hx : x ≠ 0) :
    χ x ^ 4 = 1 := by
  rw [← MulChar.pow_apply' χ (by norm_num), hχ, MulChar.one_apply (Ne.isUnit hx)]

/-- **`χ(-1) = 1`** for a character with `χ⁴ = 1` on a field with `q²` elements, `q ≡ 3 (mod 4)`. -/
theorem char_neg_one' {F : Type*} [Field F] [Fintype F] {p : ℕ} (hcard : Fintype.card F = p ^ 2)
    (hp4 : p % 4 = 3) {χ : MulChar F ℂ}
    (hχ : χ ^ 4 = 1) : χ (-1) = 1 := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp3 : 3 ≤ p := by omega
  obtain ⟨y, hy⟩ := neg_one_eq_pow_succ' hodd hp3 hcard
  have hy0 : y ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hy; exact one_ne_zero (neg_eq_zero.mp hy.symm)
  obtain ⟨m, hm⟩ : ∃ m, p + 1 = 4 * m := ⟨(p + 1) / 4, by omega⟩
  rw [← hy, map_pow, hm, pow_mul, char_pow_four hχ hy0, one_pow]

/-- **The Gauss sum at an inert prime is real.** For a field `F` with `q²` elements, `q ≡ 3 (mod 4)`
its characteristic, a character `χ` with `χ⁴ = 1`, and an additive character `ψ` invariant under
the Frobenius, `conj(g(χ, ψ)) = g(χ, ψ)`. -/
theorem star_gaussSum_inert' {F : Type*} [Field F] [Fintype F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ 2) (hp4 : p % 4 = 3)
    {χ : MulChar F ℂ} (hχ : χ ^ 4 = 1) {ψ : AddChar F ℂ} (hψ : ∀ x, ψ (x ^ p) = ψ x) :
    star (gaussSum χ ψ) = gaussSum χ ψ := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  have hfrob : Function.Bijective (fun x : F => x ^ p) :=
    Finite.injective_iff_bijective.mp (frobenius_inj F p)
  have hneg : Function.Bijective (fun x : F => -x) := (Equiv.neg F).bijective
  have hpt : ∀ x : F, χ⁻¹ x * ψ⁻¹ x = χ (x ^ p) * ψ (-(x ^ p)) := by
    intro x
    rw [MulChar.inv_apply', AddChar.inv_apply, ← hψ (-x), hodd.neg_pow]
    congr 1
    by_cases hx : x = 0
    · subst hx; rw [inv_zero, zero_pow hp.out.ne_zero]
    · have h4 := char_pow_four hχ hx
      have hu : χ x ≠ 0 := by intro h; rw [h] at h4; norm_num at h4
      have h1 : χ x⁻¹ * χ x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx, map_one]
      have h3 : χ x ^ 3 * χ x = 1 := by rw [← h4]; ring
      have hinv : χ x⁻¹ = χ x ^ 3 := mul_right_cancel₀ hu (h1.trans h3.symm)
      rw [hinv, map_pow, hm, pow_add, pow_mul, h4, one_pow, one_mul]
  rw [star_gaussSum_eq, gaussSum]
  simp_rw [hpt]
  rw [hfrob.sum_comp (fun y => χ y * ψ (-y)),
    ← hneg.sum_comp (fun y => χ y * ψ (-y)), gaussSum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [neg_neg]
  rw [show -z = -1 * z by ring, map_mul, char_neg_one' hcard (by omega) hχ, one_mul]

/-- **`g̃(-q)² = 1`.** For `χ ≠ 1` and `ψ` primitive, `(g(χ, ψ)/q)² = 1`. -/
theorem gaussSum_inert_sq' {F : Type*} [Field F] [Fintype F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ 2) (hp4 : p % 4 = 3)
    {χ : MulChar F ℂ} (hχ : χ ^ 4 = 1) (hχ1 : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ∀ x, ψ (x ^ p) = ψ x) (hprim : ψ.IsPrimitive) :
    (gaussSum χ ψ / p) ^ 2 = 1 := by
  have h := gaussSum_mul_gaussSum_eq_card hχ1 hprim
  rw [← star_gaussSum_eq, star_gaussSum_inert' hcard hp4 hχ hψ, hcard] at h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [div_pow, ← sq] at *
  rw [h]; push_cast; field_simp

end SignCollapse

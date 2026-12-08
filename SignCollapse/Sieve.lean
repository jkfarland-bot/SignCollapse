module

public import SignCollapse.Primary

@[expose] public section

/-!
# The sieve factor

After the signs cancel, the residue at level `α`, a product of distinct primes `π` with norms
`n_π`, is `∏_π (1 - n_π⁻²)⁻¹ · N(α)⁻¹ · ∑_{d ∣ α} μ(d) N(d)⁻¹ · ψ_β(ν)`. With the divisors of a
squarefree `α` indexed by the subsets of its prime factors:

* `mobius_sum'`: `∑_{T ⊆ S} (-1)^{|T|} ∏_{π ∈ T} n_π⁻¹ = ∏_{π ∈ S} (1 - n_π⁻¹)`;
* `sieve_factor'`: `∏_π (1 - n_π⁻²)⁻¹ · ∑_{T ⊆ S} (-1)^{|T|} ∏_{π ∈ T} n_π⁻¹ = ∏_π (1 + n_π⁻¹)⁻¹`.
-/

noncomputable section

namespace SignCollapse

/-- The Möbius sum over the divisors of a squarefree element, indexed by subsets of its primes. -/
theorem mobius_sum' {ι : Type*} [DecidableEq ι] (S : Finset ι) (n : ι → ℝ) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ π ∈ T, (n π)⁻¹ = ∏ π ∈ S, (1 - (n π)⁻¹) := by
  rw [show (∏ π ∈ S, (1 - (n π)⁻¹)) = ∏ π ∈ S, (1 + (-(n π)⁻¹)) by
    simp only [sub_eq_add_neg], Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finset.prod_neg]

/-- **The sieve factor.** For norms `n_π > 1`,
`∏_π (1 - n_π⁻²)⁻¹ ∑_{T ⊆ S} (-1)^{|T|} ∏_{π ∈ T} n_π⁻¹ = ∏_π (1 + n_π⁻¹)⁻¹`. -/
theorem sieve_factor' {ι : Type*} [DecidableEq ι] (S : Finset ι) (n : ι → ℝ)
    (hn : ∀ π ∈ S, 1 < n π) :
    (∏ π ∈ S, (1 - (n π)⁻¹ ^ 2)⁻¹) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ π ∈ T, (n π)⁻¹ =
      ∏ π ∈ S, (1 + (n π)⁻¹)⁻¹ := by
  rw [mobius_sum', ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun π hπ => ?_)
  have h1 : (n π)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hn π hπ)
  have h0 : 0 < (n π)⁻¹ := inv_pos.mpr (by linarith [hn π hπ])
  have ha : 1 - (n π)⁻¹ ≠ 0 := by linarith
  have hb : 1 + (n π)⁻¹ ≠ 0 := by linarith
  rw [show 1 - (n π)⁻¹ ^ 2 = (1 - (n π)⁻¹) * (1 + (n π)⁻¹) by ring, mul_inv,
    mul_comm (1 - (n π)⁻¹)⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one]

end SignCollapse

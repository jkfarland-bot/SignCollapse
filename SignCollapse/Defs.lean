module

public import Mathlib

@[expose] public section

/-!
# Definitions

* `lam3 = (1 + i)^3 = -2 + 2i` and `oneLam3 = 1 + λ³ = -1 + 2i`.
* `Primary x`: `x ≡ 1 (mod λ³)`.
* `quarter x = (N(x) - 1)/4` and `e x = [N(x) ≡ 5 (mod 8)]` in `ZMod 2`.
* `C x y = ((N(x) - 1)/4) ((N(y) - 1)/4)`, the exponent in the signs of the residue formula.
* `collapseExp α β d d'`: the total exponent, modulo `2`, of the signs attached to a divisor `d` of
  `α = d d'` in the residue formula at level `α` and class `β`.
-/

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

end SignCollapse

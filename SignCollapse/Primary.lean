module

public import SignCollapse.Defs

@[expose] public section

/-!
# Primary Gaussian integers and the sign collapse

* `primary_iff'`: `x ≡ 1 (mod λ³)` iff `Re x` is odd, `Im x` is even and `Re x + Im x ≡ 1 (mod 4)`.
* `norm_mod_four'`, `norm_mod_eight'`: a primary `x` has `N(x) ≡ 1 (mod 4)`, so `N(x) ≡ 1` or `5 (mod 8)`.
* `quarter_eq_e'`: `(N(x) - 1)/4 ≡ e(x) (mod 2)`.
* `primary_mul'`, `e_mul'`: primary elements are closed under products, and `e` is additive on them.
* `class_dichotomy'`: a primary `x` is `≡ 1 (mod 4)` with `e(x) = 0` or `≡ 1 + λ³ (mod 4)` with
  `e(x) = 1`.
* `sign_collapse'`: the four signs attached to every divisor cancel, in both classes.
* `class_return'`: both branches return the class `β`.
-/

noncomputable section

namespace SignCollapse

lemma re_mul' (x y : GaussianInt) : (x * y).re = x.re * y.re - x.im * y.im := by
  rw [Zsqrtd.re_mul]; ring

lemma im_mul' (x y : GaussianInt) : (x * y).im = x.re * y.im + x.im * y.re := Zsqrtd.im_mul x y

lemma norm_eq (x : GaussianInt) : x.norm = x.re * x.re + x.im * x.im := by
  rw [Zsqrtd.norm_def]; ring

/-- **Primary elements in coordinates.** -/
theorem primary_iff' (x : GaussianInt) :
    Primary x ↔ x.re % 2 = 1 ∧ x.im % 2 = 0 ∧ (x.re + x.im) % 4 = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrArg Zsqrtd.re hw
    have h2 := congrArg Zsqrtd.im hw
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one, re_mul', im_mul',
      lam3] at h1 h2
    omega
  · rintro ⟨ha, hb, hab⟩
    refine ⟨⟨(x.im / 2 - (x.re - 1) / 2) / 2, (-(x.re - 1) / 2 - x.im / 2) / 2⟩, ?_⟩
    ext
    · simp only [Zsqrtd.re_sub, Zsqrtd.re_one, re_mul', lam3]; omega
    · simp only [Zsqrtd.im_sub, Zsqrtd.im_one, im_mul', lam3]; omega

lemma norm_form {x : GaussianInt} (hx : Primary x) :
    ∃ k m : ℤ, x.norm = 4 * (k * (k + 1) + m * m) + 1 ∧ x.im = 2 * m := by
  obtain ⟨ha, hb, -⟩ := (primary_iff' x).mp hx
  obtain ⟨k, hk⟩ : ∃ k, x.re = 2 * k + 1 := ⟨x.re / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, x.im = 2 * m := ⟨x.im / 2, by omega⟩
  refine ⟨k, m, ?_, hm⟩
  rw [norm_eq, hk, hm]; ring

/-- `N(x) ≡ 1 (mod 4)` for primary `x`. -/
theorem norm_mod_four' {x : GaussianInt} (hx : Primary x) : x.norm % 4 = 1 := by
  obtain ⟨k, m, h, -⟩ := norm_form hx
  rw [h]; omega

/-- `N(x) ≡ 1` or `5 (mod 8)` for primary `x`. -/
theorem norm_mod_eight' {x : GaussianInt} (hx : Primary x) : x.norm % 8 = 1 ∨ x.norm % 8 = 5 := by
  have := norm_mod_four' hx; omega

lemma quarter_cast_of_mod_four {n : ℤ} (hn : n % 4 = 1) :
    (((n - 1) / 4 : ℤ) : ZMod 2) = if n % 8 = 5 then 1 else 0 := by
  rw [← ZMod.intCast_mod ((n - 1) / 4) 2]
  split_ifs with h
  · rw [show ((n - 1) / 4) % ((2 : ℕ) : ℤ) = 1 by omega]; rfl
  · rw [show ((n - 1) / 4) % ((2 : ℕ) : ℤ) = 0 by omega]; rfl

/-- `(N(x) - 1)/4 ≡ e(x) (mod 2)` for primary `x`. -/
theorem quarter_eq_e' {x : GaussianInt} (hx : Primary x) : ((quarter x : ℤ) : ZMod 2) = e x := by
  exact quarter_cast_of_mod_four (norm_mod_four' hx)

/-- `e(x)` is `Im x / 2` modulo `2`. -/
theorem e_eq_im' {x : GaussianInt} (hx : Primary x) : e x = ((x.im / 2 : ℤ) : ZMod 2) := by
  obtain ⟨k, m, h, hm⟩ := norm_form hx
  have hk : Even (k * (k + 1)) := Int.even_mul_succ_self k
  obtain ⟨r, hr⟩ := hk
  rw [← quarter_eq_e' hx, quarter, h, hm, Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [show 4 * (k * (k + 1) + m * m) + 1 - 1 = 4 * (k * (k + 1) + m * m) by ring,
    Int.mul_ediv_cancel_left _ (by norm_num), hr]
  push_cast
  rw [show ((r : ZMod 2) + r) = 2 * r by ring, show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have : ∀ z : ZMod 2, z * z = z := by decide
  exact this _

/-- Primary elements are closed under multiplication. -/
theorem primary_mul' {x y : GaussianInt} (hx : Primary x) (hy : Primary y) : Primary (x * y) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨u + v + lam3 * u * v, ?_⟩
  rw [show x = 1 + lam3 * u by rw [← hu]; ring, show y = 1 + lam3 * v by rw [← hv]; ring]
  ring

lemma quarter_mul_of_mod_four {n m : ℤ} (hn : n % 4 = 1) (hm : m % 4 = 1) :
    (((n * m - 1) / 4 : ℤ) : ZMod 2) = (((n - 1) / 4 : ℤ) : ZMod 2) + (((m - 1) / 4 : ℤ) : ZMod 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = 4 * s + 1 := ⟨n / 4, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 1 := ⟨m / 4, by omega⟩
  rw [show (4 * s + 1) * (4 * t + 1) - 1 = 4 * (4 * s * t + s + t) by ring,
    show 4 * s + 1 - 1 = 4 * s by ring, show 4 * t + 1 - 1 = 4 * t by ring]
  simp only [Int.mul_ediv_cancel_left _ (show (4 : ℤ) ≠ 0 by norm_num)]
  push_cast
  rw [show (4 : ZMod 2) = 0 from rfl]; ring

/-- `e(xy) = e(x) + e(y)` for primary `x`, `y`. -/
theorem e_mul' {x y : GaussianInt} (hx : Primary x) (hy : Primary y) : e (x * y) = e x + e y := by
  rw [← quarter_eq_e' hx, ← quarter_eq_e' hy, ← quarter_eq_e' (primary_mul' hx hy), quarter, quarter,
    quarter, Zsqrtd.norm_mul]
  exact quarter_mul_of_mod_four (norm_mod_four' hx) (norm_mod_four' hy)

lemma dvd4_iff (z : GaussianInt) : (4 : GaussianInt) ∣ z ↔ 4 ∣ z.re ∧ 4 ∣ z.im := by
  have := Zsqrtd.intCast_dvd (d := -1) 4 z
  simpa using this

/-- **The two classes.** A primary `x` is `≡ 1 (mod 4)` with `e(x) = 0`, or `≡ 1 + λ³ (mod 4)` with
`e(x) = 1`. -/
theorem class_dichotomy' {x : GaussianInt} (hx : Primary x) :
    (e x = 0 ∧ (4 : GaussianInt) ∣ x - 1) ∨ (e x = 1 ∧ (4 : GaussianInt) ∣ x - oneLam3) := by
  rw [e_eq_im' hx]
  obtain ⟨ha, hb, hab⟩ := (primary_iff' x).mp hx
  rcases (show (x.im / 2) % 2 = 0 ∨ (x.im / 2) % 2 = 1 by omega) with h | h
  · left
    refine ⟨?_, ?_⟩
    · rw [← ZMod.intCast_mod]; norm_num [h]
    · rw [dvd4_iff]; simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one]; omega
  · right
    refine ⟨?_, ?_⟩
    · rw [← ZMod.intCast_mod]; norm_num [h]
    · rw [dvd4_iff]; simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, oneLam3]; omega

lemma congr_mul {x y c c' : GaussianInt} (hx : (4 : GaussianInt) ∣ x - c)
    (hy : (4 : GaussianInt) ∣ y - c') : (4 : GaussianInt) ∣ x * y - c * c' := by
  have : x * y - c * c' = (x - c) * y + c * (y - c') := by ring
  rw [this]
  exact dvd_add (hx.mul_right _) (hy.mul_left _)

lemma congr_trans {x y z : GaussianInt} (h1 : (4 : GaussianInt) ∣ x - y)
    (h2 : (4 : GaussianInt) ∣ y - z) : (4 : GaussianInt) ∣ x - z := by
  have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this

/-- **The sign collapse.** For primary `β`, `d`, `d'` and `α = d d'`, the four signs attached to
the divisor `d` in the residue formula at level `α` and class `β` multiply to `1`. -/
theorem sign_collapse' {β d d' : GaussianInt} (hβ : Primary β) (hd : Primary d)
    (hd' : Primary d') : collapseExp (d * d') β d d' = 0 := by
  have hα := primary_mul' hd hd'
  unfold collapseExp C
  push_cast
  rw [quarter_eq_e' hd, quarter_eq_e' hα,
    quarter_eq_e' (primary_mul' (primary_mul' hd hα) hβ), quarter_eq_e' (primary_mul' hd hα),
    quarter_eq_e' (primary_mul' hα hβ), e_mul' (primary_mul' hd hα) hβ, e_mul' hd hα, e_mul' hα hβ,
    e_mul' hd hd']
  generalize e d = a, e d' = b, e β = c
  revert a b c
  decide

/-- **Both branches return the class.** With `α = d d'`: if `e(d') = 0` then `dαβ ≡ β (mod 4)`,
and if `e(d') = 1` then `(1 + λ³) dαβ ≡ β (mod 4)`. -/
theorem class_return' {β d d' : GaussianInt} (hβ : Primary β) (hd : Primary d)
    (hd' : Primary d') :
    (e d' = 0 → (4 : GaussianInt) ∣ d * (d * d') * β - β) ∧
      (e d' = 1 → (4 : GaussianInt) ∣ oneLam3 * (d * (d * d') * β) - β) := by
  have hrefl : (4 : GaussianInt) ∣ oneLam3 - oneLam3 := by simp
  have conc : ∀ z : GaussianInt, z.re % 4 = 0 → z.im % 4 = 0 → (4 : GaussianInt) ∣ z := by
    intro z h1 h2; rw [dvd4_iff]; omega
  have key : ∀ cd cd' cb : GaussianInt, (4 : GaussianInt) ∣ d - cd → (4 : GaussianInt) ∣ d' - cd' →
      (4 : GaussianInt) ∣ β - cb → ∀ t : GaussianInt,
      (4 : GaussianInt) ∣ t * (cd * (cd * cd') * cb) - cb →
      (4 : GaussianInt) ∣ t * (d * (d * d') * β) - β := by
    intro cd cd' cb h1 h2 h3 t ht
    have hm : (4 : GaussianInt) ∣ t * (d * (d * d') * β) - t * (cd * (cd * cd') * cb) :=
      congr_mul (by simp) (congr_mul (congr_mul h1 (congr_mul h1 h2)) h3)
    have h3' : (4 : GaussianInt) ∣ cb - β := by
      rw [← neg_sub]; exact (dvd_neg).mpr h3
    exact congr_trans (congr_trans hm ht) h3'
  rcases class_dichotomy' hd with ⟨-, hcd⟩ | ⟨-, hcd⟩ <;>
  rcases class_dichotomy' hβ with ⟨-, hcb⟩ | ⟨-, hcb⟩ <;>
  rcases class_dichotomy' hd' with ⟨he, hcd'⟩ | ⟨he, hcd'⟩ <;>
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  first
  | (rw [he] at h; exact absurd h (by decide))
  | (have := key _ _ _ hcd hcd' hcb 1 (conc _ (by decide) (by decide)); simpa using this)
  | exact key _ _ _ hcd hcd' hcb oneLam3 (conc _ (by decide) (by decide))

end SignCollapse

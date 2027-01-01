module

public import SchubertCounting.SkewFields.CostOrder
public import SchubertCounting.SkewFields.Deletion
public import SchubertCounting.SkewFields.MNSeriesInv

/-! # The group `F × ℤ` and the field `K₀ = k((z))`

This file sets up the group `F × ℤ` and the field `K₀ = k((z))` of Laurent series.

* `SkewFields.Laurent k` is `K₀ = k((z))`: series on `ℤ` (written multiplicatively, `z` the
  generator) with well-ordered support. It is a field (`SkewFields.Laurent.instField`), since a
  series ring on a commutative ordered group with commutative coefficients is commutative.
* `SkewFields.ExtGroup ι a` is `F × ℤ`, where `[w] z^j` is ordered first by `ρ_a(w) + j` and then
  by the Magnus order of `[w]`. This is a two-sided invariant total order, since fixing both
  comparisons fixes `j`. `SkewFields.ExtGroup.proj` is the projection to `F` with the inclusion
  as section and the central factor `ℤ` as kernel, so that the deletion identity applies.
* `SkewFields.MNSeries.embDomain` transports series along an injective monotone homomorphism of
  ordered groups; it is a ring homomorphism. In particular `SkewFields.ExtGroup.zEmb` embeds
  `K₀` as the series supported on the central factor.
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Set Function NCSeries

namespace MNSeries

section Comm

variable {G R : Type*} [CommGroup G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  [CommRing R]

/-- Series on a commutative ordered group with commutative coefficients commute. -/
theorem mul_comm_of_comm (f g : MNSeries G R) : f * g = g * f := by
  ext a
  rw [coeff_mul, coeff_mul_right]
  refine finsum_congr fun x => ?_
  rw [mul_comm (f.coeff x), mul_comm x⁻¹ a]

end Comm

section EmbDomain

variable {H G R : Type*} [Group H] [LinearOrder H] [Group G] [LinearOrder G] [Ring R]

/-- The series on `G` with the coefficients of `f` transported along `φ`. -/
def embDomain (φ : H →* G) (hφ : Injective φ) (hm : Monotone φ) (f : MNSeries H R) :
    MNSeries G R :=
  ⟨extend φ f.coeff 0, (f.isPWO_support.image_of_monotone hm).mono fun g hg => by
    by_contra h
    refine hg (extend_apply' _ _ _ fun ⟨x, hx⟩ => h ⟨x, ?_, hx⟩)
    rw [mem_support, ← hφ.extend_apply f.coeff 0, hx]
    exact hg⟩

variable (φ : H →* G) (hφ : Injective φ) (hm : Monotone φ)

/-- The transported series has the coefficient of `f` at `x` at the image `φ x`. -/
theorem coeff_embDomain (f : MNSeries H R) (x : H) :
    (embDomain φ hφ hm f).coeff (φ x) = f.coeff x :=
  hφ.extend_apply _ _ x

/-- The transported series vanishes outside the image of `φ`. -/
theorem coeff_embDomain_of_notMem (f : MNSeries H R) {g : G} (hg : g ∉ range φ) :
    (embDomain φ hφ hm f).coeff g = 0 :=
  extend_apply' _ _ _ fun ⟨x, hx⟩ => hg ⟨x, hx⟩

variable [MulLeftMono H] [MulRightMono H] [MulLeftMono G] [MulRightMono G]

/-- Transport along an injective monotone homomorphism is a ring homomorphism. -/
def embDomainHom : MNSeries H R →+* MNSeries G R where
  toFun := embDomain φ hφ hm
  map_one' := by
    ext g
    by_cases hg : g ∈ range φ
    · obtain ⟨x, rfl⟩ := hg
      rw [coeff_embDomain, coeff_one, coeff_one]
      simp only [(map_eq_one_iff φ hφ)]
    · rw [coeff_embDomain_of_notMem _ _ _ _ hg, coeff_one, ite_eq_right_iff.mpr]
      intro h1; exact absurd ⟨1, by rw [map_one, h1]⟩ hg
  map_mul' f f' := by
    ext g
    have key : ∀ c : G, ∑ᶠ x, (embDomain φ hφ hm f).coeff x *
        (embDomain φ hφ hm f').coeff (x⁻¹ * c) = ∑ᶠ y, (embDomain φ hφ hm f).coeff (φ y) *
        (embDomain φ hφ hm f').coeff ((φ y)⁻¹ * c) := fun c => by
      rw [← finsum_mem_range (f := fun x => (embDomain φ hφ hm f).coeff x *
        (embDomain φ hφ hm f').coeff (x⁻¹ * c)) hφ, finsum_mem_def, indicator_eq_self.mpr]
      intro x hx
      by_contra h
      apply hx
      change _ * _ = 0
      rw [coeff_embDomain_of_notMem _ _ _ _ h, zero_mul]
    rw [coeff_mul, key]
    by_cases hg : g ∈ range φ
    · obtain ⟨y, rfl⟩ := hg
      rw [coeff_embDomain, coeff_mul]
      refine finsum_congr fun x => ?_
      rw [coeff_embDomain, ← map_inv, ← map_mul, coeff_embDomain]
    · rw [coeff_embDomain_of_notMem _ _ _ _ hg]
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
      rw [coeff_embDomain_of_notMem _ _ _ _ (g := (φ x)⁻¹ * g), mul_zero]
      rintro ⟨y, hy⟩
      exact hg ⟨x * y, by rw [map_mul, hy, mul_inv_cancel_left]⟩
  map_zero' := by
    ext g
    by_cases hg : g ∈ range φ
    · obtain ⟨y, rfl⟩ := hg
      rw [coeff_embDomain]; rfl
    · rw [coeff_embDomain_of_notMem _ _ _ _ hg]; rfl
  map_add' f f' := by
    ext g
    by_cases hg : g ∈ range φ
    · obtain ⟨y, rfl⟩ := hg
      rw [coeff_add, coeff_embDomain, coeff_embDomain, coeff_embDomain, coeff_add]
    · rw [coeff_add, coeff_embDomain_of_notMem _ _ _ _ hg, coeff_embDomain_of_notMem _ _ _ _ hg,
        coeff_embDomain_of_notMem _ _ _ _ hg, add_zero]

/-- The ring homomorphism `embDomainHom` is `embDomain`. -/
theorem embDomainHom_apply (f : MNSeries H R) :
    embDomainHom φ hφ hm f = embDomain φ hφ hm f := rfl

end EmbDomain

end MNSeries

/-- The field `K₀ = k((z))`: series on `ℤ` with well-ordered support. -/
abbrev Laurent (k : Type*) [Field k] := MNSeries (Multiplicative ℤ) k

/-- The Laurent series `k((z))` form a field. -/
instance Laurent.instField (k : Type*) [Field k] : Field (Laurent k) :=
  { (inferInstance : DivisionRing (Laurent k)) with
    mul_comm := MNSeries.mul_comm_of_comm }

variable {ι : Type*}

/-- The group `F × ℤ`, with `[w] z^j` ordered first by `ρ_a(w) + j` and then by the
Magnus order of `[w]`. -/
def ExtGroup (ι : Type*) (_a : ι → ℤ) := FreeGroup ι × Multiplicative ℤ

namespace ExtGroup

variable {a : ι → ℤ}

/-- The group structure of the product group `F × ℤ`. -/
instance : Group (ExtGroup ι a) := inferInstanceAs (Group (FreeGroup ι × Multiplicative ℤ))

/-- The identification with the product group. -/
def toProd : ExtGroup ι a ≃* FreeGroup ι × Multiplicative ℤ := MulEquiv.refl _

/-- The element `[w] z^j`. -/
def mk (a : ι → ℤ) (w : FreeGroup ι) (j : ℤ) : ExtGroup ι a :=
  toProd.symm (w, Multiplicative.ofAdd j)

/-- The free group coordinate. -/
def word (g : ExtGroup ι a) : FreeGroup ι := (toProd g).1

/-- The exponent of the central generator `z`. -/
def zexp (g : ExtGroup ι a) : ℤ := Multiplicative.toAdd (toProd g).2

/-- The free group coordinate of `[w] z^j` is `w`. -/
@[simp] theorem word_mk (w : FreeGroup ι) (j : ℤ) : word (mk a w j) = w := rfl

/-- The exponent of `z` in `[w] z^j` is `j`. -/
@[simp] theorem zexp_mk (w : FreeGroup ι) (j : ℤ) : zexp (mk a w j) = j := rfl

/-- Every element is `[w] z^j` for its coordinates. -/
@[simp] theorem mk_word_zexp (g : ExtGroup ι a) : mk a (word g) (zexp g) = g := rfl

/-- The free group coordinate is multiplicative. -/
theorem word_mul (g h : ExtGroup ι a) : word (g * h) = word g * word h := rfl

/-- The exponent of `z` is additive. -/
theorem zexp_mul (g h : ExtGroup ι a) : zexp (g * h) = zexp g + zexp h := rfl

/-- Elements of `F × ℤ` are equal exactly when both coordinates are. -/
theorem ext_iff' {g h : ExtGroup ι a} : g = h ↔ word g = word h ∧ zexp g = zexp h := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← mk_word_zexp g, ← mk_word_zexp h, h1, h2]

/-- The total value `ρ_a(w) + j` of `[w] z^j`. -/
def val (g : ExtGroup ι a) : ℤ := rho a (word g) + zexp g

/-- The total value is additive. -/
theorem val_mul (g h : ExtGroup ι a) : val (g * h) = val g + val h := by
  simp only [val, word_mul, zexp_mul, rho_mul]; ring

/-- The projection `F × ℤ → F`, with the inclusion of `F` as section; its kernel is the central
factor. -/
def proj (a : ι → ℤ) : FreeProj ι (ExtGroup ι a) where
  π := ⟨⟨word, rfl⟩, word_mul⟩
  σ := ⟨⟨fun w => mk a w 0, rfl⟩, fun w w' => ext_iff'.mpr ⟨rfl, by simp [zexp_mul]⟩⟩
  π_σ _ := rfl
  central g hg h := ext_iff'.mpr ⟨by
    change word g * word h = word h * word g
    rw [show word g = 1 from hg, one_mul, mul_one], by simp only [zexp_mul]; ring⟩

/-- The projection to `F` is the free group coordinate. -/
theorem proj_π (g : ExtGroup ι a) : (proj a).π g = word g := rfl

/-- The section of the projection sends `w` to `[w] z⁰`. -/
theorem proj_σ (w : FreeGroup ι) : (proj a).σ w = mk a w 0 := rfl

/-- The central factor `z ↦ [1] z`. -/
def zHom (a : ι → ℤ) : Multiplicative ℤ →* ExtGroup ι a :=
  ⟨⟨fun j => mk a 1 (Multiplicative.toAdd j), rfl⟩, fun j j' => ext_iff'.mpr ⟨by
    simp [word_mul], by simp [zexp_mul]⟩⟩

/-- The central factor sends `z^j` to `[1] z^j`. -/
theorem zHom_apply (j : Multiplicative ℤ) : zHom a j = mk a 1 (Multiplicative.toAdd j) := rfl

/-- The central factor is injective. -/
theorem zHom_injective : Injective (zHom a) := fun j j' h => by
  have := congrArg zexp h
  simpa [zHom_apply] using this

variable [LinearOrder ι] [WellFoundedLT ι]

/-- The comparison key: the total value, then the Magnus expansion of the free coordinate. -/
def key (g : ExtGroup ι a) : Lex (ℤ × Lex (NCMonomial ι → ℤ)) :=
  toLex (val g, toLexSeries (magnusSeries (word g)))

omit [WellFoundedLT ι] in
/-- Elements of `F × ℤ` are determined by their comparison keys. -/
theorem key_injective : Injective (key (a := a)) := fun g h e => by
  have e1 := congrArg (fun p => (ofLex p).1) e
  have e2 := congrArg (fun p => (ofLex p).2) e
  simp only [key, ofLex_toLex] at e1 e2
  have hw : word g = word h := magnusSeries_injective (toLexSeries_injective e2)
  refine ext_iff'.mpr ⟨hw, ?_⟩
  simp only [val, hw] at e1
  omega

/-- The order on `F × ℤ`: by total value, then by the Magnus order of the free coordinate. -/
noncomputable instance : LinearOrder (ExtGroup ι a) :=
  LinearOrder.lift' key key_injective

/-- Comparison in `F × ℤ`: first by total value, then by the Magnus expansions of the free
coordinates. -/
theorem lt_iff (g h : ExtGroup ι a) : g < h ↔ val g < val h ∨
    val g = val h ∧ toLexSeries (magnusSeries (word g)) < toLexSeries (magnusSeries (word h)) :=
  Prod.Lex.toLex_lt_toLex (x := (val g, toLexSeries (magnusSeries (word g))))
    (y := (val h, toLexSeries (magnusSeries (word h))))

/-- The order on `F × ℤ` is invariant under left multiplication. -/
theorem mul_lt_mul_left_of_lt {g h : ExtGroup ι a} (k : ExtGroup ι a) (hgh : g < h) :
    k * g < k * h := by
  rw [lt_iff] at hgh ⊢
  simp only [val_mul, word_mul, magnusSeries_mul, add_lt_add_iff_left, add_right_inj]
  rcases hgh with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, toLexSeries_mul_left_lt (magnusSeries_coeff_nil _) h2⟩

/-- The order on `F × ℤ` is invariant under right multiplication. -/
theorem mul_lt_mul_right_of_lt {g h : ExtGroup ι a} (k : ExtGroup ι a) (hgh : g < h) :
    g * k < h * k := by
  rw [lt_iff] at hgh ⊢
  simp only [val_mul, word_mul, magnusSeries_mul, add_lt_add_iff_right, add_left_inj]
  rcases hgh with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, toLexSeries_mul_right_lt (magnusSeries_coeff_nil _) h2⟩

/-- The order on `F × ℤ` is invariant under left multiplication. -/
instance instMulLeftMono : MulLeftMono (ExtGroup ι a) :=
  ⟨fun k _ _ hgh => hgh.lt_or_eq.elim (fun h => (mul_lt_mul_left_of_lt k h).le)
    (fun h => h ▸ le_rfl)⟩

/-- The order on `F × ℤ` is invariant under right multiplication. -/
instance instMulRightMono : MulRightMono (ExtGroup ι a) :=
  ⟨fun k _ _ hgh => hgh.lt_or_eq.elim (fun h => (mul_lt_mul_right_of_lt k h).le)
    (fun h => h ▸ le_rfl)⟩

/-- The central factor is strictly monotone. -/
theorem zHom_strictMono : StrictMono (zHom a) := fun j j' h => by
  rw [lt_iff]
  left
  simpa [val, zHom_apply] using h

variable (k : Type*) [Field k]

/-- The embedding of `K₀ = k((z))` into `k((F × ℤ))` as the series on the central factor. -/
def zEmb (a : ι → ℤ) : Laurent k →+* MNSeries (ExtGroup ι a) k :=
  MNSeries.embDomainHom (zHom a) zHom_injective zHom_strictMono.monotone

/-- The embedded Laurent series `c` has coefficient `c(z^j)` at `[1] z^j` and zero elsewhere. -/
theorem coeff_zEmb_mk (c : Laurent k) (w : FreeGroup ι) (j : ℤ) :
    (zEmb k a c).coeff (mk a w j) = if w = 1 then c.coeff (Multiplicative.ofAdd j) else 0 := by
  split_ifs with hw
  · subst hw
    exact MNSeries.coeff_embDomain _ zHom_injective zHom_strictMono.monotone c
      (Multiplicative.ofAdd j)
  · refine MNSeries.coeff_embDomain_of_notMem _ zHom_injective zHom_strictMono.monotone c ?_
    rintro ⟨x, hx⟩
    have := congrArg word hx
    rw [zHom_apply, word_mk, word_mk] at this
    exact hw this.symm

end ExtGroup

end SkewFields

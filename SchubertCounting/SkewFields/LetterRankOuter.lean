module

public import SchubertCounting.SkewFields.LetterRankSeries

/-! # Last-letter rank with an outer Laurent variable

Word coefficients and deletion are taken separately in each outer coefficient.
Their outer supports lie inside the support of the given outer series, so no
well-ordering assumption on the union of the inner word supports is needed.
-/

@[expose] public section

namespace SkewFields

noncomputable section

namespace MNSeries

variable {H R T : Type*} [LinearOrder H] [AddCommGroup R] [AddCommGroup T]

/-- Apply an additive map coefficientwise, keeping the same outer order. -/
def mapCoeffAdd (A : R →+ T) : MNSeries H R →+ MNSeries H T where
  toFun f := ⟨fun h => A (f.coeff h), f.isPWO_support.mono fun h hh hz =>
    Function.mem_support.mp hh (by rw [hz, map_zero])⟩
  map_zero' := by
    apply MNSeries.ext
    funext h
    exact A.map_zero
  map_add' f g := by
    apply MNSeries.ext
    funext h
    exact A.map_add (f.coeff h) (g.coeff h)

/-- The coefficients of the additive map of series. -/
theorem coeff_mapCoeffAdd (A : R →+ T) (f : MNSeries H R) (h : H) :
    (mapCoeffAdd A f).coeff h = A (f.coeff h) := rfl

end MNSeries

namespace MNSeries

variable {H E S T : Type*} [Group H] [LinearOrder H] [MulLeftMono H] [MulRightMono H]
  [Ring E] [Ring S] [Ring T]

/-- A left coefficient-linear additive map stays left-linear on outer series. -/
theorem mapCoeffAdd_left_mul (φ : E →+* S) (ψ : E →+* T) (A : S →+ T)
    (hA : ∀ c f, A (φ c * f) = ψ c * A f) (c : MNSeries H E) (f : MNSeries H S) :
    mapCoeffAdd A (mapCoeffHom φ c * f) = mapCoeffHom ψ c * mapCoeffAdd A f := by
  apply MNSeries.ext
  funext h
  rw [coeff_mapCoeffAdd, coeff_mul, coeff_mul,
    A.map_finsum (finite_mulTerms (mapCoeffHom φ c) f h)]
  exact finsum_congr fun j => by simp only [coeff_mapCoeffHom, coeff_mapCoeffAdd, hA]

end MNSeries

namespace LetterCoefficients

variable {E S ι G H : Type*} [DivisionRing E] [DivisionRing S] [Group G] [DecidableEq ι]
  [Group H] [LinearOrder H] [MulLeftMono H] [MulRightMono H]
  {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}

/-- Put an outer group of values around a word-coefficient expansion. -/
def outer (F : LetterCoefficients φ P word) :
    LetterCoefficients (MNSeries.mapCoeffHom (G := H) φ) P (MNSeries.C.toMonoidHom.comp word) where
  coeff g := MNSeries.mapCoeffAdd (F.coeff g)
  del g := MNSeries.mapCoeffAdd (F.del g)
  ext h := MNSeries.ext (funext fun j => F.ext fun g => congrArg (fun f => f.coeff j) (h g))
  coeff_left g c f := by
    have hid : MNSeries.mapCoeffHom (RingHom.id E) c = c := MNSeries.ext (funext fun _ => rfl)
    have h := MNSeries.mapCoeffAdd_left_mul φ (RingHom.id E) (F.coeff g) (F.coeff_left g) c f
    rw [hid] at h
    exact h
  coeff_word g h f := by
    apply MNSeries.ext
    funext j
    change F.coeff g ((f * MNSeries.C (word h)).coeff j) = F.coeff (g * h⁻¹) (f.coeff j)
    rw [MNSeries.C_apply, MNSeries.coeff_mul_single, inv_one, mul_one, F.coeff_word]
  coeff_del g i f := by
    apply MNSeries.ext
    funext j
    rw [MNSeries.coeff_mapCoeffAdd, MNSeries.coeff_mapCoeffAdd, F.coeff_del]
    split_ifs <;> rfl
  del_left i c f := MNSeries.mapCoeffAdd_left_mul φ φ (F.del i) (F.del_left i) c f
  del_letter i j f := by
    apply MNSeries.ext
    funext h
    change F.del i ((MNSeries.C (word (P.letter (j, true))) * f).coeff h) =
      ((MNSeries.C (word (P.letter (j, true))) * MNSeries.mapCoeffAdd (F.del i) f) +
      if j = i then MNSeries.mapCoeffHom φ (MNSeries.mapCoeffAdd (F.coeff 1) f) else 0).coeff h
    simp only [MNSeries.coeff_add, MNSeries.C_apply, MNSeries.coeff_single_mul, inv_one,
      one_mul, MNSeries.coeff_mapCoeffAdd, F.del_letter]
    split_ifs <;> rfl
  commute i c := by
    change MNSeries.C (word (P.letter (i, true))) * MNSeries.mapCoeffHom φ c =
      MNSeries.mapCoeffHom φ c * MNSeries.C (word (P.letter (i, true)))
    apply MNSeries.ext
    funext h
    simp only [MNSeries.C_apply, MNSeries.coeff_single_mul, MNSeries.coeff_mul_single,
      inv_one, one_mul, mul_one, MNSeries.coeff_mapCoeffHom]
    exact (F.commute i (c.coeff h)).eq

end LetterCoefficients

variable {E ι m n : Type*} [DivisionRing E] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype ι] [Fintype m] [Fintype n]

/-- The affine rank formula when the coefficients themselves are Laurent series. -/
theorem letterNullity_outer (a : ι → ℤ)
    (C : Option ι → Matrix m n (MNSeries (Multiplicative ℤ) E)) :
    IsGreatest {d : ℤ | ∃ U : Submodule (MNSeries (Multiplicative ℤ) E)ᵐᵒᵖ
      (n → MNSeries (Multiplicative ℤ) E),
      d = Module.finrank (MNSeries (Multiplicative ℤ) E)ᵐᵒᵖ U -
        Module.finrank (MNSeries (Multiplicative ℤ) E)ᵐᵒᵖ (divisionPencilImage C U)}
      (rightNullity (((LetterCoefficients.costSeries a).outer (H := Multiplicative ℤ)).pencil C)) :=
  ((LetterCoefficients.costSeries a).outer (H := Multiplicative ℤ)).isGreatest_nullity C

end

end SkewFields

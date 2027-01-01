module

public import SchubertCounting.Paper.CountingGaussTransferSeriesVal
public import SchubertCounting.SkewFields.LetterRankOuter

/-!
# Splitting a division ring coefficientwise in a central series

A splitting representation of the coefficient division ring extends to
series. If the representation is injective, its least entry value is
the leading exponent of the original series.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix Set Function

section Split

variable {G D E ι : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
variable [Ring D] [Ring E] [Fintype ι] [DecidableEq ι]

/-- The entry in row `i` and column `j` of a matrix, as an additive map. -/
def entryAddHom (i j : ι) : Matrix ι ι E →+ E where
  toFun M := M i j
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The matrix of series obtained by applying a ring homomorphism into matrices to each
coefficient. -/
def splitSeries (φ : D →+* Matrix ι ι E) (f : MNSeries G D) :
    Matrix ι ι (MNSeries G E) :=
  fun i j => MNSeries.mapCoeffAdd ((entryAddHom i j).comp φ.toAddMonoidHom) f

omit [Group G] [MulLeftMono G] [MulRightMono G] in
private theorem coeff_splitSeries (φ : D →+* Matrix ι ι E) (f : MNSeries G D)
    (i j : ι) (a : G) : (splitSeries φ f i j).coeff a = φ (f.coeff a) i j := rfl

private theorem coeff_series_sum {α : Type*} (s : Finset α) (f : α → MNSeries G E) (a : G) :
    (∑ x ∈ s, f x).coeff a = ∑ x ∈ s, (f x).coeff a :=
  map_sum (MNSeries.coeffHom a) f s

/-- Splitting a series into a matrix of series is multiplicative. -/
theorem splitSeries_mul (φ : D →+* Matrix ι ι E) (f g : MNSeries G D) :
    splitSeries φ (f * g) = splitSeries φ f * splitSeries φ g := by
  classical
  apply Matrix.ext
  intro i j
  apply MNSeries.ext
  funext a
  have hF := finite_factorizations f.isPWO_support g.isPWO_support a
  let S := hF.toFinset
  have hz (x : G) (hx : x ∉ S) : f.coeff x = 0 ∨ g.coeff (x⁻¹ * a) = 0 := by
    by_contra! hh
    exact hx (hF.mem_toFinset.mpr hh)
  have hf :
      (∑ᶠ x : G, f.coeff x * g.coeff (x⁻¹ * a)) =
        ∑ x ∈ S, f.coeff x * g.coeff (x⁻¹ * a) := by
    apply finsum_eq_sum_of_support_subset
    intro x hx
    by_contra h
    apply hx
    change f.coeff x * g.coeff (x⁻¹ * a) = 0
    rcases hz x h with h | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]
  have hg (k : ι) :
      (∑ᶠ x : G, φ (f.coeff x) i k * φ (g.coeff (x⁻¹ * a)) k j) =
        ∑ x ∈ S, φ (f.coeff x) i k * φ (g.coeff (x⁻¹ * a)) k j := by
    apply finsum_eq_sum_of_support_subset
    intro x hx
    by_contra h
    apply hx
    change φ (f.coeff x) i k * φ (g.coeff (x⁻¹ * a)) k j = 0
    rcases hz x h with h | h
    · rw [h, map_zero, Matrix.zero_apply, zero_mul]
    · rw [h, map_zero, Matrix.zero_apply, mul_zero]
  rw [coeff_splitSeries, Matrix.mul_apply, coeff_series_sum, coeff_mul, hf, map_sum,
    Matrix.sum_apply]
  simp only [coeff_mul, coeff_splitSeries, hg, map_mul, Matrix.mul_apply]
  exact Finset.sum_comm

/-- A representation of the coefficient ring extends to the same matrix
representation over series. -/
noncomputable def splitSeriesHom (φ : D →+* Matrix ι ι E) :
    MNSeries G D →+* Matrix ι ι (MNSeries G E) where
  toFun := splitSeries φ
  map_mul' := splitSeries_mul φ
  map_add' f g := by
    apply Matrix.ext
    intro i j
    apply MNSeries.ext
    funext a
    simp only [coeff_splitSeries, coeff_add, map_add, Matrix.add_apply]
  map_zero' := by
    apply Matrix.ext
    intro i j
    apply MNSeries.ext
    funext a
    simp only [coeff_splitSeries, coeff_zero, map_zero, Matrix.zero_apply]
  map_one' := by
    apply Matrix.ext
    intro i j
    apply MNSeries.ext
    funext a
    by_cases ha : a = 1 <;> by_cases hij : i = j <;>
      simp [coeff_splitSeries, coeff_one, Matrix.one_apply, ha, hij]

/-- The coefficients of the split series are the entries of the split coefficients. -/
@[simp] theorem coeff_splitSeriesHom (φ : D →+* Matrix ι ι E) (f : MNSeries G D)
    (i j : ι) (a : G) : (splitSeriesHom φ f i j).coeff a = φ (f.coeff a) i j :=
  coeff_splitSeries φ f i j a

end Split

section Leading

variable {Γ D E ι : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable [DivisionRing D] [DivisionRing E] [Fintype ι] [DecidableEq ι]

/-- A lower bound for the value of a series bounds all entries of its split
representation. -/
theorem leadingVal_le_splitSeriesHom (φ : D →+* Matrix ι ι E)
    (f : MNSeries (Multiplicative Γ) D) (i j : ι) :
    leadingVal f ≤ leadingVal (splitSeriesHom φ f i j) := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hh : splitSeriesHom φ f i j = 0
  · simp [hh]
  have hc := order_mem_support hh
  rw [coeff_splitSeriesHom] at hc
  have hd : f.coeff (splitSeriesHom φ f i j).order ≠ 0 :=
    fun h => hc (by rw [h, map_zero, Matrix.zero_apply])
  have ho : f.order ≤ (splitSeriesHom φ f i j).order := order_le hd
  rw [leadingVal_apply_of_ne hf, leadingVal_apply_of_ne hh]
  exact WithTop.coe_le_coe.mpr ho

/-- For a nonzero series, some split entry attains its value. -/
theorem exists_splitSeriesHom_leadingVal_eq (φ : D →+* Matrix ι ι E) (hφ : Injective φ)
    {f : MNSeries (Multiplicative Γ) D} (hf : f ≠ 0) :
    ∃ i j, leadingVal (splitSeriesHom φ f i j) = leadingVal f := by
  have hMat : φ (f.coeff f.order) ≠ 0 :=
    (map_ne_zero_iff φ hφ).mpr (order_mem_support hf)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hMat
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  have hh : (splitSeriesHom φ f i j).coeff f.order ≠ 0 := by
    rw [coeff_splitSeriesHom]
    exact hj
  have hn : splitSeriesHom φ f i j ≠ 0 := by
    intro he
    rw [he, coeff_zero] at hh
    exact hh rfl
  refine ⟨i, j, le_antisymm ?_ (leadingVal_le_splitSeriesHom φ f i j)⟩
  have ho : (splitSeriesHom φ f i j).order ≤ f.order := order_le hh
  rw [leadingVal_apply_of_ne hf, leadingVal_apply_of_ne hn]
  exact WithTop.coe_le_coe.mpr ho

end Leading

end Counting.GaussSeries

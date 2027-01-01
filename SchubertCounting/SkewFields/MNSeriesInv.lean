module

public import SchubertCounting.SkewFields.MNSeriesMul
public import Mathlib.Algebra.Algebra.Defs

/-! # Malcev–Neumann series: the division ring

Let `G` be a group with a two-sided invariant total order.

* If the support of `r` lies strictly above the identity, the geometric series `∑_{j ≥ 0} r^j` is
  defined (each coefficient is a finite sum, by Higman's lemma) and is a two-sided inverse of
  `1 - r` (`SkewFields.MNSeries.geom_mul_one_sub`).
* Factoring the least term out of a nonzero series reduces inversion to this case, so `R((G))` is
  a division ring when `R` is (`SkewFields.MNSeries.instDivisionRing`).
* Over a field `k`, `k((G))` is a `k`-algebra with `k` central.

The least element of the support, `SkewFields.MNSeries.order`, carries the first term of the series.
-/

@[expose] public section

noncomputable section

namespace SkewFields

namespace MNSeries

open Set Function Pointwise

variable {G R : Type*} [Group G] [LinearOrder G]

section Order

variable [Zero R]

open scoped Classical in
/-- The least element of the support of a series (the group element of its first term); `1` for
the zero series. -/
def order (f : MNSeries G R) : G :=
  if h : (support f.coeff).Nonempty then f.isPWO_support.isWF.min h else 1

/-- A nonzero series has a nonzero coefficient at its least element. -/
theorem order_mem_support {f : MNSeries G R} (hf : f ≠ 0) : f.coeff f.order ≠ 0 := by
  have h : (support f.coeff).Nonempty := by
    by_contra h
    exact hf (MNSeries.ext (funext fun a => not_not.mp fun ha => h ⟨a, ha⟩))
  rw [order, dite_eq_left h]
  exact f.isPWO_support.isWF.min_mem h

/-- The least element of the support lies below every element of the support. -/
theorem order_le {f : MNSeries G R} {a : G} (ha : f.coeff a ≠ 0) : f.order ≤ a := by
  have h : (support f.coeff).Nonempty := ⟨a, ha⟩
  rw [order, dite_eq_left h]
  exact f.isPWO_support.isWF.min_le h ha

end Order

/-- Finite sets of pairs, fibred over the first coordinate. -/
theorem finite_of_fibers_fst {α β : Type*} {s : Set (α × β)} {t : Set α} (ht : t.Finite)
    {u : α → Set β} (hu : ∀ a ∈ t, (u a).Finite) (hs : ∀ p ∈ s, p.1 ∈ t ∧ p.2 ∈ u p.1) :
    s.Finite := by
  refine (ht.biUnion fun a ha => Set.Finite.prod (finite_singleton a) (hu a ha)).subset ?_
  intro p hp
  obtain ⟨h1, h2⟩ := hs p hp
  exact mem_biUnion h1 ⟨rfl, h2⟩

variable [MulLeftMono G] [MulRightMono G]

section Geometric

variable [Ring R]

/-- The support of `r ^ j` consists of products of `j` elements of the support of `r`. -/
theorem support_pow_subset (r : MNSeries G R) (j : ℕ) :
    support (r ^ j).coeff ⊆ listProds (support r.coeff) j := by
  induction j with
  | zero =>
    intro a ha
    rw [mem_support, pow_zero, coeff_one] at ha
    have : a = 1 := by by_contra h; exact ha (ite_eq_right h)
    exact ⟨[], rfl, by simp, by simp [this]⟩
  | succ j ih =>
    intro a ha
    rw [pow_succ'] at ha
    obtain ⟨x, hx, y, hy, rfl⟩ := support_mul_subset _ _ ha
    obtain ⟨l, hl, hls, rfl⟩ := ih hy
    refine ⟨x :: l, by simp [hl], fun z hz => ?_, by simp⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact hls z hz

/-- A series is positive if its support lies strictly above the identity. -/
def IsPositive (r : MNSeries G R) : Prop := ∀ x ∈ support r.coeff, 1 < x

variable {r : MNSeries G R}

/-- For a positive series `r`, each coefficient is nonzero for only finitely many powers of `r`. -/
theorem finite_pow_support (hr : r.IsPositive) (a : G) :
    (support fun j => (r ^ j).coeff a).Finite :=
  (finite_lengths_of_prod_eq r.isPWO_support hr a).subset fun j hj => support_pow_subset r j hj

/-- For a positive series `r`, the products of elements of the support form a well-ordered set. -/
theorem isPWO_listProds_support (hr : r.IsPositive) :
    (⋃ j, listProds (support r.coeff) j).IsPWO :=
  isPWO_listProds r.isPWO_support fun x hx => (hr x hx).le

/-- The geometric series `∑_{j ≥ 0} r^j` of a positive series. -/
def geom (r : MNSeries G R) (hr : r.IsPositive) : MNSeries G R :=
  ⟨fun a => ∑ᶠ j, (r ^ j).coeff a, (isPWO_listProds_support hr).mono fun a ha => by
    obtain ⟨j, hj⟩ : ∃ j, (r ^ j).coeff a ≠ 0 := by
      by_contra h
      exact ha (finsum_eq_zero_of_forall_eq_zero fun j => not_not.mp fun hj => h ⟨j, hj⟩)
    exact mem_iUnion.mpr ⟨j, support_pow_subset r j hj⟩⟩

/-- The coefficients of the geometric series `∑_j r^j` are the finite sums of those of the powers.
-/
theorem coeff_geom (hr : r.IsPositive) (a : G) :
    (geom r hr).coeff a = ∑ᶠ j, (r ^ j).coeff a := rfl

/-- `r (∑_j r^j) = ∑_j r^j - 1`. -/
theorem mul_geom (hr : r.IsPositive) : r * geom r hr = geom r hr - 1 := by
  ext a
  rw [coeff_mul, coeff_sub, coeff_geom, ← pow_zero r, ← finsum_nat_succ _ (finite_pow_support hr a)]
  simp_rw [coeff_geom]
  have e : ∀ x, r.coeff x * ∑ᶠ j, (r ^ j).coeff (x⁻¹ * a) =
      ∑ᶠ j, r.coeff x * (r ^ j).coeff (x⁻¹ * a) := fun x =>
    mul_finsum' _ _ (finite_pow_support hr _)
  simp_rw [e]
  rw [finsum_comm_of_finite]
  · refine finsum_congr fun j => ?_
    rw [pow_succ', coeff_mul]
  refine finite_of_fibers_fst (t := {x | x ∈ support r.coeff ∧
      x⁻¹ * a ∈ ⋃ j, listProds (support r.coeff) j})
    (finite_factorizations r.isPWO_support (isPWO_listProds_support hr) a)
    (u := fun x => support fun j => (r ^ j).coeff (x⁻¹ * a))
    (fun x _ => finite_pow_support hr _) ?_
  rintro ⟨x, j⟩ hxj
  simp only [mem_support, uncurry_apply_pair] at hxj
  exact ⟨⟨left_ne_zero_of_mul hxj, mem_iUnion.mpr
    ⟨j, support_pow_subset r j (right_ne_zero_of_mul hxj)⟩⟩, right_ne_zero_of_mul hxj⟩

/-- `(∑_j r^j) r = ∑_j r^j - 1`. -/
theorem geom_mul (hr : r.IsPositive) : geom r hr * r = geom r hr - 1 := by
  ext a
  rw [coeff_mul_right, coeff_sub, coeff_geom, ← pow_zero r,
    ← finsum_nat_succ _ (finite_pow_support hr a)]
  simp_rw [coeff_geom]
  have e : ∀ y, (∑ᶠ j, (r ^ j).coeff (a * y⁻¹)) * r.coeff y =
      ∑ᶠ j, (r ^ j).coeff (a * y⁻¹) * r.coeff y := fun y =>
    finsum_mul' _ _ (finite_pow_support hr _)
  simp_rw [e]
  rw [finsum_comm_of_finite]
  · refine finsum_congr fun j => ?_
    rw [pow_succ, coeff_mul_right]
  have hfin := (finite_factorizations (isPWO_listProds_support hr) r.isPWO_support a).image
    (fun x => x⁻¹ * a)
  refine finite_of_fibers_fst hfin (u := fun y => support fun j => (r ^ j).coeff (a * y⁻¹))
    (fun y _ => finite_pow_support hr _) ?_
  rintro ⟨y, j⟩ hyj
  simp only [mem_support, uncurry_apply_pair] at hyj
  refine ⟨⟨a * y⁻¹, ⟨mem_iUnion.mpr ⟨j, support_pow_subset r j (left_ne_zero_of_mul hyj)⟩,
    by simpa using right_ne_zero_of_mul hyj⟩, by group⟩, left_ne_zero_of_mul hyj⟩

/-- `∑ r^j` is a left inverse of `1 - r`. -/
theorem geom_mul_one_sub (hr : r.IsPositive) : geom r hr * (1 - r) = 1 := by
  rw [mul_sub, mul_one, geom_mul, sub_sub_cancel]

end Geometric

section DivisionRing

variable [DivisionRing R]

/-- The normalized series `c⁻¹ [x₀]⁻¹ f`, where `c [x₀]` is the first term of `f`. -/
def normalize (f : MNSeries G R) : MNSeries G R :=
  single f.order⁻¹ (f.coeff f.order)⁻¹ * f

/-- For a nonzero series `f`, the series `1 - c⁻¹ [x₀]⁻¹ f` is positive. -/
theorem isPositive_one_sub_normalize {f : MNSeries G R} (hf : f ≠ 0) :
    (1 - normalize f).IsPositive := by
  intro a ha
  rw [mem_support, coeff_sub, normalize, coeff_single_mul, inv_inv] at ha
  by_cases h1 : a = 1
  · subst h1
    rw [mul_one, coeff_one_one, inv_mul_cancel₀ (order_mem_support hf), sub_self] at ha
    exact absurd rfl ha
  · rw [coeff_one, ite_eq_right h1, zero_sub, neg_ne_zero] at ha
    have hle := order_le (right_ne_zero_of_mul ha)
    exact lt_of_le_of_ne (by simpa using hle) (Ne.symm h1)

open scoped Classical in
/-- The inverse of a series: `(∑_j r^j) c⁻¹ [x₀]⁻¹` with `r = 1 - c⁻¹ [x₀]⁻¹ f`, where `c [x₀]` is
the first term of `f`; `0` for the zero series. -/
protected def inv (f : MNSeries G R) : MNSeries G R :=
  if hf : f = 0 then 0 else
    geom (1 - normalize f) (isPositive_one_sub_normalize hf) *
      single f.order⁻¹ (f.coeff f.order)⁻¹

/-- The inverse is a left inverse of a nonzero series. -/
theorem inv_mul_cancel' {f : MNSeries G R} (hf : f ≠ 0) : MNSeries.inv f * f = 1 := by
  rw [MNSeries.inv, dite_eq_right hf, mul_assoc, ← normalize]
  have h := geom_mul_one_sub (isPositive_one_sub_normalize hf)
  rwa [sub_sub_cancel] at h

/-- The inverse is a right inverse of a nonzero series. -/
theorem mul_inv_cancel' {f : MNSeries G R} (hf : f ≠ 0) : f * MNSeries.inv f = 1 := by
  have hb : MNSeries.inv f ≠ 0 := fun h => by
    have := inv_mul_cancel' hf
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have hc := inv_mul_cancel' hb
  have key : MNSeries.inv (MNSeries.inv f) = f := by
    calc MNSeries.inv (MNSeries.inv f)
        = MNSeries.inv (MNSeries.inv f) * (MNSeries.inv f * f) := by
          rw [inv_mul_cancel' hf, mul_one]
      _ = f := by rw [← mul_assoc, hc, one_mul]
  calc f * MNSeries.inv f = MNSeries.inv (MNSeries.inv f) * MNSeries.inv f := by rw [key]
    _ = 1 := hc

/-- Malcev–Neumann series over a division ring form a division ring. -/
instance instDivisionRing : DivisionRing (MNSeries G R) where
  __ := instRing
  inv := MNSeries.inv
  mul_inv_cancel _ hf := mul_inv_cancel' hf
  inv_zero := by rw [MNSeries.inv, dite_eq_left rfl]
  exists_pair_ne := exists_pair_ne _
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

end DivisionRing

section Algebra

variable {k : Type*} [Field k]

/-- Malcev–Neumann series over a field `k` are a `k`-algebra, with `k` as the constant series. -/
instance instAlgebra : Algebra k (MNSeries G k) where
  toSMul := inferInstance
  algebraMap := C
  commutes' c f := by
    ext a
    simp only [C_apply]
    rw [coeff_single_mul, coeff_mul_single]
    simp [mul_comm]
  smul_def' c f := by
    ext a
    rw [C_apply, coeff_single_mul]
    simp

/-- A constant `c` is the single term `c` at the identity. -/
theorem algebraMap_apply (c : k) : algebraMap k (MNSeries G k) c = single 1 c := rfl

end Algebra

end MNSeries

end SkewFields

end

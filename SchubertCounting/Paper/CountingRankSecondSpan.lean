module

public import SchubertCounting.Paper.CountingRankSecondSub

/-!
# `𝔻_K` is spanned over `𝔻` by the constants

For a finite extension `K ⊇ k` with a `k`-basis `b`, every element of `𝔻_K` is
`Φ(d) = ∑_j b_j d_j` with unique `d_j ∈ 𝔻` (`exists_spanD`, `spanD_injective`). Uniqueness is
read off the coefficients: the coefficient of `Φ(d)` at a group element is `∑_j b_j d_j(w)` with
`d_j(w) ∈ k`. The set of values of `Φ` is a division subring (left multiplication by a nonzero
value is an injective, hence bijective, right `𝔻`-linear map of the coordinates) containing the
constants and the letters, so it is all of `𝔻_K`.

This is used in the descent of the smallest maximizing subspace: in the group series embedding,
each entry of its basis has coefficients fixed by the automorphisms.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k : Type*} [Field k] {r : ℕ} {K : Type*} [Field K] [Algebra k K]

/-- Every division subring of `𝔻_K` containing the constants and the letters is everything. -/
theorem mem_of_gens (T : Subfield (SkewD K r)) (hc : ∀ c, constD K r c ∈ T)
    (hl : ∀ i, letterD K r i ∈ T) (x : SkewD K r) : x ∈ T := by
  have h : rationalClosure K (Fin r) 0 ≤ T.map (rationalClosure K (Fin r) 0).subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨constD K r c, hc c, rfl⟩
    · exact ⟨letterD K r i, hl i, rfl⟩
  obtain ⟨y, hy, hxy⟩ := h x.2
  rwa [show y = x from Subtype.ext hxy] at hy

/-- Coefficients of an extended element. -/
theorem coeff_extendD (d : SkewD k r) (g : CostGroup (Fin r) 0) :
    (extendD K r d).1.coeff g = algebraMap k K (d.1.coeff g) := rfl

/-- Coefficients of a constant multiple. -/
theorem coeff_constD_mul (c : K) (y : SkewD K r) (g : CostGroup (Fin r) 0) :
    (constD K r c * y).1.coeff g = c * y.1.coeff g := by
  change (algebraMap K (SeriesField K (Fin r) 0) c * y.1).coeff g = _
  rw [MNSeries.algebraMap_apply, MNSeries.coeff_single_mul, inv_one, one_mul]

/-- Constants are central in `𝔻_K`. -/
theorem constD_mul_swap (c : K) (y : SkewD K r) : constD K r c * y = y * constD K r c :=
  Subtype.ext (Algebra.commutes c y.1)

omit [Algebra k K] in
/-- Coefficients of a finite sum of series. -/
theorem coeff_sum_series {α : Type*} (s : Finset α) (f : α → SeriesField K (Fin r) 0)
    (g : CostGroup (Fin r) 0) : (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MNSeries.coeff_add, ih]

variable {m : ℕ} (b : Module.Basis (Fin m) k K)

/-- `Φ(d) = ∑_j b_j d_j`. -/
noncomputable def spanD (r : ℕ) (d : Fin m → SkewD k r) : SkewD K r :=
  ∑ j, constD K r (b j) * extendD K r (d j)

/-- Coefficients of `Φ(d)`. -/
theorem coeff_spanD (d : Fin m → SkewD k r) (g : CostGroup (Fin r) 0) :
    (spanD b r d).1.coeff g = ∑ j, algebraMap k K ((d j).1.coeff g) * b j := by
  have : (spanD b r d).1 = ∑ j, (constD K r (b j) * extendD K r (d j)).1 :=
    map_sum (rationalClosure K (Fin r) 0).subtype _ _
  rw [this, coeff_sum_series]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_constD_mul, coeff_extendD, mul_comm]

/-- **`Φ` is injective** (the `b_j` are independent over `k` and the `d_j` have coefficients in
`k`). -/
theorem spanD_injective : Function.Injective (spanD b r) := by
  intro d d' h
  have hsub : spanD b r (d - d') = 0 := by
    simp only [spanD, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext j
  rw [← sub_eq_zero]
  refine Subtype.ext (MNSeries.ext (funext fun g => ?_))
  have hg := congrArg (fun x : SkewD K r => x.1.coeff g) hsub
  simp only [coeff_spanD] at hg
  have hli := (Fintype.linearIndependent_iff.mp b.linearIndependent)
    (fun j => ((d - d') j).1.coeff g) (by
      simpa only [Algebra.smul_def, ZeroMemClass.coe_zero, MNSeries.coeff_zero] using hg)
  simpa using hli j

/-- `Φ` is additive. -/
theorem spanD_add (d e : Fin m → SkewD k r) : spanD b r (d + e) = spanD b r d + spanD b r e := by
  simp only [spanD, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- The combination of the zero column is zero. -/
theorem spanD_zero : spanD b r (0 : Fin m → SkewD k r) = 0 := by
  simp [spanD]

/-- The combination of columns is additive over finite sums. -/
theorem spanD_sum {α : Type*} (s : Finset α) (f : α → Fin m → SkewD k r) :
    spanD b r (∑ a ∈ s, f a) = ∑ a ∈ s, spanD b r (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spanD_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, spanD_add, ih]

/-- `Φ` is right `𝔻`-linear. -/
theorem spanD_mul_ext (d : Fin m → SkewD k r) (a : SkewD k r) :
    spanD b r d * extendD K r a = spanD b r fun j => d j * a := by
  simp only [spanD, Finset.sum_mul, map_mul, mul_assoc]

/-- Left multiplication by an extended element. -/
theorem ext_mul_spanD (a : SkewD k r) (d : Fin m → SkewD k r) :
    extendD K r a * spanD b r d = spanD b r fun j => a * d j := by
  simp only [spanD, Finset.mul_sum, map_mul, ← mul_assoc, (constD_mul_swap _ _).symm]

/-- Constants are values of `Φ`. -/
theorem constD_eq_spanD (c : K) :
    constD K r c = spanD b r fun j => constD k r (b.repr c j) := by
  conv_lhs => rw [← b.sum_repr c]
  simp only [spanD, map_sum, extendD_constD, Algebra.smul_def, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [constD_mul_swap]

/-- Left multiplication by a constant. -/
theorem constD_mul_spanD (c : K) (d : Fin m → SkewD k r) :
    constD K r c * spanD b r d =
      spanD b r (∑ j, fun i => constD k r (b.repr (c * b j) i) * d j) := by
  rw [spanD_sum]
  simp only [spanD, Finset.mul_sum, ← mul_assoc, ← map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [constD_eq_spanD b (c * b j), spanD, Finset.sum_mul]
  simp only [mul_assoc, ← map_mul]

/-- The values of `Φ` are closed under products. -/
theorem spanD_mul_spanD (d e : Fin m → SkewD k r) :
    ∃ f, spanD b r d * spanD b r e = spanD b r f := by
  refine ⟨∑ j, ∑ l, fun i => constD k r (b.repr (b j * b l) i) * (d j * e l), ?_⟩
  rw [spanD_sum]
  conv_lhs => rw [spanD]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ext_mul_spanD, constD_mul_spanD, spanD_sum]

/-- **Every element of `𝔻_K` is a value of `Φ`.** -/
theorem exists_spanD (x : SkewD K r) : ∃ d, spanD b r d = x := by
  classical
  have hinv : ∀ d, spanD b r d ≠ 0 → ∃ e, spanD b r d * spanD b r e = 1 := by
    intro d hs
    choose e he using fun j => (⟨_, (constD_mul_spanD b (b j) d).symm⟩ :
      ∃ e, spanD b r e = constD K r (b j) * spanD b r d)
    let Em : Matrix (Fin m) (Fin m) (SkewD k r) := fun i j => e j i
    have hEm : ∀ f, spanD b r d * spanD b r f = spanD b r (Em *ᵥ f) := by
      intro f
      have : Em *ᵥ f = ∑ j, fun i => e j i * f j := by
        funext i; simp [Em, Matrix.mulVec, dotProduct, Finset.sum_apply]
      rw [this, spanD_sum]
      conv_lhs => rw [show spanD b r f = ∑ j, constD K r (b j) * extendD K r (f j) from rfl,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← constD_mul_swap, ← he j, spanD_mul_ext]
    have hu : IsUnit Em := by
      rw [isUnit_iff_mulVec_eq_zero]
      intro f hf
      have h := hEm f
      rw [hf, spanD_zero, mul_eq_zero] at h
      exact spanD_injective b ((h.resolve_left hs).trans (spanD_zero b).symm)
    obtain ⟨u, hu⟩ := hu
    obtain ⟨v, hv⟩ := (⟨_, (constD_eq_spanD b 1).symm⟩ : ∃ v, spanD b r v = constD K r 1)
    refine ⟨(↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewD k r)) *ᵥ v, ?_⟩
    rw [hEm, ← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, hv, map_one]
  let T : Subfield (SkewD K r) :=
    { carrier := Set.range (spanD b r)
      zero_mem' := ⟨0, spanD_zero b⟩
      one_mem' := ⟨_, (constD_eq_spanD b 1).symm.trans (map_one _)⟩
      add_mem' := by
        rintro _ _ ⟨d, rfl⟩ ⟨e, rfl⟩
        exact ⟨d + e, spanD_add b d e⟩
      neg_mem' := by
        rintro _ ⟨d, rfl⟩
        refine ⟨-d, ?_⟩
        have := spanD_add b d (-d)
        rw [add_neg_cancel, spanD_zero] at this
        exact (neg_eq_of_add_eq_zero_right this.symm).symm
      mul_mem' := by
        rintro _ _ ⟨d, rfl⟩ ⟨e, rfl⟩
        obtain ⟨f, hf⟩ := spanD_mul_spanD b d e
        exact ⟨f, hf.symm⟩
      inv_mem' := by
        rintro _ ⟨d, rfl⟩
        by_cases hs : spanD b r d = 0
        · exact ⟨0, by rw [hs, _root_.inv_zero, spanD_zero]⟩
        · obtain ⟨e, he⟩ := hinv d hs
          exact ⟨e, eq_inv_of_mul_eq_one_right he⟩ }
  exact mem_of_gens T (fun c => ⟨_, (constD_eq_spanD b c).symm⟩) (fun i =>
    ⟨fun j => constD k r (b.repr 1 j) * letterD k r i, by
      rw [← spanD_mul_ext, ← constD_eq_spanD, map_one, one_mul, extendD_letterD]⟩) x

end Counting

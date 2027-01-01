module

public import SchubertCounting.Paper.CountingDigitsTrialBound

/-!
# The lattice iteration in trial coordinates: changes of basis and the upper bound

The iteration is `R_0 = Σ𝒪^s`, `V_l = ∑_{i,j} K_{ij} R_l`, `R_{l+1} = R_0 + ∑_f A_f V_l`.

* `genPair_conj`: the iteration commutes with the two changes of basis: the data
  `S_R⁻¹ A_f S_V`, `S_R⁻¹ Σ`, `(S_V⁻¹ ⊗ I) Hi (S_R ⊗ I)` give the lattices `S_R⁻¹ R_l`, `S_V⁻¹ V_l`;
* `genPair_bound`: if all entries of `Σ` and of the `A_f` have order at least `-B` and those of
  `Hi` at least `-B₁`, with `0 ≤ B ≤ B₁`, then `R_l ⊆ π^{-(2l+1)B₁}𝒪^s` and
  `V_l ⊆ π^{-(2l+2)B₁}𝒪^s`;
* `genPair_bound_last`: counting the initial column there are at most `2s` factors, each of order
  at least `-B₁` entrywise, so both lattices are contained in `π^{-2sB₁}𝒪^s`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {s h : ℕ} {ι : Type*}

/-- `latOf (M G) = M (latOf G)`. -/
theorem latOf_mul_eq (M G : Matrix (Fin s) (Fin s) (Laur D)) :
    latOf (M * G) = (M *ᵥ ·) '' latOf G := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨G *ᵥ v, ⟨v, hv, rfl⟩, mulVec_mulVec v M G⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, mulVec_mulVec v M G⟩

/-- **The lattice iteration after the changes of basis to trial coordinates.** -/
theorem genPair_conj (A : ι → Matrix (Fin s) (Fin s) (Laur D)) (S : Matrix (Fin s) (Fin s) (Laur D))
    (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D))
    {SV SVi SR SRi : Matrix (Fin s) (Fin s) (Laur D)} (hV : SV * SVi = 1) (hR : SR * SRi = 1)
    (l : ℕ) :
    genPairR (fun f => SRi * A f * SV) (SRi * S) (kronId SVi * Hi * kronId SR) l =
        (SRi *ᵥ ·) '' genPairR A S Hi l ∧
      genPairV (fun f => SRi * A f * SV) (SRi * S) (kronId SVi * Hi * kronId SR) l =
        (SVi *ᵥ ·) '' genPairV A S Hi l := by
  set Hi' := kronId SVi * Hi * kronId SR
  have hVof : ∀ l, genPairR (fun f => SRi * A f * SV) (SRi * S) Hi' l =
      (SRi *ᵥ ·) '' genPairR A S Hi l →
      genPairV (fun f => SRi * A f * SV) (SRi * S) Hi' l = (SVi *ᵥ ·) '' genPairV A S Hi l := by
    intro l hl
    simp only [genPairV]
    rw [image_rSpan_eq]
    congr 1
    ext z
    constructor
    · rintro ⟨i, j, w, hw, rfl⟩
      rw [hl] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      exact ⟨_, ⟨i, j, w, hw, rfl⟩, (genSlice_conj hR Hi i j w).symm⟩
    · rintro ⟨_, ⟨i, j, w, hw, rfl⟩, rfl⟩
      exact ⟨i, j, SRi *ᵥ w, hl ▸ ⟨w, hw, rfl⟩, (genSlice_conj hR Hi i j w).symm⟩
  suffices H : ∀ l, genPairR (fun f => SRi * A f * SV) (SRi * S) Hi' l =
      (SRi *ᵥ ·) '' genPairR A S Hi l from ⟨H l, hVof l (H l)⟩
  intro l
  induction l with
  | zero => exact latOf_mul_eq SRi S
  | succ l ih =>
    have hv := hVof l ih
    change rSpan (latOf (SRi * S) ∪ {y | ∃ f x, x ∈ genPairV (fun f => SRi * A f * SV) (SRi * S)
      Hi' l ∧ y = (SRi * A f * SV) *ᵥ x}) = (SRi *ᵥ ·) '' rSpan (latOf S ∪
      {y | ∃ f x, x ∈ genPairV A S Hi l ∧ y = A f *ᵥ x})
    rw [image_rSpan_eq, Set.image_union, latOf_mul_eq, hv]
    congr 2
    ext y
    constructor
    · rintro ⟨f, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨A f *ᵥ x, ⟨f, x, hx, rfl⟩, ?_⟩
      simp only [mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one]
    · rintro ⟨_, ⟨f, x, hx, rfl⟩, rfl⟩
      refine ⟨f, SVi *ᵥ x, ⟨x, hx, rfl⟩, ?_⟩
      simp only [mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- `π^m𝒪^s ⊆ π^{m'}𝒪^s` for `m' ≤ m`. -/
theorem piLat_anti {m m' : ℤ} (h : m' ≤ m) : (piLat s m : Set (Fin s → Laur D)) ⊆ piLat s m' :=
  fun _ hx => mem_piLat.2 fun i t ht => mem_piLat.1 hx i t (by omega)

/-- If all entries of `A` have order at least `-B`, then `A` maps `π^{-c}𝒪^s` into
`π^{-(c+B)}𝒪^s`. -/
theorem mulVec_mem_piLat_of {A : Matrix (Fin s) (Fin s) (Laur D)} {B c : ℤ} (hA : IsOrdGe A (-B))
    {x : Fin s → Laur D} (hx : x ∈ piLat s (-c)) : A *ᵥ x ∈ piLat s (-(c + B)) := by
  rw [mem_piLat_iff_int, neg_neg] at hx ⊢
  intro i
  exact isIntL_piPow_sum (a := fun q => A i q) (x := x) (fun q => by simpa using hA i q) hx

/-- If all entries of `Hi` have order at least `-B₁`, then `K_{ij}` maps `π^{-c}𝒪^s` into
`π^{-(c+B₁)}𝒪^s`. -/
theorem genSlice_mem {Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D)} {B₁ c : ℤ}
    (hHi : IsOrdGe Hi (-B₁)) {x : Fin s → Laur D} (hx : x ∈ piLat s (-c)) (i j : Fin h) :
    genSlice Hi i j x ∈ piLat s (-(c + B₁)) := by
  rw [mem_piLat_iff_int, neg_neg] at hx ⊢
  intro p
  refine isIntL_piPow_sum (a := fun q => Hi (p, i) q)
    (x := fun q => if q.2 = j then x q.1 else 0) (fun q => by simpa using hHi (p, i) q)
    (fun q => ?_)
  by_cases hq : q.2 = j
  · simp only [hq, ite_true]; exact hx _
  · simp only [hq, ite_false, mul_zero]; exact isIntL_zero

/-- If all entries of `S` have order at least `-B`, then `S𝒪^s ⊆ π^{-B}𝒪^s`. -/
theorem latOf_subset_of_ordGe {S : Matrix (Fin s) (Fin s) (Laur D)} {B : ℤ}
    (hS : IsOrdGe S (-B)) : latOf S ⊆ piLat s (-B) := by
  rintro _ ⟨v, hv, rfl⟩
  have := mulVec_mem_piLat_of (c := 0) hS (x := v)
    (by rw [mem_piLat_iff_int]; intro i; simp only [neg_zero, piPow_zero, one_mul]; exact hv i)
  rwa [zero_add] at this

/-- A right `𝒪`-span of columns of `π^{j}𝒪^s` lies in `π^{j}𝒪^s`. -/
theorem rSpan_subset_piLat {T : Set (Fin s → Laur D)} {j : ℤ} (hT : T ⊆ piLat s j) :
    rSpan T ⊆ piLat s j :=
  rSpan_min (isRClosed_latOf _) hT

/-- **The upper bound for the lattice iteration**: `R_l ⊆ π^{-(2l+1)B₁}𝒪^s` and
`V_l ⊆ π^{-(2l+2)B₁}𝒪^s`. -/
theorem genPair_bound {A : ι → Matrix (Fin s) (Fin s) (Laur D)}
    {S : Matrix (Fin s) (Fin s) (Laur D)}
    {Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D)} {B B₁ : ℤ} (hB : 0 ≤ B) (hB₁ : B ≤ B₁)
    (hS : IsOrdGe S (-B)) (hA : ∀ f, IsOrdGe (A f) (-B)) (hHi : IsOrdGe Hi (-B₁)) (l : ℕ) :
    genPairR A S Hi l ⊆ piLat s (-((2 * l + 1) * B₁)) ∧
      genPairV A S Hi l ⊆ piLat s (-((2 * l + 2) * B₁)) := by
  have hV : ∀ l : ℕ, genPairR A S Hi l ⊆ piLat s (-((2 * l + 1) * B₁)) →
      genPairV A S Hi l ⊆ piLat s (-((2 * l + 2) * B₁)) := by
    intro l hl
    refine rSpan_subset_piLat ?_
    rintro _ ⟨i, j, w, hw, rfl⟩
    exact piLat_anti (le_of_eq (by ring)) (genSlice_mem hHi (hl hw) i j)
  suffices H : ∀ l : ℕ, genPairR A S Hi l ⊆ piLat s (-((2 * l + 1) * B₁)) from ⟨H l, hV l (H l)⟩
  intro l
  induction l with
  | zero =>
    refine (latOf_subset_of_ordGe hS).trans (piLat_anti ?_)
    push_cast; linarith
  | succ l ih =>
    have hpos : (0 : ℤ) ≤ (2 * l + 2) * B₁ := mul_nonneg (by positivity) (hB.trans hB₁)
    refine rSpan_subset_piLat (Set.union_subset ?_ ?_)
    · refine (latOf_subset_of_ordGe hS).trans (piLat_anti ?_)
      push_cast; linarith
    · rintro _ ⟨f, x, hx, rfl⟩
      refine piLat_anti ?_ (mulVec_mem_piLat_of (hA f) (hV l ih hx))
      push_cast; linarith

/-- **The trial range, upper inclusions**: the lattices `R_{s-1}`, `V_{s-1}` of the iteration lie
in `π^{-2sB₁}𝒪^s`. -/
theorem genPair_bound_last {A : ι → Matrix (Fin s) (Fin s) (Laur D)}
    {S : Matrix (Fin s) (Fin s) (Laur D)} {Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D)}
    {B B₁ : ℤ} (hB : 0 ≤ B) (hB₁ : B ≤ B₁) (hS : IsOrdGe S (-B)) (hA : ∀ f, IsOrdGe (A f) (-B))
    (hHi : IsOrdGe Hi (-B₁)) :
    genPairR A S Hi (s - 1) ⊆ piLat s (-(2 * s * B₁)) ∧
      genPairV A S Hi (s - 1) ⊆ piLat s (-(2 * s * B₁)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun x _ => mem_piLat.2 fun i => i.elim0, fun x _ => mem_piLat.2 fun i => i.elim0⟩
  obtain ⟨h1, h2⟩ := genPair_bound hB hB₁ hS hA hHi (s - 1)
  have hpos : (0 : ℤ) ≤ B₁ := hB.trans hB₁
  have e : ((s - 1 : ℕ) : ℤ) = s - 1 := by push_cast [Nat.cast_sub hs]; ring
  refine ⟨h1.trans (piLat_anti ?_), h2.trans (piLat_anti ?_)⟩ <;> rw [e] <;> nlinarith

end Counting

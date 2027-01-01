module

public import SchubertCounting.SkewFields.WordsGroup
public import SchubertCounting.SkewFields.AffineRank

/-! # Words and the coefficient function

Words are ordinary strings `SkewFields.Word ι = List (ι × Bool)` in the letters `(i, true) = U_i`
and `(i, false) = U_i⁻¹`. For a group `G` with a projection `P` to the free group and
central kernel, a series on `G` has, at each free group element `w`, a part over `w`; moved to the
kernel it becomes a central coefficient. `SkewFields.CentralCoeffs P k K` identifies the series on
the kernel with a field `K` (the field `K₀`):

* for `G = F` (`SkewFields.CentralCoeffs.free`), `K₀ = k`;
* for `G = F × ℤ` (`SkewFields.CentralCoeffs.ext`), `K₀ = k((z))`.

`SkewFields.CentralCoeffs.wordCoeff` is the coefficient function on words, extended by zero to
unreduced words. Deleting a final letter shifts it
(`SkewFields.CentralCoeffs.wordCoeff_deleteLast`, in `WordsCoeff.lean`): the coefficient of `J_ℓ f`
at `w` is the coefficient of `f` at the string `w ℓ`.
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Set Function Pointwise

variable {ι : Type*}

/-- Words: ordinary strings in the letters `ι × Bool`. -/
abbrev Word (ι : Type*) := List (ι × Bool)

section Support

variable {G : Type*} [Group G] [LinearOrder G] (P : FreeProj ι G) {k : Type*} [Field k]

/-- The series `h` is supported, in the free group coordinate, on the set `E`. -/
def FreeSupp (E : Set (FreeGroup ι)) (h : MNSeries G k) : Prop :=
  ∀ g, h.coeff g ≠ 0 → P.π g ∈ E

/-- A series supported on the kernel of the projection to the free group. -/
def IsCentralSeries (h : MNSeries G k) : Prop := FreeSupp P {1} h

variable {P}

/-- Support in `E` passes to supersets of `E`. -/
theorem FreeSupp.mono {E E' : Set (FreeGroup ι)} {h : MNSeries G k} (hh : FreeSupp P E h)
    (hE : E ⊆ E') : FreeSupp P E' h := fun g hg => hE (hh g hg)

/-- The zero series is supported on every set. -/
theorem freeSupp_zero (E : Set (FreeGroup ι)) : FreeSupp P E (0 : MNSeries G k) :=
  fun _ hg => absurd rfl hg

/-- Sums of series supported on `E` are supported on `E`. -/
theorem FreeSupp.add {E : Set (FreeGroup ι)} {h h' : MNSeries G k} (hh : FreeSupp P E h)
    (hh' : FreeSupp P E h') : FreeSupp P E (h + h') := fun g hg => by
  by_cases h1 : h.coeff g = 0
  · exact hh' g (by simpa [h1] using hg)
  · exact hh g h1

/-- Negatives of series supported on `E` are supported on `E`. -/
theorem FreeSupp.neg {E : Set (FreeGroup ι)} {h : MNSeries G k} (hh : FreeSupp P E h) :
    FreeSupp P E (-h) := fun g hg => hh g (by simpa using hg)

/-- Differences of series supported on `E` are supported on `E`. -/
theorem FreeSupp.sub {E : Set (FreeGroup ι)} {h h' : MNSeries G k} (hh : FreeSupp P E h)
    (hh' : FreeSupp P E h') : FreeSupp P E (h - h') := by
  rw [sub_eq_add_neg]; exact hh.add hh'.neg

/-- Finite sums of series supported on `E` are supported on `E`. -/
theorem freeSupp_sum {α : Type*} (s : Finset α) {E : Set (FreeGroup ι)} {h : α → MNSeries G k}
    (hh : ∀ x ∈ s, FreeSupp P E (h x)) : FreeSupp P E (∑ x ∈ s, h x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using freeSupp_zero E
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hh x (Finset.mem_insert_self x s)).add
      (ih fun y hy => hh y (Finset.mem_insert_of_mem hy))

/-- The restriction to `w` is supported on `{w}`. -/
theorem freeSupp_restrictFree [DecidableEq ι] (w : FreeGroup ι) (f : MNSeries G k) :
    FreeSupp P {w} (restrictFree P w f) := fun g hg => by
  rw [coeff_restrictFree] at hg
  by_contra h
  exact hg (ite_eq_right h)

variable [MulLeftMono G] [MulRightMono G]

/-- Products of series supported on `E` and `E'` are supported on `E E'`. -/
theorem FreeSupp.mul {E E' : Set (FreeGroup ι)} {h h' : MNSeries G k} (hh : FreeSupp P E h)
    (hh' : FreeSupp P E' h') : FreeSupp P (E * E') (h * h') := fun g hg => by
  obtain ⟨x, hx, y, hy, rfl⟩ := MNSeries.support_mul_subset h h' hg
  rw [map_mul]
  exact Set.mul_mem_mul (hh x hx) (hh' y hy)

/-- The series of `g` is supported on its free group coordinate. -/
theorem freeSupp_of (g : G) : FreeSupp P {P.π g} (MNSeries.of g : MNSeries G k) := fun x hx => by
  rw [MNSeries.of_apply, MNSeries.coeff_single] at hx
  by_contra h
  exact hx (ite_eq_right fun e => h (by rw [e]; rfl))

/-- Series on the kernel are central. -/
theorem IsCentralSeries.mul_comm {h : MNSeries G k} (hh : IsCentralSeries P h)
    (f : MNSeries G k) : h * f = f * h := by
  ext a
  rw [MNSeries.coeff_mul, MNSeries.coeff_mul_right]
  refine finsum_congr fun x => ?_
  by_cases hx : h.coeff x = 0
  · simp [hx]
  · have hx1 : P.π x⁻¹ = 1 := by rw [map_inv, show P.π x = 1 from hh x hx, inv_one]
    rw [P.central x⁻¹ hx1 a, _root_.mul_comm]

/-- Left multiplication by a series on the kernel preserves support in `E`. -/
theorem FreeSupp.central_mul {E : Set (FreeGroup ι)} {c h : MNSeries G k}
    (hc : IsCentralSeries P c) (hh : FreeSupp P E h) : FreeSupp P E (c * h) := by
  simpa using hc.mul hh

end Support

/-- An identification of the series on the kernel of `P` with a field `K` (the field `K₀`). -/
structure CentralCoeffs {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (P : FreeProj ι G) (k K : Type*) [Field k] [Field K] where
  /-- The embedding of `K` as series on the kernel. -/
  emb : K →+* MNSeries G k
  isCentral_emb : ∀ c, IsCentralSeries P (emb c)
  exists_emb : ∀ h, IsCentralSeries P h → ∃ c, emb c = h

namespace CentralCoeffs

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  {P : FreeProj ι G} {k K : Type*} [Field k] [Field K] (C : CentralCoeffs P k K)
  [DecidableEq ι]

/-- The part of `f` over `w`, moved to the kernel, is a series on the kernel. -/
theorem isCentral_restrictFree (w : FreeGroup ι) (f : MNSeries G k) :
    IsCentralSeries P (MNSeries.of (P.σ w)⁻¹ * restrictFree P w f) := fun g hg => by
  rw [MNSeries.coeff_of_mul, inv_inv, coeff_restrictFree] at hg
  have h1 : P.π (P.σ w * g) = w := by by_contra h; exact hg (ite_eq_right h)
  rw [map_mul, P.π_σ] at h1
  exact mul_eq_left.mp h1

/-- The central coefficient of `f` at the free group element `w`. -/
def coeffAt (w : FreeGroup ι) (f : MNSeries G k) : K :=
  (C.exists_emb _ (isCentral_restrictFree w f)).choose

/-- The central coefficient at `w`, embedded as a series, is the part over `w` moved to the kernel.
-/
theorem emb_coeffAt (w : FreeGroup ι) (f : MNSeries G k) :
    C.emb (C.coeffAt w f) = MNSeries.of (P.σ w)⁻¹ * restrictFree P w f :=
  (C.exists_emb _ (isCentral_restrictFree w f)).choose_spec

/-- The part of `f` over `w` is `[σ w]` times its central coefficient at `w`. -/
theorem restrictFree_eq (w : FreeGroup ι) (f : MNSeries G k) :
    restrictFree P w f = MNSeries.of (P.σ w) * C.emb (C.coeffAt w f) := by
  rw [emb_coeffAt, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- The central coefficient at `w` is `c` exactly when the part over `w` is `[σ w] c`. -/
theorem coeffAt_eq_iff {w : FreeGroup ι} {f : MNSeries G k} {c : K} :
    C.coeffAt w f = c ↔ restrictFree P w f = MNSeries.of (P.σ w) * C.emb c := by
  rw [restrictFree_eq C]
  constructor
  · rintro rfl; rfl
  · intro h
    have h' := congrArg (MNSeries.of (P.σ w)⁻¹ * ·) h
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h'
    exact C.emb.injective h'

omit [MulLeftMono G] [MulRightMono G] in
/-- Restriction to `w` is additive. -/
theorem restrictFree_add (w : FreeGroup ι) (f f' : MNSeries G k) :
    restrictFree P w (f + f') = restrictFree P w f + restrictFree P w f' := by
  ext g; simp only [coeff_restrictFree, MNSeries.coeff_add]; split_ifs <;> simp

/-- Central coefficients are additive. -/
theorem coeffAt_add (w : FreeGroup ι) (f f' : MNSeries G k) :
    C.coeffAt w (f + f') = C.coeffAt w f + C.coeffAt w f' := by
  rw [coeffAt_eq_iff, restrictFree_add, restrictFree_eq C w f, restrictFree_eq C w f', map_add,
    mul_add]

/-- The central coefficients of zero vanish. -/
theorem coeffAt_zero (w : FreeGroup ι) : C.coeffAt w (0 : MNSeries G k) = 0 := by
  rw [coeffAt_eq_iff, map_zero, mul_zero]
  ext g; simp [coeff_restrictFree]

/-- Restriction to `w` commutes with right multiplication by series on the kernel. -/
theorem restrictFree_mul_central (w : FreeGroup ι) (f : MNSeries G k) {c : MNSeries G k}
    (hc : IsCentralSeries P c) : restrictFree P w (f * c) = restrictFree P w f * c := by
  ext g
  rw [coeff_restrictFree, MNSeries.coeff_mul_right, MNSeries.coeff_mul_right]
  split_ifs with hg
  · refine finsum_congr fun y => ?_
    by_cases hy : c.coeff y = 0
    · simp [hy]
    · rw [coeff_restrictFree, map_mul, map_inv, show P.π y = 1 from hc y hy, inv_one, mul_one,
        ite_eq_left hg]
  · symm
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    by_cases hy : c.coeff y = 0
    · simp [hy]
    · rw [coeff_restrictFree, map_mul, map_inv, show P.π y = 1 from hc y hy, inv_one, mul_one,
        ite_eq_right hg, zero_mul]

/-- Central coefficients commute with right multiplication by elements of `K`. -/
theorem coeffAt_mul_emb (w : FreeGroup ι) (f : MNSeries G k) (c : K) :
    C.coeffAt w (f * C.emb c) = C.coeffAt w f * c := by
  rw [coeffAt_eq_iff, restrictFree_mul_central w f (C.isCentral_emb c), restrictFree_eq C w f,
    map_mul, mul_assoc]

open Classical in
/-- The coefficient function on words: the central coefficient at the group element of
a reduced word, and zero at unreduced words. -/
def wordCoeff (f : MNSeries G k) (w : Word ι) : K :=
  if FreeGroup.IsReduced w then C.coeffAt (FreeGroup.mk w) f else 0

/-- At a reduced word the coefficient function is the central coefficient at its group element. -/
theorem wordCoeff_of_isReduced {f : MNSeries G k} {w : Word ι} (hw : FreeGroup.IsReduced w) :
    C.wordCoeff f w = C.coeffAt (FreeGroup.mk w) f := ite_eq_left hw

/-- At an unreduced word the coefficient function vanishes. -/
theorem wordCoeff_of_not_isReduced {f : MNSeries G k} {w : Word ι}
    (hw : ¬FreeGroup.IsReduced w) : C.wordCoeff f w = 0 := ite_eq_right hw

/-- The coefficient function is additive. -/
theorem wordCoeff_add (f f' : MNSeries G k) (w : Word ι) :
    C.wordCoeff (f + f') w = C.wordCoeff f w + C.wordCoeff f' w := by
  unfold wordCoeff; split_ifs
  · exact C.coeffAt_add _ f f'
  · simp

/-- The coefficient function of zero vanishes. -/
theorem wordCoeff_zero (w : Word ι) : C.wordCoeff (0 : MNSeries G k) w = 0 := by
  unfold wordCoeff; split_ifs
  · exact C.coeffAt_zero _
  · rfl

/-- The coefficient function commutes with right multiplication by elements of `K`. -/
theorem wordCoeff_mul_emb (f : MNSeries G k) (c : K) (w : Word ι) :
    C.wordCoeff (f * C.emb c) w = C.wordCoeff f w * c := by
  unfold wordCoeff; split_ifs
  · exact C.coeffAt_mul_emb _ f c
  · simp

/-- The coefficient function commutes with left multiplication by elements of `K`. -/
theorem wordCoeff_emb_mul (f : MNSeries G k) (c : K) (w : Word ι) :
    C.wordCoeff (C.emb c * f) w = c * C.wordCoeff f w := by
  rw [(C.isCentral_emb c).mul_comm, wordCoeff_mul_emb, _root_.mul_comm]

/-- The coefficient function, as a `K`-linear map on series (with `K` acting through `emb`). -/
theorem wordCoeff_sum {α : Type*} (s : Finset α) (f : α → MNSeries G k) (w : Word ι) :
    C.wordCoeff (∑ x ∈ s, f x) w = ∑ x ∈ s, C.wordCoeff (f x) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C.wordCoeff_zero w
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, wordCoeff_add, ih]

end CentralCoeffs

end SkewFields

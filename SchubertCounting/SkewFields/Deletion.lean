module

public import SchubertCounting.SkewFields.MNSeriesMul
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # Deleting a final letter

Let `G` be a group with a two-sided invariant total order, together with a projection
`π : G →* F` onto the free group on `ι` with a section `σ` and central kernel (for example
`G = F`, or `G = F × ℤ` with the central factor). Letters are the pairs `ℓ = (i, b)` of the free
group (`b = true` for `U_i`, `false` for `U_i⁻¹`); `SkewFields.letterInv ℓ` is the inverse letter.

`SkewFields.deleteLast P ℓ f` is the deletion operator `J_ℓ`: it discards the terms whose
reduced word (of the free group coordinate) does not end in `ℓ` and deletes the final `ℓ` from the
others. Its support lies in a right translate of the support of `f`. The main result is the
deletion identity, `SkewFields.deleteLast_letter_mul`:
`J_ℓ([b] f) - [b] J_ℓ f = 1_{b = ℓ} f(ε) - 1_{b = ℓ⁻¹} [ℓ⁻¹] f(ℓ)`,
where `f(w)` is the part of `f` over the free group element `w` (`SkewFields.restrictFree`),
which lies in the central factor.
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Set Function

variable {ι : Type*}

/-- The inverse of a letter `(i, b)` of the free group. -/
def letterInv (ℓ : ι × Bool) : ι × Bool := (ℓ.1, !ℓ.2)

/-- Inverting a letter twice gives the letter. -/
@[simp] theorem letterInv_letterInv (ℓ : ι × Bool) : letterInv (letterInv ℓ) = ℓ := by
  simp [letterInv]

/-- Inversion of letters is injective. -/
theorem letterInv_inj {ℓ m : ι × Bool} : letterInv ℓ = letterInv m ↔ ℓ = m := by
  constructor
  · intro h; simpa using congrArg letterInv h
  · rintro rfl; rfl

/-- The element of the inverse letter is the inverse element. -/
theorem mk_letterInv (ℓ : ι × Bool) : FreeGroup.mk [letterInv ℓ] = (FreeGroup.mk [ℓ])⁻¹ := by
  rw [FreeGroup.inv_mk]
  simp [FreeGroup.invRev, letterInv]

/-- A projection of `G` onto the free group with a section and central kernel. -/
structure FreeProj (ι G : Type*) [Group G] where
  /-- The free group coordinate. -/
  π : G →* FreeGroup ι
  /-- The section. -/
  σ : FreeGroup ι →* G
  π_σ : ∀ w, π (σ w) = w
  central : ∀ g, π g = 1 → ∀ h, g * h = h * g

/-- The free group itself, with the identity projection. -/
def FreeProj.self {G : Type*} [Group G] (e : G ≃* FreeGroup ι) : FreeProj ι G where
  π := e.toMonoidHom
  σ := e.symm.toMonoidHom
  π_σ w := by simp
  central g hg h := by
    have : g = 1 := e.injective (by simpa using hg)
    simp [this]

variable {G : Type*} [Group G] (P : FreeProj ι G)

/-- The group element `[ℓ]` of a letter. -/
def FreeProj.letter (ℓ : ι × Bool) : G := P.σ (FreeGroup.mk [ℓ])

/-- The group element of the inverse letter is the inverse group element. -/
theorem FreeProj.letter_letterInv (ℓ : ι × Bool) : P.letter (letterInv ℓ) = (P.letter ℓ)⁻¹ := by
  rw [FreeProj.letter, FreeProj.letter, mk_letterInv, map_inv]

variable [DecidableEq ι]

/-- The reduced word of the free group coordinate of `g` ends in `m`. -/
def EndsIn (g : G) (m : ι × Bool) : Prop := (P.π g).toWord.getLast? = some m

/-- Whether a reduced word ends in a given letter is decidable. -/
instance (g : G) (m : ι × Bool) : Decidable (EndsIn P g m) := by
  unfold EndsIn; infer_instance

variable [LinearOrder G] {R : Type*} [Ring R]

/-- The part of a series over the free group element `w`. -/
def restrictFree (w : FreeGroup ι) (f : MNSeries G R) : MNSeries G R :=
  ⟨fun g => if P.π g = w then f.coeff g else 0,
    f.isPWO_support.mono fun g hg => by
      by_contra h
      exact hg (by simp at h ⊢; simp [h])⟩

/-- The coefficients of the restriction to `w`: those of `f` over `w`, and zero elsewhere. -/
theorem coeff_restrictFree (w : FreeGroup ι) (f : MNSeries G R) (g : G) :
    (restrictFree P w f).coeff g = if P.π g = w then f.coeff g else 0 := rfl

section Deletion

variable [MulRightMono G]

/-- The deletion operator `J_ℓ`: discard the terms whose free group coordinate does not end in
`ℓ` and delete the final `ℓ` from the others. -/
def deleteLast (ℓ : ι × Bool) (f : MNSeries G R) : MNSeries G R :=
  ⟨fun g => if EndsIn P g (letterInv ℓ) then 0 else f.coeff (g * P.letter ℓ),
    (f.isPWO_support.image_of_monotone (f := fun x => x * (P.letter ℓ)⁻¹)
      (fun _ _ h => mul_le_mul_left h _)).mono fun g hg => by
        refine ⟨g * P.letter ℓ, ?_, by simp⟩
        by_contra h
        exact hg (by simp at h ⊢; simp [h])⟩

/-- The coefficients of `J_ℓ f`: zero at elements ending in `ℓ⁻¹`, and `f(g [ℓ])` otherwise. -/
theorem coeff_deleteLast (ℓ : ι × Bool) (f : MNSeries G R) (g : G) :
    (deleteLast P ℓ f).coeff g =
      if EndsIn P g (letterInv ℓ) then 0 else f.coeff (g * P.letter ℓ) := rfl

end Deletion

/-- The reduced word of a single letter is that letter. -/
theorem toWord_mk_singleton (b : ι × Bool) : (FreeGroup.mk [b]).toWord = [b] := by
  rw [FreeGroup.toWord_mk, FreeGroup.reduce_singleton]

omit [DecidableEq ι] in
/-- A single letter is not the identity of the free group. -/
theorem mk_singleton_ne_one (b : ι × Bool) : FreeGroup.mk [b] ≠ 1 := by
  classical
  intro h
  have := congrArg FreeGroup.toWord h
  rw [toWord_mk_singleton, FreeGroup.toWord_one] at this
  simp at this

/-- Prepending a letter does not change the last letter of a reduced word, unless the word is
empty or the letter cancels the whole word. -/
theorem getLast_toWord_letter_mul {b : ι × Bool} {w : FreeGroup ι} (h1 : w ≠ 1)
    (hb : w ≠ FreeGroup.mk [b]) :
    (FreeGroup.mk [letterInv b] * w).toWord.getLast? = w.toWord.getLast? := by
  have hne : w.toWord ≠ [] := fun h => h1 (FreeGroup.toWord_eq_nil_iff.mp h)
  rw [show letterInv b = (b.1, !b.2) from rfl, FreeGroup.toWord_mk_mul_eq]
  split_ifs with h
  · simp only [Bool.not_not] at h
    obtain ⟨t, ht⟩ : ∃ t, w.toWord = b :: t := by
      rcases hw : w.toWord with _ | ⟨c, t⟩
      · exact absurd hw hne
      · rw [hw] at h; simp at h; exact ⟨t, by rw [h]⟩
    rw [ht]
    rcases t with _ | ⟨c, t⟩
    · exact absurd (by rw [← FreeGroup.mk_toWord (x := w), ht]) hb
    · simp [List.getLast?_cons_cons]
  · rcases hw : w.toWord with _ | ⟨c, t⟩
    · exact absurd hw hne
    · simp [List.getLast?_cons_cons]

variable [MulLeftMono G] [MulRightMono G]

/-- The deletion identity:
`J_ℓ([b] f) - [b] J_ℓ f = 1_{b = ℓ} f(ε) - 1_{b = ℓ⁻¹} [ℓ⁻¹] f(ℓ) [ℓ⁻¹]`, where `f(w)` denotes
the part of `f` over the free group element `w`; the last factor `[ℓ⁻¹]` moves `f(ℓ)` into the
central factor. -/
theorem deleteLast_letter_mul (ℓ b : ι × Bool) (f : MNSeries G R) :
    deleteLast P ℓ (MNSeries.of (P.letter b) * f) - MNSeries.of (P.letter b) * deleteLast P ℓ f =
      (if b = ℓ then restrictFree P 1 f else 0) -
      (if b = letterInv ℓ then MNSeries.of (P.letter (letterInv ℓ)) *
        restrictFree P (FreeGroup.mk [ℓ]) f * MNSeries.of (P.letter (letterInv ℓ)) else 0) := by
  ext g
  have hπb : P.π (P.letter b) = FreeGroup.mk [b] := P.π_σ _
  have hπℓ : P.π (P.letter ℓ) = FreeGroup.mk [ℓ] := P.π_σ _
  have hgx : (P.letter b)⁻¹ * (g * P.letter ℓ) = (P.letter b)⁻¹ * g * P.letter ℓ := by
    rw [mul_assoc]
  simp only [MNSeries.coeff_sub, coeff_deleteLast, MNSeries.coeff_of_mul, hgx]
  have hEnd : ∀ m, EndsIn P ((P.letter b)⁻¹ * g) m ↔
      (FreeGroup.mk [letterInv b] * P.π g).toWord.getLast? = some m := by
    intro m
    rw [EndsIn, map_mul, map_inv, hπb, mk_letterInv]
  set w := P.π g with hw
  set F := f.coeff ((P.letter b)⁻¹ * g * P.letter ℓ) with hF
  have hfirst : (if b = ℓ then restrictFree P 1 f else 0).coeff g =
      if b = ℓ ∧ w = 1 then F else 0 := by
    by_cases hbℓ : b = ℓ
    · subst hbℓ
      rw [ite_eq_left rfl, coeff_restrictFree, ← hw]
      by_cases h1 : w = 1
      · rw [ite_eq_left h1, ite_eq_left ⟨rfl, h1⟩, hF, mul_assoc, P.central g h1,
          inv_mul_cancel_left]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    · rw [ite_eq_right hbℓ, ite_eq_right (fun h => hbℓ h.1), MNSeries.coeff_zero]
  have hsecond : (if b = letterInv ℓ then MNSeries.of (P.letter (letterInv ℓ)) *
      restrictFree P (FreeGroup.mk [ℓ]) f * MNSeries.of (P.letter (letterInv ℓ)) else 0).coeff g =
      if b = letterInv ℓ ∧ w = FreeGroup.mk [b] then F else 0 := by
    by_cases hbl : b = letterInv ℓ
    · rw [ite_eq_left hbl]
      have hy : (P.letter (letterInv ℓ))⁻¹ = P.letter ℓ := by rw [P.letter_letterInv, inv_inv]
      have hb' : (P.letter b)⁻¹ = P.letter ℓ := by rw [hbl, hy]
      rw [MNSeries.coeff_mul_of, MNSeries.coeff_of_mul, coeff_restrictFree, hy, hF, hb']
      have key : P.π (P.letter ℓ * (g * P.letter ℓ)) = FreeGroup.mk [ℓ] ↔
          w = FreeGroup.mk [b] := by
        rw [map_mul, map_mul, hπℓ, ← hw, hbl, mk_letterInv]
        constructor
        · intro h
          calc w = (FreeGroup.mk [ℓ])⁻¹ * (FreeGroup.mk [ℓ] * (w * FreeGroup.mk [ℓ])) *
                (FreeGroup.mk [ℓ])⁻¹ := by group
            _ = (FreeGroup.mk [ℓ])⁻¹ := by rw [h]; group
        · intro h; rw [h]; group
      by_cases hwb : w = FreeGroup.mk [b]
      · rw [ite_eq_left (key.mpr hwb), ite_eq_left ⟨hbl, hwb⟩, mul_assoc]
      · rw [ite_eq_right (fun h => hwb (key.mp h)), ite_eq_right (fun h => hwb h.2)]
    · rw [ite_eq_right hbl, ite_eq_right (fun h => hbl h.1), MNSeries.coeff_zero]
  rw [hfirst, hsecond]
  by_cases h1 : w = 1
  · have hg0 : ¬EndsIn P g (letterInv ℓ) := by simp [EndsIn, ← hw, h1]
    have hg1 : EndsIn P ((P.letter b)⁻¹ * g) (letterInv ℓ) ↔ b = ℓ := by
      rw [hEnd, h1, mul_one, toWord_mk_singleton]
      simp [letterInv_inj]
    have hwb : ¬w = FreeGroup.mk [b] := by rw [h1]; exact (mk_singleton_ne_one b).symm
    have n2 : ¬(b = letterInv ℓ ∧ w = FreeGroup.mk [b]) := fun h => hwb h.2
    rw [ite_eq_right hg0, ite_eq_right n2]
    by_cases hbℓ : b = ℓ
    · have p1 : b = ℓ ∧ w = 1 := ⟨hbℓ, h1⟩
      rw [ite_eq_left (hg1.mpr hbℓ), ite_eq_left p1]
    · have n1 : ¬(b = ℓ ∧ w = 1) := fun h => hbℓ h.1
      rw [ite_eq_right (fun h => hbℓ (hg1.mp h)), ite_eq_right n1]; simp
  · have n1 : ¬(b = ℓ ∧ w = 1) := fun h => h1 h.2
    rw [ite_eq_right n1]
    by_cases hwb : w = FreeGroup.mk [b]
    · have hg1 : ¬EndsIn P ((P.letter b)⁻¹ * g) (letterInv ℓ) := by
        rw [hEnd, hwb, mk_letterInv, inv_mul_cancel, FreeGroup.toWord_one]
        simp
      have hg0 : EndsIn P g (letterInv ℓ) ↔ b = letterInv ℓ := by
        rw [EndsIn, ← hw, hwb, toWord_mk_singleton]
        simp
      rw [ite_eq_right hg1]
      by_cases hbl : b = letterInv ℓ
      · have p2 : b = letterInv ℓ ∧ w = FreeGroup.mk [b] := ⟨hbl, hwb⟩
        rw [ite_eq_left (hg0.mpr hbl), ite_eq_left p2]
      · have n2 : ¬(b = letterInv ℓ ∧ w = FreeGroup.mk [b]) := fun h => hbl h.1
        rw [ite_eq_right (fun h => hbl (hg0.mp h)), ite_eq_right n2]; simp
    · have hsame : EndsIn P g (letterInv ℓ) ↔ EndsIn P ((P.letter b)⁻¹ * g) (letterInv ℓ) := by
        rw [hEnd, getLast_toWord_letter_mul h1 hwb, EndsIn]
      have n2 : ¬(b = letterInv ℓ ∧ w = FreeGroup.mk [b]) := fun h => hwb h.2
      rw [ite_eq_right n2]
      by_cases he : EndsIn P g (letterInv ℓ)
      · rw [ite_eq_left he, ite_eq_left (hsame.mp he)]
      · rw [ite_eq_right he, ite_eq_right (fun h => he (hsame.mpr h))]; simp

end SkewFields

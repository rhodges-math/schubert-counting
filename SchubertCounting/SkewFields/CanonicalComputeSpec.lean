module

public import SchubertCounting.SkewFields.CanonicalCompute
public import Mathlib.Data.Set.List

/-! # Correctness of the canonical-form computation

`SkewFields.canonForm_isFullCanon`: the output of `SkewFields.canonForm` on a representation
`(α, M, β)` is the full canonical representation of `w ↦ α M_w β`, when every letter is
listed and the order is well founded on the prefixes with nonzero derivative. The rounds compute
the first independent derivatives within each length bound (`SkewFields.canonRounds_spec`), and
`R` rounds reach the canonical words, whose reached rows are independent in `K^R`.
-/

@[expose] public section

namespace SkewFields

open Submodule Matrix Echelon

variable {A K : Type*} [Field K] [DecidableEq K] [DecidableEq A] {R : ℕ}
  {letters : List A} {r : List A → List A → Prop} [DecidableRel r]
  {α : Fin R → K} {M : A → Matrix (Fin R) (Fin R) K} {β : Fin R → K}

omit [DecidableEq A] in
/-- The computed basis spans the suffix span. -/
theorem span_suffixBasis (hl : ∀ ℓ, ℓ ∈ letters) :
    span K (Set.range (suffixBasis letters M β)) = suffixSpace M β := by
  rw [← spanE_suffixEch hl, spanE_eq_span_map]
  exact congrArg (span K) (Set.range_list_get _)

omit [DecidableEq A] in
/-- Selecting first independent rows restricted to the suffix span selects the first independent
derivatives. -/
theorem firstIndep_projRow (hl : ∀ ℓ, ℓ ∈ letters) (C : List (List A)) :
    firstIndep (fun q => (projRow letters α M β q, ()).1) (⊥ : Submodule K _) C =
      firstIndep (fun q (s : List A) => (α ᵥ* ((q ++ s).map M).prod) ⬝ᵥ β)
        (⊥ : Submodule K (List A → K)) C := by
  have h := firstIndep_map_eq (projMap (suffixBasis letters M β)) (derivMap M β)
    (ker_projMap_eq (span_suffixBasis hl)) (fun q => α ᵥ* (q.map M).prod) C ⊥
  simp only [Submodule.map_bot] at h
  have e : (fun q => derivMap M β (α ᵥ* (q.map M).prod)) =
      fun q (s : List A) => (α ᵥ* ((q ++ s).map M).prod) ⬝ᵥ β := by
    funext q; exact derivMap_row α M β q
  rw [← e]
  exact h

omit [DecidableEq K] [DecidableEq A] in
/-- A type whose elements all occur in a list is finite. -/
theorem finite_of_letters (hl : ∀ ℓ, ℓ ∈ letters) : Finite A :=
  Set.finite_univ_iff.1 ((List.finite_toSet letters).subset fun x _ => hl x)

/-- The selection rounds compute the first independent derivatives within each length bound. -/
theorem canonRounds_spec (hl : ∀ ℓ, ℓ ∈ letters) (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    [IsStrictTotalOrder (List A) r] (k : ℕ) :
    (canonRounds letters r (projRow letters α M β) k).Pairwise r ∧
      ∀ x, x ∈ canonRounds letters r (projRow letters α M β) k ↔
        x ∈ canonUpTo (fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β) r k := by
  have := finite_of_letters hl
  induction k with
  | zero =>
    have hsel : canonRounds letters r (projRow letters α M β) 0 =
        firstIndep (fun q (s : List A) => (α ᵥ* ((q ++ s).map M).prod) ⬝ᵥ β)
          (⊥ : Submodule K (List A → K)) [[]] := by
      rw [canonRounds, greedy_eq_firstIndep, firstIndep_projRow hl]
    rw [hsel]
    refine ⟨(List.pairwise_singleton r []).sublist (firstIndep_sublist _ _ _), fun x => ?_⟩
    refine mem_firstIndep_iff_canonUpTo (f := fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β) (k := 0)
      (List.pairwise_singleton r []) (fun p hp => ?_)
      (fun q hq => by simp_all) x
    have := hp.1
    simp_all [List.length_eq_zero_iff]
  | succ k ih =>
    set T := canonRounds letters r (projRow letters α M β) k
    have hsel : canonRounds letters r (projRow letters α M β) (k + 1) =
        firstIndep (fun q (s : List A) => (α ᵥ* ((q ++ s).map M).prod) ⬝ᵥ β)
          (⊥ : Submodule K (List A → K)) (roundCands letters r T) := by
      rw [canonRounds, greedy_eq_firstIndep, firstIndep_projRow hl]
    rw [hsel]
    refine ⟨(pairwise_roundCands T).sublist (firstIndep_sublist _ _ _), fun x => ?_⟩
    refine mem_firstIndep_iff_canonUpTo (f := fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β) (k := k + 1)
      (pairwise_roundCands T) (fun p hp => ?_)
      (fun q hq => ?_) x
    · rw [mem_roundCands]
      rcases canonUpTo_succ_cases hR hp with rfl | ⟨q, hq, ℓ, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, (ih.2 q).2 hq, ℓ, hl ℓ, rfl⟩
    · rcases mem_roundCands.1 hq with rfl | ⟨p, hp, ℓ, -, rfl⟩
      · simp
      · have := ((ih.2 p).1 hp).1
        simp; omega

/-- **Computing the canonical form**: the output of `SkewFields.canonForm` is the full
canonical representation of `w ↦ α M_w β`, for well-founded order on the prefixes with nonzero
derivative. -/
theorem canonForm_isFullCanon (hl : ∀ ℓ, ℓ ∈ letters) (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    [IsStrictTotalOrder (List A) r]
    (hwf : WellFounded fun p q =>
      (fun s => (α ᵥ* ((p ++ s).map M).prod) ⬝ᵥ β) ≠ 0 ∧ r p q) :
    IsFullCanon (fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β) r (canonForm letters r α M β).words
      (canonForm letters r α M β).rep.start (canonForm letters r α M β).rep.trans
      (canonForm letters r α M β).rep.term := by
  set F : List A → K := fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β with hF
  set Φ := projMap (suffixBasis letters M β)
  set Ψ := derivMap M β (A := A)
  have hker : LinearMap.ker Φ = LinearMap.ker Ψ := ker_projMap_eq (span_suffixBasis hl)
  have hrow : ∀ q, Ψ (α ᵥ* (q.map M).prod) = fun s => F (q ++ s) := fun q => derivMap_row α M β q
  -- the canonical words are finite and at most `R` in number
  have hli := linearIndependent_canonSet (f := F) (r := r)
  have e : (fun p : canonSet F r => fun s => F (p.1 ++ s)) =
      Ψ ∘ fun p : canonSet F r => α ᵥ* (p.1.map M).prod := by
    funext p; exact (hrow p.1).symm
  rw [e] at hli
  have hli' := LinearIndependent.of_comp _ hli
  have hfinS : (canonSet F r).Finite := Set.finite_coe_iff.1 hli'.finite
  have hcard : (canonSet F r).ncard ≤ R := by
    have := hfinS.fintype
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simpa using hli'.fintype_card_le_finrank
  have hS : canonUpTo F r R = canonSet F r :=
    canonUpTo_eq_canonSet hR hwf hfinS (by omega)
  obtain ⟨hpw, hmem⟩ := canonRounds_spec (α := α) (M := M) (β := β) hl hR R
  set ps := canonWordsOf letters r α M β with hps
  have hmemS : ∀ x, x ∈ ps ↔ x ∈ canonSet F r := fun x => by rw [← hS]; exact hmem x
  set ys : Fin ps.length → _ := fun i => projRow letters α M β (ps.get i)
  have hrange : Set.range ps.get = canonSet F r := by
    rw [Set.range_list_get]; ext x; exact hmemS x
  -- coordinates of any derivative in the canonical basis
  have hcoord : ∀ q s, F (q ++ s) =
      ∑ i, coords ys (projRow letters α M β q) i * F (ps.get i ++ s) := by
    intro q s
    have hd := deriv_mem_span_canonSet (f := F) hwf q
    have hsub : (fun p (s : List A) => F (p ++ s)) '' {p | p ∈ canonSet F r ∧ (p = q ∨ r p q)}
        ⊆ Ψ '' ((fun p => α ᵥ* (p.map M).prod) '' Set.range ps.get) := by
      rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
      rw [← hrange] at hy
      exact ⟨_, ⟨y, hy, rfl⟩, hrow y⟩
    have h1 := span_mono hsub hd
    rw [← hrow q] at h1
    have h2 := mem_span_image_of_ker_eq Φ Ψ hker h1
    have hys : Φ '' ((fun p => α ᵥ* (p.map M).prod) '' Set.range ps.get) = Set.range ys := by
      rw [Set.image_image, ← Set.range_comp]; rfl
    rw [hys] at h2
    have h3 := sum_coords_smul ys h2
    have h4 : Φ (∑ i, coords ys (projRow letters α M β q) i • α ᵥ* ((ps.get i).map M).prod -
        α ᵥ* (q.map M).prod) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul]
      rw [sub_eq_zero]
      exact h3
    rw [← LinearMap.mem_ker, hker, LinearMap.mem_ker, map_sub, sub_eq_zero, map_sum] at h4
    have h5 := congrFun h4 s
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow] at h5
    exact h5.symm
  refine ⟨fun i j hij => ?_, hrange, fun s => ?_, fun ℓ i s => ?_, fun j => rfl⟩
  · exact List.pairwise_iff_getElem.1 hpw i j i.2 j.2 hij
  · have := hcoord [] s
    rw [List.nil_append] at this
    exact this
  · have := hcoord (ps.get i ++ [ℓ]) s
    rw [List.append_assoc, List.singleton_append] at this
    exact this

omit [DecidableEq K] [DecidableEq A] in
/-- The function of a linear representation is `w ↦ α M_w β`. -/
theorem linRep_eval_eq_vecMul {σ : Type*} [Fintype σ] [DecidableEq σ] (R : LinRep K A σ)
    (w : List A) : R.eval w = (R.start ᵥ* (w.map R.trans).prod) ⬝ᵥ R.term := by
  rw [LinRep.eval, LinRep.mat, dotProduct_mulVec]

/-- **Computing the canonical form** for a representation `R`: the canonical form of its
function `R.eval`. -/
theorem canonForm_isFullCanon_eval (hl : ∀ ℓ, ℓ ∈ letters)
    (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w)) [IsStrictTotalOrder (List A) r]
    (Rep : LinRep K A (Fin R))
    (hwf : WellFounded fun p q => wordDeriv Rep.eval p ≠ 0 ∧ r p q) :
    IsFullCanon Rep.eval r (canonForm letters r Rep.start Rep.trans Rep.term).words
      (canonForm letters r Rep.start Rep.trans Rep.term).rep.start
      (canonForm letters r Rep.start Rep.trans Rep.term).rep.trans
      (canonForm letters r Rep.start Rep.trans Rep.term).rep.term := by
  have e : Rep.eval = fun w => (Rep.start ᵥ* (w.map Rep.trans).prod) ⬝ᵥ Rep.term :=
    funext (linRep_eval_eq_vecMul Rep)
  rw [e] at hwf ⊢
  exact canonForm_isFullCanon hl hR hwf

end SkewFields

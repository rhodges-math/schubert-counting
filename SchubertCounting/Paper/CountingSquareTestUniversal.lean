module

public import SchubertCounting.Paper.CountingSquareTestSpecialize
public import SchubertCounting.Paper.CountingSquareTestFullness
public import SchubertCounting.Paper.CountingSquareTestRestrict
public import SchubertCounting.Paper.CountingSquareTestGeneric
public import SchubertCounting.Paper.CountingFoldedDehomogenize
public import SchubertCounting.Paper.CountingFoldedSizes
public import SchubertCounting.Paper.CountingTensorPencilRepeat

/-! # The universal square test (Construction 7.36, Lemma 7.37, Proposition 7.40)

Construction 7.36 is recorded by the square data `T : FoldedSquareData s (l + 1)` over
`F ⊆ F^{(b_r)} ⊆ F^{(d_z)}` (the fields `F`, `L`, `M`), whose homogeneous matrices are the
specializations `Q_i = T_i(β)`, whose affine matrices are
`Q_i Q_0⁻¹`, together with a `K`-basis `b` of `F^{(d_z)}`: the tuple is
`sqUniversalTuple T b = (ρ(Q_i Q_0⁻¹))_i` of size `h_* = h d`.

* `universal_square_size` is the size bound of Lemma 7.37.
* `universal_tuple_of_noLoss` is (iii) ⇒ (ii) of Proposition 7.40. The coefficient ring `E` is any
  division ring over `K`; `E₀`, `E₁`, `E₂` are the text's `𝔅_F`, `𝔅_{F^{(b_r)}}`, `𝔅_{F^{(d_z)}}`,
  entering through the maps `E → 𝔅_F → 𝔅_{F^{(b_r)}} → 𝔅_{F^{(d_z)}}`, the Frobenius actions
  `id ⊗ σ` and `id ⊗ τ`, and the decomposition `𝔅_{F^{(d_z)}} = ⊕_j b_j E`.
-/

@[expose] public section

namespace Counting

open Matrix Module SkewFields FixedJoin
open scoped Kronecker

noncomputable section

section Repeat

variable {K : Type*} [Field K] {E : Type*} [DivisionRing E] [Algebra K E] {l a h : ℕ}

private theorem sqRepeat_entry (Y : Fin l → Matrix (Fin h) (Fin h) K) (c : ℕ)
    (j : Option (Fin l)) (p q : Fin h × Fin c) :
    optLetter (fun i => tensorRepeat c (Y i)) j (finProdFinEquiv p) (finProdFinEquiv q) =
      if p.2 = q.2 then optLetter Y j p.1 q.1 else 0 := by
  cases j with
  | none =>
    by_cases he : p.2 = q.2
    · simp [optLetter, Matrix.one_apply, Prod.ext_iff, he]
    · simp [optLetter, Prod.ext_iff, he]
  | some j =>
    let e : Fin h × Fin c ≃ Fin (h * c) := finProdFinEquiv
    change ((Y j) ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)) (e.symm (e p)) (e.symm (e q)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases he : p.2 = q.2 <;> simp [kroneckerMap_apply, optLetter, Matrix.one_apply, he]

/-- The `c`-fold block diagonal repetition: `L(T^{(c)}) = L(T) ⊕ ⋯ ⊕ L(T)` is invertible when
`L(T)` is. -/
theorem tensMat_repeat (A : Option (Fin l) → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin h) (Fin h) K) (c : ℕ) (hY : IsUnit (tensMat A (optLetter Y))) :
    IsUnit (tensMat A (optLetter fun i => tensorRepeat c (Y i))) := by
  classical
  let e : ((Fin a × Fin h) × Fin c) ≃ Fin a × Fin (h * c) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv)
  let B := tensMat A (optLetter fun i => tensorRepeat c (Y i))
  have he : B.submatrix e e = rankKronR (h := c) (tensMat A (optLetter Y)) := by
    refine Matrix.ext fun ⟨⟨p, i⟩, v⟩ ⟨⟨q, j⟩, w⟩ => ?_
    change (∑ f, A f p q * algebraMap K E (optLetter (fun k => tensorRepeat c (Y k)) f
      (finProdFinEquiv (i, v)) (finProdFinEquiv (j, w)))) = _
    simp only [sqRepeat_entry, rankKronR, tensMat]
    by_cases hv : v = w <;> simp [hv]
  have hu : IsUnit (rankKronR (h := c) (tensMat A (optLetter Y))) :=
    (isUnit_iff_rightNullity_eq_zero _).mpr
      (rightNullity_kronR ((isUnit_iff_rightNullity_eq_zero _).mp hY))
  have hu' : IsUnit ((Matrix.reindexRingEquiv E e.symm) B) := by
    change IsUnit (B.submatrix e e)
    rw [he]
    exact hu
  exact (MulEquiv.isUnit_map (Matrix.reindexRingEquiv E e.symm)).mp hu'

end Repeat

/-- Reindexing the letters by `0, 1, …, ℓ - 1` does not change `∑_i A_i U`. -/
theorem imgSum_foldedHomCoeffs {R : Type*} [DivisionRing R] {l a : ℕ}
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) R) (U : Submodule Rᵐᵒᵖ (Fin a → R)) :
    imgSum (foldedHomCoeffs C) U = imgSum C U := by
  have hC : foldedHomCoeffs C = C ∘ finSuccEquiv l := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [foldedHomCoeffs]
  rw [hC]
  exact (finSuccEquiv l).iSup_comp (g := fun j => U.map (mulVecRight (C j)))

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M]
  [Algebra F L] [Algebra F M] [Algebra L M] [IsScalarTower F L M]
  [Algebra K M] {s l d a : ℕ}

namespace FoldedSquareData

variable (T : FoldedSquareData (K := F) (L := L) (M := M) s (l + 1))

end FoldedSquareData

/-- **Construction 7.36.** The universal square tuple `T_i = ρ(Q_i Q_0⁻¹)` over `K`, where
`Q_i = T_i(β)` and `ρ` is the multiplication representation in the `K`-basis `b` of `F^{(d_z)}`;
its size is `h_* = h d`. -/
def sqUniversalTuple (T : FoldedSquareData (K := F) (L := L) (M := M) s (l + 1))
    (b : Basis (Fin d) K M) : Fin l → Matrix (Fin ((T.m + 1) * d)) (Fin ((T.m + 1) * d)) K :=
  fun i => regularSubMatrix b (T.affine i)

variable {E E₀ E₁ E₂ : Type*} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₁]
  [DivisionRing E₂] [Algebra K E] [Algebra F E₀] [Algebra F E₁] [Algebra L E₁] [Algebra L E₂]
  [Algebra M E₂] [IsScalarTower F L E₁] [IsScalarTower L M E₂]

/-- (iii) ⇒ (ii) of Proposition 7.40: no dimension loss over `𝔅_F` makes `L(T)` invertible. -/
theorem universal_tuple_of_noLoss (T : FoldedSquareData (K := F) (L := L) (M := M) s (l + 1))
    (hs : 1 ≤ s) (b : Basis (Fin d) K M) (e₀ : E →+* E₀) (f : E₀ →+* E₁) (g : E₁ →+* E₂)
    (hf : ∀ x : F, f (algebraMap F E₀ x) = algebraMap F E₁ x)
    (hg : ∀ x : L, g (algebraMap L E₁ x) = algebraMap L E₂ x)
    (he : ∀ x : K, g (f (e₀ (algebraMap K E x))) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin d → E => ∑ j, algebraMap M E₂ (b j) * g (f (e₀ (v j))))
    (ρ₁ : E₁ →+* E₁) (ρ₂ : E₂ →+* E₂) (hρ₁ : (ρ₁^[T.m + 1]) = id)
    (hφ₁ : ∀ x, ρ₁ (algebraMap L E₁ x) = algebraMap L E₁ (T.σ x))
    (hφ₂ : ∀ x, ρ₂ (algebraMap M E₂ x) = algebraMap M E₂ (T.τ x))
    (h₁ : ∀ x, ρ₁ (f x) = f x) (h₂ : ∀ x, ρ₂ (g (f x)) = g (f x))
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (ha : a ≤ s)
    (hU : ∀ U : Submodule E₀ᵐᵒᵖ (Fin a → E₀),
      finrank E₀ᵐᵒᵖ U ≤ finrank E₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) U)) :
    IsUnit (tensMat A (optLetter (sqUniversalTuple T b))) := by
  let A₀ := fun i => (A i).map e₀
  let e₂ : E →+* E₂ := (g.comp f).comp e₀
  have hU' (U : Submodule E₀ᵐᵒᵖ (Fin a → E₀)) :
      finrank E₀ᵐᵒᵖ U ≤ finrank E₀ᵐᵒᵖ (imgSum (foldedHomCoeffs A₀) U) := by
    rw [imgSum_foldedHomCoeffs]
    exact hU U
  have hHom := T.homogeneous_full (Nat.succ_pos l) ha (foldedHomCoeffs A₀) f g hf hg ρ₁ ρ₂ hρ₁
    hφ₁ hφ₂ h₁ h₂ hU'
  have hCoeff : (fun i => (foldedHomCoeffs A₀ i).map (g.comp f)) =
      foldedHomCoeffs (fun i => (A i).map e₂) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [foldedHomCoeffs, A₀, e₂, Matrix.map_map]
  rw [hCoeff] at hHom
  have hAff := T.affine_full hs (fun i => (A i).map e₂) hHom
  exact (restriction_scalars b e₂ he hb A T.affine).mp hAff

/-- **Lemma 7.37** (size). With `e = 2ℓ²s`, `h` the least power of two above `se`, `d_z` the
least power of two above `sh`, and `w = [F : K]` the degree of the working field,
`h_* = h d_z w ≤ 2 s h² w ≤ 32 ℓ⁴ s⁵ w`; moreover `w ≤ 2 ⌈log_q(m² + 2)⌉ + 1` for the stretch
bound `m = (ℓ + 1) h + b`. -/
theorem universal_square_size {q s l : ℕ} (hs : 0 < s) (hl : 0 < l) :
    foldedCycle s l * (foldedOrbitCount s l * foldedWorkingDegree q s l) ≤
        2 * s * foldedCycle s l ^ 2 * foldedWorkingDegree q s l ∧
      2 * s * foldedCycle s l ^ 2 * foldedWorkingDegree q s l ≤
        32 * l ^ 4 * s ^ 5 * foldedWorkingDegree q s l ∧
      foldedWorkingDegree q s l ≤ 2 * Nat.clog q (foldedStretchLimit s l ^ 2 + 2) + 1 := by
  have hc := foldedCycle_le hs hl
  have ho := foldedOrbit_le (l := l) hs
  unfold foldedGap at hc
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (foldedCycle s l * foldedWorkingDegree q s l) ho
    calc foldedCycle s l * (foldedOrbitCount s l * foldedWorkingDegree q s l)
        = foldedCycle s l * foldedWorkingDegree q s l * foldedOrbitCount s l := by ring
      _ ≤ foldedCycle s l * foldedWorkingDegree q s l * (2 * (s * foldedCycle s l)) := this
      _ = 2 * s * foldedCycle s l ^ 2 * foldedWorkingDegree q s l := by ring
  · have h2 : foldedCycle s l ^ 2 ≤ (2 * (s * (2 * l * l * s))) ^ 2 := Nat.pow_le_pow_left hc 2
    have h3 := Nat.mul_le_mul_left (2 * s) h2
    have h4 := Nat.mul_le_mul_right (foldedWorkingDegree q s l) h3
    calc 2 * s * foldedCycle s l ^ 2 * foldedWorkingDegree q s l
        ≤ 2 * s * (2 * (s * (2 * l * l * s))) ^ 2 * foldedWorkingDegree q s l := h4
      _ = 32 * l ^ 4 * s ^ 5 * foldedWorkingDegree q s l := by ring
  · unfold foldedWorkingDegree
    set x := Nat.clog q (foldedStretchLimit s l ^ 2 + 2)
    rcases Nat.lt_or_ge x 2 with hx | hx
    · interval_cases x <;> simp
    · have h1 : 1 < x := hx
      have hd := Nat.pow_pred_clog_lt_self 2 h1
      have he := Nat.clog_pos (by decide : 1 < 2) h1
      have hs' : (Nat.clog 2 x).pred.succ = Nat.clog 2 x := Nat.succ_pred_eq_of_pos he
      have hm : 2 ^ Nat.clog 2 x = 2 ^ (Nat.clog 2 x).pred * 2 := by
        rw [← Nat.pow_succ, hs']
      omega

end

end Counting

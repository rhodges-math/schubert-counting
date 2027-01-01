module

public import SchubertCounting.Paper.CountingFoldedRectMath

/-! # Shrunk subspaces obstruct rectangular substitutions

Lemma 7.2: if `A₁, …, A_ℓ ∈ Mat_s(E)` admit a shrunk subspace `U`, that is,
`dim ∑ᵢ AᵢU < dim U`, then `R = ∑ᵢ Aᵢ ⊗ Hᵢ` is not injective for any central
`Hᵢ ∈ Mat_{h×b}(Z(E))` with `(1 - 1/s) h < b ≤ h`. The map `R` sends `U^b` into `W^h`
for `W = ∑ᵢ AᵢU`, and `dim U^b > dim W^h`.

The central matrices are matrices over a field `k` with an algebra map to `E`; the center
`Z(E)` itself is the case `k = Subring.center E`. The display (7.18) rewrites `Rv = 0` as
`∑ᵢ Aᵢ B Hᵢᵀ = 0` for the `s × b` matrix `B` of `v`.
-/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {a b h l s : ℕ}

/-- (7.18): for the `a × b` matrix `B` of a vector `v` (rows by the first index), `Rv = 0`
is the kernel equation `∑ᵢ Aᵢ B Hᵢᵀ = 0`. -/
theorem rectKernel_iff (A : Fin l → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin h) (Fin b) k) (B : Matrix (Fin a) (Fin b) E) :
    foldedTensor A Y *ᵥ (fun p => B p.1 p.2) = 0 ↔
      ∑ i, A i * B * ((Y i).map (algebraMap k E))ᵀ = 0 := by
  have key (r : Fin a) (j : Fin h) : (foldedTensor A Y *ᵥ fun p => B p.1 p.2) (r, j) =
      (∑ i, A i * B * ((Y i).map (algebraMap k E))ᵀ) r j := by
    rw [foldedTensor_apply, Matrix.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc]
    rfl
  constructor
  · intro hz
    ext r j
    rw [← key, hz]
    rfl
  · intro hz
    funext p
    rw [key, hz]
    rfl

/-- The flattening of `b`-tuples of vectors of a right subspace into `E^{a b}`. -/
private def rectFlatten (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    (Fin b → U) →ₗ[Eᵐᵒᵖ] (Fin a × Fin b → E) where
  toFun v p := (v p.2 : Fin a → E) p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rectFlatten_injective (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    Function.Injective (rectFlatten (b := b) U) := by
  intro v w hvw
  funext j
  apply Subtype.ext
  funext r
  exact congrFun hvw (r, j)

private theorem rectFlatten_finrank (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    finrank Eᵐᵒᵖ (Fin b → U) = b * finrank Eᵐᵒᵖ U := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The substitution maps `U^b` into `W^h` for `W = ∑ᵢ AᵢU`. -/
private theorem rectTensor_maps_into (A : Fin l → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin h) (Fin b) k) (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    LinearMap.range ((mulVecRight (foldedTensor A Y)).comp (rectFlatten (b := b) U)) ≤
      LinearMap.range (rectFlatten (b := h) (imgSum A U)) := by
  rintro _ ⟨v, rfl⟩
  let V : Matrix (Fin a) (Fin b) E := Matrix.of fun r j => (v j : Fin a → E) r
  have hcol (i : Fin l) (j : Fin h) : (foldedOutputMat (Y i) V).col j ∈ U := by
    have hmem := foldedOutputMat_col_mem (Y i) V j
    rw [range_mulVecRight_eq_span] at hmem
    refine (Submodule.span_le.mpr ?_) hmem
    rintro _ ⟨q, rfl⟩
    exact (v q).2
  have hW (j : Fin h) : ∑ i, A i *ᵥ (foldedOutputMat (Y i) V).col j ∈ imgSum A U := by
    refine Submodule.sum_mem _ fun i _ => ?_
    exact le_iSup (fun f => U.map (mulVecRight (A f))) i ⟨_, hcol i j, rfl⟩
  refine ⟨fun j => ⟨_, hW j⟩, ?_⟩
  funext ⟨r, j⟩
  change (∑ i, A i *ᵥ (foldedOutputMat (Y i) V).col j) r =
    (foldedTensor A Y *ᵥ fun q => V q.1 q.2) (r, j)
  rw [foldedTensor_apply]

/-- Lemma 7.2 in integer form: a shrunk subspace makes `∑ᵢ Aᵢ ⊗ Hᵢ` non-injective
whenever `b ≤ h` and `a (h - b) < h`. -/
theorem rect_not_injective_of_shrunk (A : Fin l → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin h) (Fin b) k) (hbh : b ≤ h) (hwidth : a * (h - b) < h)
    (U : Submodule Eᵐᵒᵖ (Fin a → E)) (hU : finrank Eᵐᵒᵖ (imgSum A U) < finrank Eᵐᵒᵖ U) :
    ¬ Function.Injective (mulVecRight (foldedTensor A Y)) := by
  intro hR
  set u := finrank Eᵐᵒᵖ U
  set w := finrank Eᵐᵒᵖ (imgSum A U)
  have hua : u ≤ a := (Submodule.finrank_le U).trans_eq
    (finrank_columns.trans (Fintype.card_fin a))
  let F := (mulVecRight (foldedTensor A Y)).comp (rectFlatten (b := b) U)
  have hF : Function.Injective F := hR.comp (rectFlatten_injective U)
  have hle : b * u ≤ h * w := by
    calc b * u = finrank Eᵐᵒᵖ (LinearMap.range F) :=
          (rectFlatten_finrank U).symm.trans (LinearMap.finrank_range_of_inj hF).symm
      _ ≤ finrank Eᵐᵒᵖ (LinearMap.range (rectFlatten (b := h) (imgSum A U))) :=
          Submodule.finrank_mono (rectTensor_maps_into A Y U)
      _ ≤ finrank Eᵐᵒᵖ (Fin h → imgSum A U) := LinearMap.finrank_range_le _
      _ = h * w := rectFlatten_finrank _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbh
  have hd : u * d < b + d := by
    rw [Nat.add_sub_cancel_left] at hwidth
    exact (Nat.mul_le_mul_right d hua).trans_lt hwidth
  have hwu : (w + 1) * (b + d) ≤ u * (b + d) := Nat.mul_le_mul_right _ hU
  have h1 : (w + 1) * (b + d) = w * b + w * d + (b + d) := by ring
  have h2 : u * (b + d) = u * b + u * d := by ring
  have h3 : (b + d) * w = w * b + w * d := by ring
  rw [h1, h2] at hwu
  rw [h3, Nat.mul_comm b u] at hle
  omega

private theorem rect_width_nat {s b h : ℕ} (hbh : b ≤ h) (hw : (1 - 1 / (s : ℚ)) * h < b) :
    s * (h - b) < h := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hlt : (h : ℚ) < b := by simpa using hw
    have hle : (b : ℚ) ≤ h := by exact_mod_cast hbh
    exact absurd hle (not_le.mpr hlt)
  · have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
    have hmul := mul_lt_mul_of_pos_left hw hsQ
    have hone : (s : ℚ) * (1 / s) = 1 := by rw [mul_one_div, div_self hsQ.ne']
    have he : (s : ℚ) * ((1 - 1 / (s : ℚ)) * h) = s * h - h := by
      calc (s : ℚ) * ((1 - 1 / (s : ℚ)) * h) = (s - s * (1 / s)) * h := by ring
        _ = s * h - h := by rw [hone]; ring
    rw [he] at hmul
    have hcast : ((s * (h - b) : ℕ) : ℚ) = s * h - s * b := by
      push_cast [Nat.cast_sub hbh]
      ring
    have hlt : ((s * (h - b) : ℕ) : ℚ) < h := by
      rw [hcast]
      linarith
    exact_mod_cast hlt

/-- **Lemma 7.2.** Let `(1 - 1/s) h < b ≤ h`. If `A₁, …, A_ℓ ∈ Mat_s(E)` admit a shrunk
subspace, then for every choice of central matrices `Hᵢ ∈ Mat_{h×b}(k)` the matrix
`R = ∑ᵢ Aᵢ ⊗ Hᵢ` is not injective. -/
theorem rect_obstruction (A : Fin l → Matrix (Fin s) (Fin s) E)
    (Y : Fin l → Matrix (Fin h) (Fin b) k) (hwidth : (1 - 1 / (s : ℚ)) * h < b)
    (hbh : b ≤ h)
    (hshrunk : ∃ U : Submodule Eᵐᵒᵖ (Fin s → E),
      finrank Eᵐᵒᵖ (imgSum A U) < finrank Eᵐᵒᵖ U) :
    ¬ Function.Injective (mulVecRight (foldedTensor A Y)) := by
  obtain ⟨U, hU⟩ := hshrunk
  exact rect_not_injective_of_shrunk A Y hbh (rect_width_nat hbh hwidth) U hU

end Counting

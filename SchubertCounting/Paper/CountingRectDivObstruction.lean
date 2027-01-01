module

public import SchubertCounting.Paper.CountingFoldedRectMath

/-! # Shrunk subspaces and the kernel of a rectangular substitution

Lemma 7.2. For `A₀, …, A_{m-1} ∈ Mat_a(E)` and central matrices `Hᵢ ∈ Mat_{br×bc}(k)`, the
matrix `A_rect(H) = ∑ᵢ Aᵢ ⊗ Hᵢ` (`foldedTensor`) satisfies, for every right subspace `U ⊆ E^a`,
the kernel bound (7.3): `dim ker A_rect(H) ≥ bc dim U - br dim ∑ᵢ AᵢU`. Under the row bound
(7.4), `0 ≤ br - bc < br / s`, and for `a ≤ s`, injectivity of `A_rect(H)` excludes shrunk
subspaces (`dim ∑ᵢ AᵢU < dim U`).

The proof groups the columns of `A_rect(H)` by the column index of the `Hᵢ`, identifying
`E^{a bc}` with `(E^a)^{bc}`; in these coordinates the components are given by (7.5), so
`A_rect(H)` maps `U^{bc}` into `(∑ᵢ AᵢU)^{br}`, and rank–nullity gives (7.3).

The central scalars are a field `k` with an algebra map to `E`; the center itself is the case
`k = Subring.center E`.
-/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {a bc br m s : ℕ}

/-- A right subspace `U ⊆ E^a` is shrunk by `A₀, …, A_{m-1}` when `dim ∑ᵢ AᵢU < dim U`. -/
def rectShrunk (A : Fin m → Matrix (Fin a) (Fin a) E) (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    Prop :=
  finrank Eᵐᵒᵖ (imgSum A U) < finrank Eᵐᵒᵖ U

/-- The row bound (7.4): `0 ≤ br - bc < br / s`. -/
def rectRowBound (s br bc : ℕ) : Prop :=
  bc ≤ br ∧ ((br : ℚ) - bc) < br / s

/-- The identification of `(E^a)^{bc}` with `E^{a bc}`, grouping coordinates by the column
index of the `Hᵢ`. -/
def rectGroup (a bc : ℕ) : (Fin bc → Fin a → E) ≃ₗ[Eᵐᵒᵖ] (Fin a × Fin bc → E) where
  toFun u p := u p.2 p.1
  invFun v r q := v (q, r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- (7.5): the `j`-th component of `A_rect(H)(u₁, …, u_{bc})` is
`∑ᵢ ∑_r Aᵢ((Hᵢ)_{jr} u_r) = ∑ᵢ ∑_r Aᵢ(u_r (Hᵢ)_{jr})`. -/
theorem rectDiv_component (A : Fin m → Matrix (Fin a) (Fin a) E)
    (Y : Fin m → Matrix (Fin br) (Fin bc) k) (u : Fin bc → Fin a → E) (j : Fin br) :
    (fun p => (foldedTensor A Y *ᵥ rectGroup a bc u) (p, j)) =
        ∑ i, ∑ r, A i *ᵥ (fun q => algebraMap k E (Y i j r) * u r q) ∧
      (fun p => (foldedTensor A Y *ᵥ rectGroup a bc u) (p, j)) =
        ∑ i, ∑ r, A i *ᵥ (fun q => u r q * algebraMap k E (Y i j r)) := by
  have h2 : (fun p => (foldedTensor A Y *ᵥ rectGroup a bc u) (p, j)) =
      ∑ i, ∑ r, A i *ᵥ (fun q => u r q * algebraMap k E (Y i j r)) := by
    funext p
    let V : Matrix (Fin a) (Fin bc) E := Matrix.of fun q r => u r q
    have he := foldedTensor_apply A Y V p j
    change (foldedTensor A Y *ᵥ fun q => V q.1 q.2) (p, j) = _
    rw [he]
    refine congrFun ?_ p
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mulVec_sum]
    congr 1
    funext q
    simp only [foldedOutputMat, Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Finset.sum_apply, V, Matrix.of_apply]
  refine ⟨h2.trans ?_, h2⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  congr 1
  funext q
  exact (Algebra.commutes _ _).symm

/-- The flattening of `bc`-tuples of vectors of a right subspace into `E^{a bc}`. -/
private def rectDivFlat (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    (Fin bc → U) →ₗ[Eᵐᵒᵖ] (Fin a × Fin bc → E) :=
  (rectGroup a bc).toLinearMap ∘ₗ LinearMap.pi fun r => U.subtype ∘ₗ LinearMap.proj r

private theorem rectDivFlat_injective (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    Function.Injective (rectDivFlat (bc := bc) U) := by
  intro v w hvw
  funext r
  apply Subtype.ext
  funext q
  exact congrFun hvw (q, r)

private theorem rectDivFlat_finrank (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    finrank Eᵐᵒᵖ (Fin bc → U) = bc * finrank Eᵐᵒᵖ U := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- By (7.5), `A_rect(H)` maps `U^{bc}` into `(∑ᵢ AᵢU)^{br}`. -/
private theorem rectDiv_maps_into (A : Fin m → Matrix (Fin a) (Fin a) E)
    (Y : Fin m → Matrix (Fin br) (Fin bc) k) (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    LinearMap.range ((mulVecRight (foldedTensor A Y)).comp (rectDivFlat (bc := bc) U)) ≤
      LinearMap.range (rectDivFlat (bc := br) (imgSum A U)) := by
  rintro _ ⟨v, rfl⟩
  let u : Fin bc → Fin a → E := fun r => (v r : Fin a → E)
  have hmem (i : Fin m) (j : Fin br) :
      (∑ r, fun q => u r q * algebraMap k E (Y i j r)) ∈ U := by
    refine Submodule.sum_mem _ fun r _ => ?_
    have h := U.smul_mem (op (algebraMap k E (Y i j r))) (v r).2
    convert h using 1
    funext q
    rfl
  have hW (j : Fin br) :
      ∑ i, A i *ᵥ (∑ r, fun q => u r q * algebraMap k E (Y i j r)) ∈ imgSum A U := by
    refine Submodule.sum_mem _ fun i _ => ?_
    exact le_iSup (fun f => U.map (mulVecRight (A f))) i ⟨_, hmem i j, rfl⟩
  refine ⟨fun j => ⟨_, hW j⟩, ?_⟩
  funext ⟨p, j⟩
  have hc := congrFun (rectDiv_component A Y u j).2 p
  change (∑ i, A i *ᵥ (∑ r, fun q => u r q * algebraMap k E (Y i j r))) p =
    (foldedTensor A Y *ᵥ rectGroup a bc u) (p, j)
  rw [hc]
  simp only [Matrix.mulVec_sum]

/-- **(7.3).** For every right subspace `U ⊆ E^a`,
`dim ker A_rect(H) ≥ bc dim U - br dim ∑ᵢ AᵢU`. -/
theorem rectDiv_kernel_bound (A : Fin m → Matrix (Fin a) (Fin a) E)
    (Y : Fin m → Matrix (Fin br) (Fin bc) k) (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    (bc : ℤ) * finrank Eᵐᵒᵖ U - br * finrank Eᵐᵒᵖ (imgSum A U) ≤
      rightNullity (foldedTensor A Y) := by
  let F := (mulVecRight (foldedTensor A Y)).comp (rectDivFlat (bc := bc) U)
  have hrn := LinearMap.finrank_range_add_finrank_ker F
  rw [rectDivFlat_finrank] at hrn
  have hrange : finrank Eᵐᵒᵖ (LinearMap.range F) ≤ br * finrank Eᵐᵒᵖ (imgSum A U) := by
    calc finrank Eᵐᵒᵖ (LinearMap.range F) ≤
          finrank Eᵐᵒᵖ (LinearMap.range (rectDivFlat (bc := br) (imgSum A U))) :=
          Submodule.finrank_mono (rectDiv_maps_into A Y U)
      _ ≤ finrank Eᵐᵒᵖ (Fin br → imgSum A U) := LinearMap.finrank_range_le _
      _ = br * finrank Eᵐᵒᵖ (imgSum A U) := rectDivFlat_finrank _
  have hker : finrank Eᵐᵒᵖ (LinearMap.ker F) ≤ rightNullity (foldedTensor A Y) := by
    let g : LinearMap.ker F →ₗ[Eᵐᵒᵖ] rightKer (foldedTensor A Y) :=
      ((rectDivFlat (bc := bc) U).comp (LinearMap.ker F).subtype).codRestrict _ fun v =>
        LinearMap.mem_ker.mp v.2
    have hg : Function.Injective g := by
      intro v w hvw
      exact Subtype.ext (rectDivFlat_injective U (congrArg Subtype.val hvw))
    exact LinearMap.finrank_le_finrank_of_injective hg
  omega

/-- **Lemma 7.2.** Under the row bound (7.4) and for `a ≤ s`, if `A_rect(H)` is injective, then
`A₀, …, A_{m-1}` admit no shrunk subspace. -/
theorem rectDiv_obstruction (A : Fin m → Matrix (Fin a) (Fin a) E)
    (Y : Fin m → Matrix (Fin br) (Fin bc) k) (ha : a ≤ s) (hrow : rectRowBound s br bc)
    (hinj : Function.Injective (mulVecRight (foldedTensor A Y))) :
    ∀ U : Submodule Eᵐᵒᵖ (Fin a → E), ¬ rectShrunk A U := by
  intro U hU
  obtain ⟨hcb, hlt⟩ := hrow
  have hnull : rightNullity (foldedTensor A Y) = 0 := by
    rw [rightNullity, rightKer, LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have hk := rectDiv_kernel_bound A Y U
  rw [hnull] at hk
  have hua : finrank Eᵐᵒᵖ U ≤ a :=
    (Submodule.finrank_le U).trans_eq (finrank_columns.trans (Fintype.card_fin a))
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      have hle : (bc : ℚ) ≤ br := by exact_mod_cast hcb
      simp only [Nat.cast_zero, div_zero] at hlt
      linarith
    · exact h0
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have hgap : (s : ℚ) * (br - bc) < br := by
    have := mul_lt_mul_of_pos_left hlt hsQ
    rwa [mul_div_cancel₀ _ hsQ.ne'] at this
  have hgapZ : (s : ℤ) * (br - bc) < br := by exact_mod_cast hgap
  set u := finrank Eᵐᵒᵖ U
  set w := finrank Eᵐᵒᵖ (imgSum A U)
  have hwu : (w : ℤ) + 1 ≤ u := by exact_mod_cast hU
  have hus : (u : ℤ) ≤ s := by exact_mod_cast hua.trans ha
  have hcbZ : (bc : ℤ) ≤ br := by exact_mod_cast hcb
  have h1 : (br : ℤ) * w ≤ br * (u - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : ((br : ℤ) - bc) * u ≤ (br - bc) * s :=
    mul_le_mul_of_nonneg_left hus (by linarith)
  push_cast at hk
  linarith

end Counting

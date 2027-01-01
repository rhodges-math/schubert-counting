module

public import SchubertCounting.Paper.CountingLocalCoverDim
public import SchubertCounting.Paper.CountingFormulaDimension

/-!
# Positions of the two stabilizers (dimension count for the tangent space of the chart)

The stabilizer of `X P_z 𝔟⁺` in `𝔟⁻` is `X 𝒮 X⁻¹`, with `𝒮` supported on the `m = n + ℓ(z)`
positions `AllowedPos z` of (2.10) (`allowedEmb`). The stabilizer of `b₁ P_a 𝔟⁺` in `𝔟⁺` is
`b₁ 𝒮⁺ b₁⁻¹`, with `𝒮⁺` supported on the `N - ℓ(a)` upper positions `(i, j)`, `i ≤ j`, with
`a⁻¹(i) ≤ a⁻¹(j)` (`UpperAllowed`, `card_upperAllowed_add`).
-/

@[expose] public section

namespace Counting

open Matrix Module BruhatIntervals BruhatIntervals.TypeA

variable {K : Type*} [Field K] {n h : ℕ}

/-- The block matrix with entries `f` at the positions of `𝒮` (2.10). -/
def allowedEmb (z : Equiv.Perm (Fin n)) :
    (AllowedPos z → Matrix (Fin h) (Fin h) K) →ₗ[K]
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) where
  toFun f := Matrix.of fun r c =>
    if hp : c ≤ r ∧ z.symm r ≤ z.symm c then f ⟨LowerPos.mk r c hp.1, hp.2⟩ else 0
  map_add' f g := by
    ext r c : 1; simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> first | rfl | exact (add_zero 0).symm
  map_smul' t f := by
    ext r c : 1; simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> first | rfl | exact (smul_zero t).symm

/-- The upper positions `(j, i)`, `j ≤ i`, with `a⁻¹(j) ≤ a⁻¹(i)`, indexed by `(i, j)`. -/
abbrev UpperAllowed (a : Equiv.Perm (Fin n)) : Type :=
  {p : LowerIdx n // a.symm p.1.2 ≤ a.symm p.1.1}

/-- The block matrix with entries `f` at the positions `UpperAllowed a`. -/
def upperAllowedEmb (a : Equiv.Perm (Fin n)) :
    (UpperAllowed a → Matrix (Fin h) (Fin h) K) →ₗ[K]
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) where
  toFun f := Matrix.of fun r c =>
    if hp : r ≤ c ∧ a.symm r ≤ a.symm c then f ⟨⟨(c, r), hp.1⟩, hp.2⟩ else 0
  map_add' f g := by
    ext r c : 1; simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> first | rfl | exact (add_zero 0).symm
  map_smul' t f := by
    ext r c : 1; simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> first | rfl | exact (smul_zero t).symm

/-- The entries of `allowedEmb`. -/
theorem allowedEmb_apply (z : Equiv.Perm (Fin n)) (f : AllowedPos z → Matrix (Fin h) (Fin h) K)
    (p : AllowedPos z) : allowedEmb z f p.1.row p.1.col = f p := by
  change (if hp : _ then _ else _) = _
  split_ifs with hp
  · rfl
  · exact absurd ⟨p.1.2, p.2⟩ hp

/-- `allowedEmb` is injective. -/
theorem allowedEmb_injective (z : Equiv.Perm (Fin n)) :
    Function.Injective (allowedEmb (K := K) (h := h) z) := fun f g e => funext fun p => by
  rw [← allowedEmb_apply z f p, ← allowedEmb_apply z g p, e]

/-- The entries of `upperAllowedEmb`. -/
theorem upperAllowedEmb_apply (a : Equiv.Perm (Fin n))
    (f : UpperAllowed a → Matrix (Fin h) (Fin h) K) (p : UpperAllowed a) :
    upperAllowedEmb a f p.1.1.2 p.1.1.1 = f p := by
  change (if hp : _ then _ else _) = _
  split_ifs with hp
  · rfl
  · exact absurd ⟨p.1.2, p.2⟩ hp

/-- `upperAllowedEmb` is injective. -/
theorem upperAllowedEmb_injective (a : Equiv.Perm (Fin n)) :
    Function.Injective (upperAllowedEmb (K := K) (h := h) a) := fun f g e => funext fun p => by
  rw [← upperAllowedEmb_apply a f p, ← upperAllowedEmb_apply a g p, e]

/-- `P_z⁻¹ 𝒮 P_z` is upper triangular. -/
theorem isUpper_conj_allowedEmb (z : Equiv.Perm (Fin n))
    (f : AllowedPos z → Matrix (Fin h) (Fin h) K) :
    IsUpper (permBlock z⁻¹ * allowedEmb z f * permBlock z) := fun r c hcr => by
  rw [permBlock_mul_mul_permBlock_apply]
  change (if hp : _ then _ else _) = _
  split_ifs with hp
  · simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply] at hp
    exact absurd hp.2 (not_le.2 hcr)
  · rfl

/-- `P_a⁻¹ 𝒮⁺ P_a` is upper triangular. -/
theorem isUpper_conj_upperAllowedEmb (a : Equiv.Perm (Fin n))
    (f : UpperAllowed a → Matrix (Fin h) (Fin h) K) :
    IsUpper (permBlock a⁻¹ * upperAllowedEmb a f * permBlock a) := fun r c hcr => by
  rw [permBlock_mul_mul_permBlock_apply]
  change (if hp : _ then _ else _) = _
  split_ifs with hp
  · simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply] at hp
    exact absurd hp.2 (not_le.2 hcr)
  · rfl

/-- `𝒮` consists of lower matrices. -/
theorem isLowerTri_allowedEmb (z : Equiv.Perm (Fin n))
    (f : AllowedPos z → Matrix (Fin h) (Fin h) K) : IsLowerTri (allowedEmb z f) :=
  fun r c hrc => by
    change (if hp : _ then _ else _) = _
    split_ifs with hp
    · exact absurd hp.1 (not_le.2 hrc)
    · rfl

/-- `𝒮⁺` consists of upper matrices. -/
theorem isUpper_upperAllowedEmb (a : Equiv.Perm (Fin n))
    (f : UpperAllowed a → Matrix (Fin h) (Fin h) K) : IsUpper (upperAllowedEmb a f) :=
  fun r c hcr => by
    change (if hp : _ then _ else _) = _
    split_ifs with hp
    · exact absurd hp.1 (not_le.2 hcr)
    · rfl

/-- **`dim 𝒮⁺ = N - ℓ(a)`**: the upper positions are those of `𝒮⁺` and the inversions of `a⁻¹`. -/
theorem card_upperAllowed_add (a : Equiv.Perm (Fin n)) :
    Fintype.card (UpperAllowed a) + (permutationCoxeterSystem n).length a = numLower n := by
  have h1 : Fintype.card (UpperAllowed a) =
      pairCount fun i j => j ≤ i ∧ a.symm j ≤ a.symm i :=
    (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : Fin n × Fin n => p.2 ≤ p.1) fun p => a.symm p.2 ≤ a.symm p.1)).trans
      (card_pairs fun i j => j ≤ i ∧ a.symm j ≤ a.symm i)
  have h2 : numLower n = pairCount fun i j : Fin n => j ≤ i :=
    (Fintype.card_congr (β := {p : Fin n × Fin n // p.2 ≤ p.1}) (Equiv.refl (LowerPos n))).trans
      (card_pairs fun i j => j ≤ i)
  rw [h1, h2, coxeterLength_eq_sum, pairCount, pairCount, pairCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp
  have hne : (a.symm j).val ≠ (a.symm i).val := fun e =>
    hji (a.symm.injective (Fin.ext e))
  have hne' : j.val ≠ i.val := fun e => hji (Fin.ext e)
  split_ifs with p1 p2 p3 p3 p2 p3 p3 <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega

end Counting

module

public import SchubertCounting.Paper.CountingMarshRietschChartSteps
public import SchubertCounting.Paper.CountingColumnExchangeForms

/-! # Lemma 4.38(ii): the chart steps are the column exchanges of Lemma 4.23

Let `G_ℓ E• = A P_τ E•` with `A` invertible upper triangular. At step `j`, the matrix
`A P_{τ_(j)} = G_j B_j = L_j P_{γ_(j)} B_j` is in Bruhat normal form (4.40). Exchanging columns
`i_j, i_j + 1` and restoring Bruhat normal form by Lemma 4.23 gives a normal form of
`A P_{τ_(j+1)}` whose upper triangular factor is `B_{j+1}`, with `B_j P_{s_{i_j}} = g_j B_{j+1}`
(4.39). The omission case Lemma 4.23(i) applies precisely at the omitted positions, with
`t₋ = q_j`; otherwise Lemma 4.23(ii) applies with `t₊ = c_j` at a descent and `t₊ = 0` at an
increasing step. Positions `j` and letters are counted from `0`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] {word : List (Fin (m + 1 - 1))}

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ
local notation "Pm" => permMatrixUnit D (m + 1)
local notation "cs" => permutationCoxeterSystem (m + 1)

private theorem val_permMatrixUnit (σ : Equiv.Perm (Fin (m + 1))) :
    (Pm σ).val = permBlock σ := rfl

private theorem wordPerm_take_succ' (j : Fin word.length) :
    wordPerm (n := m + 1) (word.take (j.val + 1)) =
      wordPerm (n := m + 1) (word.take j.val) * adjSwap (n := m + 1) word[j.val] := by
  rw [List.take_add_one, List.getElem?_eq_getElem j.isLt, Option.toList_some, wordPerm_append,
    wordPerm_singleton]

private theorem cancel_left {F X Y Z : Matrix (Fin (m + 1)) (Fin (m + 1)) D} (hF : F * X = 1)
    (h : X * Y = X * Z) : Y = Z := by
  rw [← Matrix.one_mul Y, ← Matrix.one_mul Z, ← hF, Matrix.mul_assoc, Matrix.mul_assoc, h]

private theorem cancel_right {F X Y Z : Matrix (Fin (m + 1)) (Fin (m + 1)) D} (hF : X * F = 1)
    (h : Y * X = Z * X) : Y = Z := by
  rw [← Matrix.mul_one Y, ← Matrix.mul_one Z, ← hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

/-- Outside the omitted positions, the factor `g_j` is `x_{i_j}(t₊) P_{s_{i_j}}` with `t₊` the
entry ratio of an upper triangular `B` with `B P_{s_{i_j}} = g_j B'`: `t₊ = c_j` at a descent and
`t₊ = 0` at an increasing step. -/
private theorem factor_of_not_omission (e : Subexpression word) (hd : IsDistinguished cs e)
    (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) (j : Fin word.length)
    (hom : j ∉ subexprOmissions e) {B : Matrix (Fin (m + 1)) (Fin (m + 1)) D}
    (hc : ∀ hj : j ∈ subexprDescents e, c ⟨j, hj⟩ =
      B (letterLeft (n := m + 1) word[j.val]) (letterRight (n := m + 1) word[j.val]) *
        (B (letterRight (n := m + 1) word[j.val]) (letterRight (n := m + 1) word[j.val]))⁻¹)
    (hup : j ∉ subexprDescents e →
      B (letterLeft (n := m + 1) word[j.val]) (letterRight (n := m + 1) word[j.val]) = 0) :
    marshRietschFactor e q c j =
      shear (letterLeft (n := m + 1) word[j.val]) (letterRight (n := m + 1) word[j.val])
        (B (letterLeft (n := m + 1) word[j.val]) (letterRight (n := m + 1) word[j.val]) *
          (B (letterRight (n := m + 1) word[j.val]) (letterRight (n := m + 1) word[j.val]))⁻¹) *
        permBlock (adjSwap (n := m + 1) word[j.val]) := by
  rw [marshRietschFactor_eq]
  by_cases hdesc : j ∈ subexprDescents e
  · obtain ⟨hs, hv⟩ := marshRietsch_at_descent e hd q c hdesc
    rw [hs, hv, hc hdesc]
    rfl
  · have hneg : j ∉ negativeSteps cs e := fun h => hdesc (mem_subexprDescents_of_negative e h)
    rw [getElem_subexprSteps]
    simp only [hom, hneg, ↓reduceIte, stepMatrix]
    rw [hup hdesc, zero_mul, shear_zero, Matrix.one_mul]

/-- **Lemma 4.38(ii) through Lemma 4.23.** Let `G_ℓ E• = A P_τ E•` with `A` invertible upper
triangular, along a reduced word. There are invertible upper triangular `B_j` with `B_0 = A`
such that, at each step `j`, `A P_{τ_(j)} = L_j P_{γ_(j)} B_j` is a Bruhat normal form `F` with
`L_j P_{γ_(j)} = G_j`, and:
* the omission case of Lemma 4.23(i), `γ_(j)(i_j) < γ_(j)(i_j+1)` and `(B_j)_{i_j,i_j+1} ≠ 0`,
  holds precisely at the omitted positions, with `t₋ = q_j`; otherwise Lemma 4.23(ii) applies
  with `t₊ = c_j` at a descent and `t₊ = 0` at an increasing step;
* exchanging columns `i_j, i_j + 1` and restoring Bruhat normal form by Lemma 4.23 gives the
  normal form `G` of `A P_{τ_(j+1)}` with upper factor `B_{j+1}`, lower factor
  `L_j (I + t E_{γ_(j)(i_j+1),γ_(j)(i_j)})` with `t = q_j` at an omission and
  `L_j (I + t₊ E_{γ_(j)(i_j),γ_(j)(i_j+1)})` otherwise, and `B_j P_{s_{i_j}} = g_j B_{j+1}`
  (4.39);
* the pivot valuations change by `R_{ν(q_j)}` in positions `γ_(j)(i_j), γ_(j)(i_j+1)` at an
  omission and are unchanged otherwise. -/
theorem marshRietsch_column_exchange (hred : (cs).IsReduced word) (e : Subexpression word)
    (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D)
    {A : U} (hA : InUpperBorel A.val)
    (hAG : SameFlag (marshRietschPrefix e q c word.length)
      (A.val * permBlock (wordPerm (n := m + 1) word)))
    (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) :
    ∃ B : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) D, B 0 = A.val ∧ ∀ j : Fin word.length,
      let i := word[j.val]
      let l := letterLeft (n := m + 1) i
      let r := letterRight (n := m + 1) i
      let Aj := A * Pm (wordPerm (n := m + 1) (word.take j.val))
      let a := divisionRingOrderedPivotValues ν ψ Aj 1
      let b := divisionRingOrderedPivotValues ν ψ (Aj * Pm (adjSwap (n := m + 1) i)) 1
      ∃ F : LowerBruhatForm Aj, F.upper.val = B j.val ∧ F.perm = e.prefixProd cs j.val ∧
        F.lower.val * permBlock F.perm = marshRietschPrefix e q c j.val ∧
        ((F.perm l < F.perm r ∧ F.upper.val l r ≠ 0) ↔ j ∈ subexprOmissions e) ∧
        (∀ hj : j ∈ subexprOmissions e, F.upper.val r r * (F.upper.val l r)⁻¹ = q ⟨j, hj⟩) ∧
        (∀ hj : j ∈ subexprDescents e, F.upper.val l r * (F.upper.val r r)⁻¹ = c ⟨j, hj⟩) ∧
        (j ∉ subexprOmissions e → j ∉ subexprDescents e →
          F.upper.val l r * (F.upper.val r r)⁻¹ = 0) ∧
        ∃ G : LowerBruhatForm (Aj * Pm (adjSwap (n := m + 1) i)),
          G.upper.val = B (j.val + 1) ∧ G.perm = e.prefixProd cs (j.val + 1) ∧
          G.lower.val * permBlock G.perm = marshRietschPrefix e q c (j.val + 1) ∧
          (∀ hj : j ∈ subexprOmissions e,
            G.lower.val = F.lower.val * shear (F.perm r) (F.perm l) (q ⟨j, hj⟩ : D)) ∧
          (j ∉ subexprOmissions e → G.lower.val = F.lower.val *
            shear (F.perm l) (F.perm r) (F.upper.val l r * (F.upper.val r r)⁻¹)) ∧
          B j.val * permBlock (adjSwap (n := m + 1) i) =
            marshRietschFactor e q c j * B (j.val + 1) ∧
          (∀ hj : j ∈ subexprOmissions e,
            (b (F.perm l), b (F.perm r)) =
              pivotReflect (ψ (val0 ν (q ⟨j, hj⟩ : D))) (a (F.perm l), a (F.perm r)) ∧
            ∀ k, k ≠ F.perm l → k ≠ F.perm r → b k = a k) ∧
          (j ∉ subexprOmissions e → b = a) := by
  obtain ⟨B, hB0, hB, hpre, hstep⟩ := exists_marshRietsch_chart hred e hd q c hA hAG
  refine ⟨B, hB0, fun j => ?_⟩
  intro i l r Aj a b
  set ρ := e.prefixProd cs j.val
  set s := adjSwap (n := m + 1) i
  obtain ⟨L, hL, hGL⟩ := marshRietschPrefix_lower e hd q c j.val
  obtain ⟨Bi, -, hBiB, hBBi⟩ := (hB j.val).exists_inv
  let Bu : U := ⟨B j.val, Bi, hBBi, hBiB⟩
  have hAj : Aj.val = L * permBlock ρ * B j.val := by
    change A.val * permBlock _ = _
    rw [hpre j.val, hGL]
  let Lu : U := Aj * Bu⁻¹ * Pm ρ⁻¹
  have hLu : Lu.val = L := by
    change Aj.val * Bi * permBlock ρ⁻¹ = L
    rw [hAj, Matrix.mul_assoc _ (B j.val), hBBi, Matrix.mul_one, Matrix.mul_assoc, permBlock_mul,
      mul_inv_cancel, permBlock_one, Matrix.mul_one]
  let F : LowerBruhatForm Aj := ⟨Lu, ρ, Bu, by rw [hLu]; exact hL, hB j.val, by
    refine Units.ext ?_
    change Aj.val = Lu.val * permBlock ρ * B j.val
    rw [hLu, hAj]⟩
  have hFl : F.lower.val = L := hLu
  have hFG : F.lower.val * permBlock F.perm = marshRietschPrefix e q c j.val := by
    rw [hFl, hGL]
  obtain ⟨hcrit, hq, hc, hup⟩ :=
    marshRietsch_step_entries e hd q c j (hB j.val) (hB (j.val + 1)) (hstep j)
  -- the next normal form, whichever case of Lemma 4.23 produces it
  have hnext (G : LowerBruhatForm (Aj * Pm s))
      (hG : Aj.val * permBlock s =
        marshRietschPrefix e q c j.val * marshRietschFactor e q c j * G.upper.val) :
      G.upper.val = B (j.val + 1) ∧ G.perm = e.prefixProd cs (j.val + 1) ∧
        G.lower.val * permBlock G.perm = marshRietschPrefix e q c (j.val + 1) := by
    obtain ⟨Fi, hFi⟩ := exists_positionProd_leftInv (word.take (j.val + 1))
      ((subexprSteps e).take (j.val + 1)) (marshRietschParams e q c)
    rw [← marshRietschPrefix_eq_positionProd] at hFi
    have hX : Aj.val * permBlock s = marshRietschPrefix e q c (j.val + 1) * B (j.val + 1) := by
      change A.val * permBlock _ * permBlock s = _
      rw [Matrix.mul_assoc, permBlock_mul, ← wordPerm_take_succ', hpre]
    rw [← marshRietschPrefix_succ, hX] at hG
    have hU := (cancel_left hFi hG).symm
    obtain ⟨Ci, -, hCiC, hCCi⟩ := (hB (j.val + 1)).exists_inv
    have hfac := congrArg Units.val G.factor_eq
    change Aj.val * permBlock s = G.lower.val * permBlock G.perm * G.upper.val at hfac
    rw [hX, hU] at hfac
    have hlow := (cancel_right hCCi hfac).symm
    obtain ⟨L', hL', hGL'⟩ := marshRietschPrefix_lower e hd q c (j.val + 1)
    refine ⟨hU, ?_, hlow⟩
    refine perm_eq_of_lowerUni G.lowerUni hL' inUpperBorel_one inUpperBorel_one ?_
    rw [Matrix.mul_one, Matrix.mul_one, hlow, hGL']
  by_cases hom : j ∈ subexprOmissions e
  · have hyp := hcrit.mp hom
    obtain ⟨hpiv1, hpiv2, G, -, hGl, hGf1, -⟩ := F.column_exchange_omission ν ψ i hyp.1 hyp.2
    have htm : F.upper.val r r * (F.upper.val l r)⁻¹ = (q ⟨j, hom⟩ : D) := (hq hom).symm
    rw [htm] at hpiv1 hGl hGf1
    have hg : marshRietschFactor e q c j = shear r l (q ⟨j, hom⟩ : D) := by
      rw [marshRietschFactor_eq]
      obtain ⟨hs, hv⟩ := marshRietsch_at_omission e q c hom
      rw [hs, hv]
      rfl
    obtain ⟨hU, hP, hlow⟩ := hnext G (by rw [hGf1, hFG, hg])
    refine ⟨F, rfl, rfl, hFG, hcrit.symm, fun hj => (hq hj).symm, fun hj => (hc hj).symm,
      fun hno => (hno hom).elim, G, hU, hP, hlow, fun _ => hGl, fun hno => (hno hom).elim,
      hstep j, fun _ => ⟨hpiv1, hpiv2⟩, fun hno => (hno hom).elim⟩
  · have hyp : ¬ (F.perm l < F.perm r ∧ F.upper.val l r ≠ 0) := fun h => hom (hcrit.mpr h)
    obtain ⟨hpiv, G, -, hGl, hGf1, -⟩ := F.column_exchange_selection ν ψ i hyp
    have hg := factor_of_not_omission e hd q c j hom hc (hup hom)
    obtain ⟨hU, hP, hlow⟩ := hnext G (by
      rw [hGf1, hFG, hg, Matrix.mul_assoc _ (shear _ _ _)])
    refine ⟨F, rfl, rfl, hFG, hcrit.symm, fun hj => (hom hj).elim, fun hj => (hc hj).symm,
      fun _ hdesc => by
        change B j.val l r * (B j.val r r)⁻¹ = 0
        rw [hup hom hdesc, zero_mul], G, hU, hP, hlow, fun hj => (hom hj).elim, fun _ => hGl,
      hstep j, fun hj => (hom hj).elim, fun _ => hpiv⟩

end Counting

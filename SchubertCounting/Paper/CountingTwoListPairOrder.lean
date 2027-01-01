module

public import SchubertCounting.Paper.CountingTwoListTables
public import SchubertCounting.Paper.CountingPreserveSetup

/-!
# Lemma 8.29 (i) at every pair of table points

The minimum entry order of a matrix over `D((π))` is `Preserve.minOrd`. This module proves that
the table blocks `f_α(S_X, S_Y)` have the same minimum entry order as the generic block at every
pair `S_X ∈ 𝒯_X`, `S_Y ∈ 𝒯_Y`, following the proof of Lemma 8.29:
* with `Y` generic, Proposition 7.48 in the first list (bound `s + 1`) gives the output at `S_X`
  the exact order of the generic output, with invertible initial matrix
  (`fixedTuple_scalar_profile`);
* with `S_X` fixed, the pencil in the second list has size `pt ≤ 2 h_X s`; Proposition 7.48 (with
  the preservation of determinant orders) in the second list
  (bound `4 h_X s + 1`),
  through the passive model of the generic second list, shows that `π^{d} f_α(S_X, Y)` is
  integral exactly when `π^{d} f_α(S_X, S_Y)` is, for every `d` (`productOutput_integral_iff`);
  hence the two minimum entry orders agree.

* `isIntMat_piScale_iff_minOrd`: `π^d M` is integral iff `-d ≤ minOrd M`.
* `minOrd_eq_of_piScale_iff`: equal integrality at every shift gives equal minimum orders.
* `minOrd_of_exactProfile`: an exact scalar profile of order `d` has minimum entry order `d`.
* `productOutput_minOrd`: the table blocks at every pair have the generic minimum entry order.
-/

@[expose] public section

namespace Counting.OrderMin

open FixedJoin Matrix SkewFields

noncomputable section

section MinOrd

variable {D D' : Type} [DivisionRing D] [DivisionRing D'] {α β γ δ : Type*}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

private theorem ordL_zero_eq (D : Type) [DivisionRing D] : ordL (0 : Laur D) = ⊤ := by
  simp [ordL]

/-- A matrix `π^d M` is integral exactly when `M` has minimum entry order at least `-d`. -/
theorem isIntMat_piScale_iff_minOrd (d : ℤ) (M : Matrix α β (Laur D)) :
    IsIntMat (piScale d M) ↔ ((-d : ℤ) : WithTop ℤ) ≤ Preserve.minOrd M := by
  unfold Preserve.minOrd
  rw [Finset.le_inf_iff]
  constructor
  · intro h x _
    by_cases hx : M x.1 x.2 = 0
    · rw [hx, ordL_zero_eq]
      exact le_top
    · rw [ordL_of_ne hx, WithTop.coe_le_coe]
      by_contra hlt
      apply coeffL_ordZ hx
      have hc := h x.1 x.2 (ordZ (M x.1 x.2) + d) (by omega)
      change coeffL (piPow d * M x.1 x.2) _ = 0 at hc
      rwa [coeffL_piPow_mul, add_sub_cancel_right] at hc
  · intro h i j e he
    change coeffL (piPow d * M i j) e = 0
    rw [coeffL_piPow_mul]
    have hle := h (i, j) (Finset.mem_univ _)
    by_cases hx : M i j = 0
    · rw [hx, coeffL_zero]
    · rw [ordL_of_ne hx, WithTop.coe_le_coe] at hle
      exact coeffL_lt_ordZ (by omega)

private theorem withTop_eq_of_le_iff {x y : WithTop ℤ}
    (h : ∀ n : ℤ, (n : WithTop ℤ) ≤ x ↔ (n : WithTop ℤ) ≤ y) : x = y := by
  induction x using WithTop.recTopCoe with
  | top =>
    induction y using WithTop.recTopCoe with
    | top => rfl
    | coe m =>
      have h1 := (h (m + 1)).mp le_top
      rw [WithTop.coe_le_coe] at h1
      omega
  | coe m =>
    induction y using WithTop.recTopCoe with
    | top =>
      have h1 := (h (m + 1)).mpr le_top
      rw [WithTop.coe_le_coe] at h1
      omega
    | coe k =>
      have h1 := (h m).mp le_rfl
      have h2 := (h k).mpr le_rfl
      rw [WithTop.coe_le_coe] at h1 h2
      rw [le_antisymm h2 h1]

/-- Two matrices with `π^d M` integral exactly when `π^d N` is, for every `d`, have the same
minimum entry order. -/
theorem minOrd_eq_of_piScale_iff {M : Matrix α β (Laur D)} {N : Matrix γ δ (Laur D')}
    (h : ∀ d : ℤ, IsIntMat (piScale d M) ↔ IsIntMat (piScale d N)) :
    Preserve.minOrd M = Preserve.minOrd N := by
  refine withTop_eq_of_le_iff fun n => ?_
  have hn := h (-n)
  rwa [isIntMat_piScale_iff_minOrd, isIntMat_piScale_iff_minOrd, neg_neg] at hn

private theorem exists_coeff_ne' [DecidableEq α] {M : Matrix α α (Laur D)} {n : ℤ}
    (hu : IsUnit (laurCoeffMat M n)) (e : α) : ∃ j, coeffL (M e j) n ≠ 0 := by
  obtain ⟨u, hu⟩ := hu
  by_contra h
  push Not at h
  have h1 := congrFun (congrFun u.mul_inv e) e
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun j _ => ?_))
  rw [hu]
  change coeffL (M e j) n * _ = 0
  rw [h j, zero_mul]

/-- A square matrix with an exact scalar profile of order `d` (zero for `d = ⊤`; otherwise an
invertible coefficient at `π^d` and no lower terms) has minimum entry order `d`, and its initial
matrix is invertible when it is nonzero. -/
theorem minOrd_of_exactProfile [DecidableEq α] [Nonempty α] {P : Matrix α α (Laur D)}
    {d : WithTop ℤ} (hP : ExactScalarProfile P d) :
    Preserve.minOrd P = d ∧ (P ≠ 0 → IsUnit (Preserve.initMat P)) := by
  rcases hP with ⟨rfl, rfl⟩ | ⟨n, rfl, hu, hlow⟩
  · exact ⟨by simp [Preserve.minOrd, ordL], fun h => (h rfl).elim⟩
  have hm : Preserve.minOrd P = n := by
    refine le_antisymm ?_ (Finset.le_inf fun x _ => ?_)
    · obtain ⟨e⟩ := ‹Nonempty α›
      obtain ⟨j, hj⟩ := exists_coeff_ne' hu e
      have hne : P e j ≠ 0 := fun h0 => hj (by rw [h0, coeffL_zero])
      refine (Finset.inf_le (f := fun z : α × α => ordL (P z.1 z.2))
        (Finset.mem_univ (e, j))).trans ?_
      change ordL (P e j) ≤ _
      rw [ordL_of_ne hne, WithTop.coe_le_coe]
      exact ordZ_le hj
    · by_cases hx : P x.1 x.2 = 0
      · change _ ≤ ordL (P x.1 x.2)
        rw [hx, ordL_zero_eq]
        exact le_top
      · change _ ≤ ordL (P x.1 x.2)
        rw [ordL_of_ne hx, WithTop.coe_le_coe]
        by_contra hlt
        exact coeffL_ordZ hx (hlow _ _ _ (by omega))
  refine ⟨hm, fun _ => ?_⟩
  change IsUnit (laurCoeffMat P (WithTop.untopD 0 (Preserve.minOrd P)))
  rw [hm, WithTop.untopD_coe]
  exact hu

end MinOrd

section Product

variable {E D S : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] {s hX hY h bound fixed active : ℕ}

private theorem activeOutput_rowScale' {α : Type*} [Fintype α] [DecidableEq α] (d : ℤ)
    (u v : Fin s → Laur E) (A : Matrix (Fin s × α) (Fin s × α) (Laur D)) :
    repeatRow (mapL (algebraMap E D) ∘ fun i => piPow d * u i) * A *
        repeatCol (mapL (algebraMap E D) ∘ v) =
      piScale d (repeatRow (mapL (algebraMap E D) ∘ u) * A *
        repeatCol (mapL (algebraMap E D) ∘ v)) := by
  have he : repeatRow (α := α) (mapL (algebraMap E D) ∘ fun i => piPow d * u i) =
      piScale d (repeatRow (mapL (algebraMap E D) ∘ u)) := by
    refine Matrix.ext fun i j => ?_
    simp only [repeatRow, Function.comp_apply, piScale, Matrix.of_apply, map_mul, mapL_piPow,
      mul_ite, mul_zero]
  rw [he, piScale_mul_endpoint, piScale_mul_endpoint]

/-- **Lemma 8.29 (i) at a pair of table points.** Under the hypotheses of
`productHasOrder_of_genericScalar` (the passive model of the generic second list, `T_X`
preserving fullness with bound `s + 1`, `T_Y` with bound `2 h_X s + 1`), the output block at
every pair of table points has the minimum entry order of the generic output, `+∞` included. -/
theorem productOutput_minOrd
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (ψ : E →+* S)
    (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h)
    (hPassive : PreservesFullness ψ (optLetter fun l => ρ (Y l)) bound)
    (hPassSize : 2 * hX * s + 1 ≤ bound)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E)
    (hActive : PreservesFullness (RingHom.id D)
      (fun l => (optLetter TX l).map (algebraMap E D)) active)
    (hActiveSize : s + 1 ≤ active)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed)
    (hFixedSize : 2 * hX * s + 1 ≤ fixed)
    (J : (Matrix (Fin s) (Fin s) (Laur (MNSeries (CostGroup ι 0) D)))ˣ)
    (hJ : J.val = letterPencilLaur (activeXCoeffs C Y)) (p : JoinPoint ι × JoinPoint κ) :
    Preserve.minOrd (productLaurOutput C TX TY eX eY u v p) =
      ordL (genericScalarOutput J (mapL (algebraMap E D) ∘ u)
        (mapL (algebraMap E D) ∘ v)) := by
  let uD := mapL (algebraMap E D) ∘ u
  let vD := mapL (algebraMap E D) ∘ v
  have hU := activeJoin_isUnit_of_generic TX eX p.1 hActive (by omega : s ≤ active)
    (activeXCoeffs C Y) (hJ ▸ J.isUnit)
  have hProf := fixedTuple_scalar_profile (joinPointTuple TX eX p.1) (p.1.finIndex hX)
    (joinPointTuple_none TX eX p.1) (joinPointTuple_map_preservesFullness TX eX p.1 hActive)
    hActiveSize (activeXCoeffs C Y) uD vD J hJ hU.unit hU.unit_spec
  have hx : 0 < hX := Nat.zero_lt_of_lt eX.isLt
  have : Nonempty (p.1.Index hX) := ⟨p.1.finIndex hX ⟨0, joinPoint_size_pos hx p.1⟩⟩
  rw [← (minOrd_of_exactProfile hProf.toExact).1]
  refine (minOrd_eq_of_piScale_iff fun d => ?_).symm
  have hSize : Fintype.card (Fin s × p.1.Index hX) ≤ 2 * hX * s := by
    rw [Fintype.card_prod, Fintype.card_fin, card_joinIndex]
    exact (Nat.mul_le_mul_left s (joinPoint_size_le hX p.1)).trans_eq (Nat.mul_comm _ _)
  have he := productOutput_integral_iff ρ ψ hφ Y hh hPassive C TX TY eX eY p.1 p.2
    (fun i => piPow d * u i) v hFixed (by omega) (by omega) hU.unit hU.unit_spec
  rw [activeOutput_rowScale', productLaurOutput_rowScale] at he
  exact he

end Product

section Model

variable {E D S : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  {g r t hX hY h : ℕ}

end Model

end

end Counting.OrderMin

module

public import SchubertCounting.Paper.CountingGenericCountIncidenceAlgebra
public import SchubertCounting.Paper.CountingGenericCountOpenGeometry
public import SchubertCounting.Paper.CountingGenericCountSpread
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # The Richardson pair count on a nonempty principal open -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties SchubertIntersections MvPolynomial
    BruhatIntervals.TypeA

variable {n : ℕ} {k : Type} [Field k] [IsAlgClosed k]
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "A" => LowerTargetRing n k
local notation "E" => GenericChartField n k

omit [IsAlgClosed k] in
private theorem genericChartTarget_coordinate (e : LowerPos n) :
    algebraMap A E (X e) = genericChartTarget n k e.row e.col := by
  rw [genericChartTarget, dite_eq_left e.col_le_row]
  exact IsScalarTower.algebraMap_apply A (FractionRing A) E (X e)

omit [IsAlgClosed k] in
private theorem genericChartCoordinateMap_injective : Function.Injective (algebraMap A E) := by
  intro f g h
  apply IsFractionRing.injective A (FractionRing A)
  apply (algebraMap (FractionRing A) E).injective
  simpa only [← IsScalarTower.algebraMap_apply] using h

omit [IsAlgClosed k] in
private theorem genericChartTarget_algebraicIndependent :
    AlgebraicIndependent k (fun e : LowerPos n => genericChartTarget n k e.row e.col) := by
  let f : A →ₐ[k] E := IsScalarTower.toAlgHom k A E
  have he : aeval (fun e : LowerPos n => genericChartTarget n k e.row e.col) = f := by
    ext e
    rw [aeval_X]
    exact (genericChartTarget_coordinate (k := k) e).symm
  change Function.Injective (aeval (fun e : LowerPos n => genericChartTarget n k e.row e.col))
  rw [he]
  exact genericChartCoordinateMap_injective

private theorem fin_embedding_iff_card_le (m : ℕ) (S : Type) [Finite S] :
    Nonempty (Fin m ↪ S) ↔ m ≤ Nat.card S := by
  constructor
  · rintro ⟨f⟩
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f f.injective
  · intro h
    let e : S ≃ Fin (Nat.card S) := Finite.equivFinOfCardEq rfl
    exact ⟨(Fin.castLEEmb h).trans e.symm.toEmbedding⟩

private noncomputable def lowerDiagonalProduct : A :=
  ∏ i : Fin n, X (LowerPos.mk i i le_rfl)

omit [IsAlgClosed k] in
private theorem lowerDiagonalProduct_ne_zero : (lowerDiagonalProduct : A) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _

omit [IsAlgClosed k] in
private theorem lowerTarget_isUnit_of_diagonal_ne_zero {K : Type} [Field K] [Algebra k K]
    (T : Mat K) (hT : IsLowerTri T)
    (h : aeval (fun e : LowerPos n => T e.row e.col) (lowerDiagonalProduct : A) ≠ 0) :
    IsUnit T := by
  apply lowerTarget_isUnit T hT
  intro i
  rw [lowerDiagonalProduct, map_prod] at h
  have hi := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  rwa [aeval_X] at hi

variable (u v w : Equiv.Perm (Fin n))
local notation "c" => schubertCoefficient u v w

private theorem generic_firstCell_solvable_iff
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (m : ℕ) :
    Nonempty (PairIncidenceAlgebra u v w m k →ₐ[A] E) ↔ m ≤ c := by
  let T := genericChartTarget n k
  have hT := genericChartTarget_isLowerTri n k
  have hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col) :=
    genericChartTarget_algebraicIndependent
  have hUnit : IsUnit T := lowerTarget_isUnit T hT (fun i => hAlg.ne_zero (LowerPos.mk i i le_rfl))
  have hNorm := schubert_normal_surj_of_indep_lower T hUnit hT hAlg
  obtain ⟨hf, -, ⟨e⟩⟩ := richardsonPair_finite_reduced_firstCell u v w hbal T hUnit hNorm
  have hScheme := generic_richardsonPair_scheme_count u v w hbal T hT hAlg
  let First := RichardsonFirstCell u v w T ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  let _ : Finite (RichardsonPairPoint u v w T hUnit) := richardsonPairPoint_finite u v w T hUnit hf
  let _ : Finite First := Finite.of_equiv _ e
  have hcard : Nat.card First = c := (Nat.card_congr e.symm).trans hScheme.2.2
  exact (pairIncidenceAlgebra_solvable_iff u v w m T hT ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
    (genericChartTarget_coordinate (k := k))).trans ((fin_embedding_iff_card_le m First).trans
      (by rw [hcard]))

/-- For every balanced triple and algebraically closed coefficient field there
is a nonempty principal open of lower triangular invertible targets where the
normalized pair scheme is finite and reduced of the prescribed cardinality.
The same open works over algebraically closed scalar extensions. -/
theorem exists_open_richardsonPair_scheme_count
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v) :
    ∃ p : A, p ≠ 0 ∧
      (∃ T : Mat k, IsLowerTri T ∧ IsUnit T ∧
        aeval (fun e : LowerPos n => T e.row e.col) p ≠ 0) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] (T : Mat K) (_ : IsLowerTri T),
        aeval (fun e : LowerPos n => T e.row e.col) p ≠ 0 →
        ∃ hU : IsUnit T,
          IsFinite ((richardsonPairIdeal u v w T hU).subschemeι ≫ FlagScheme.toSpec K n) ∧
          IsReduced (richardsonPairIdeal u v w T hU).subscheme ∧
          Nat.card (RichardsonPairPoint u v w T hU) = c := by
  obtain ⟨p₀, hp₀, hTrans⟩ := exists_lower_reference_open_over (K := k) (n := n)
  have hA : Function.Injective (algebraMap A E) := genericChartCoordinateMap_injective
  obtain ⟨d₁, hd₁, h₁⟩ := finiteType_solvable_on_principalOpen
    (B := PairIncidenceAlgebra u v w c k) hA
  obtain ⟨d₂, hd₂, h₂⟩ := finiteType_solvable_on_principalOpen
    (B := PairIncidenceAlgebra u v w (c + 1) k) hA
  let d := (lowerDiagonalProduct : A)
  let p := ((p₀ * d₁) * d₂) * d
  have hp : p ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hp₀ hd₁) hd₂) lowerDiagonalProduct_ne_zero
  refine ⟨p, hp, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : LowerPos n → k, aeval x p ≠ 0 := by
      by_contra! h
      apply hp
      apply MvPolynomial.funext
      intro x
      simpa only [map_zero, ← MvPolynomial.aeval_eq_eval] using h x
    let T : Mat k := (lowerPolynomialMatrix n k).map (aeval x).toRingHom
    have hT : IsLowerTri T := by
      intro i j hij
      change aeval x (if h : j ≤ i then X (LowerPos.mk i j h) else 0) = 0
      rw [dite_eq_right (not_le_of_gt hij), map_zero]
    have hxT : (fun e : LowerPos n => T e.row e.col) = x := by
      funext e
      change aeval x (if h : e.col ≤ e.row then X (LowerPos.mk e.row e.col h) else 0) = x e
      rw [dite_eq_left e.col_le_row]
      exact aeval_X x e
    have hxd : aeval x d ≠ 0 := by
      change aeval x (((p₀ * d₁) * d₂) * d) ≠ 0 at hx
      rw [map_mul] at hx
      exact (mul_ne_zero_iff.mp hx).2
    exact ⟨T, hT, lowerTarget_isUnit_of_diagonal_ne_zero T hT (hxT.symm ▸ hxd), hxT.symm ▸ hx⟩
  · intro K _ _ _ T hT he
    let ω (e : LowerPos n) := T e.row e.col
    let φ : A →ₐ[k] K := aeval ω
    have hEval : φ p ≠ 0 := he
    change φ (((p₀ * d₁) * d₂) * d) ≠ 0 at hEval
    rw [map_mul, map_mul, map_mul] at hEval
    obtain ⟨hh, hDiag⟩ := mul_ne_zero_iff.mp hEval
    obtain ⟨hh, hp₂⟩ := mul_ne_zero_iff.mp hh
    obtain ⟨hp₀, hp₁⟩ := mul_ne_zero_iff.mp hh
    have hU := lowerTarget_isUnit_of_diagonal_ne_zero T hT hDiag
    have hNorm := hTrans K T hU hT hp₀
    obtain ⟨hFinite, hReduced, ⟨e⟩⟩ := richardsonPair_finite_reduced_firstCell u v w hbal T hU hNorm
    let _ : Finite (RichardsonPairPoint u v w T hU) := richardsonPairPoint_finite u v w T hU hFinite
    let hDet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hU
    let First := RichardsonFirstCell u v w T hDet
    let _ : Finite First := Finite.of_equiv _ e
    let : Algebra A K := φ.toRingHom.toAlgebra
    have hx (j : LowerPos n) : algebraMap A K (X j) = T j.row j.col := aeval_X ω j
    have hAtLeast (l : ℕ) :
        Nonempty (PairIncidenceAlgebra u v w l k →ₐ[A] K) ↔ l ≤ Nat.card First :=
      (pairIncidenceAlgebra_solvable_iff u v w l T hT hDet hx).trans
          (fin_embedding_iff_card_le l First)
    have hLower : c ≤ Nat.card First := (hAtLeast c).mp ((h₁ K hp₁).mpr
      ((generic_firstCell_solvable_iff u v w hbal c).mpr le_rfl))
    have hUpper : ¬ c + 1 ≤ Nat.card First := fun h =>
      (Nat.not_succ_le_self c)
        ((generic_firstCell_solvable_iff u v w hbal (c + 1)).mp
            ((h₂ K hp₂).mp ((hAtLeast (c + 1)).mpr h)))
    have hCard : Nat.card First = c := le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hUpper)) hLower
    exact ⟨hU, hFinite, hReduced, (Nat.card_congr e).trans hCard⟩

end Counting


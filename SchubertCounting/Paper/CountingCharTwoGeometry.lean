module

public import SchubertCounting.Paper.CountingCharTwoTransfer
public import SchubertCounting.Paper.CountingGaussTransferChart
public import SchubertCounting.Paper.CountingGaussTransferReal
public import SchubertCounting.Paper.CountingSpanChartValues

/-!
# The flag span condition for scalar prime transfer

A rational anchor solve is an incidence in the original two charts. The
flag-span theorem recovers the values of both parameter lists. The values
of the independent anchors are target values at the observed positions.
-/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial Set

variable {n : ℕ} (u v w₀ : Equiv.Perm (Fin n))
local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w₀

/-- The indeterminates of the scalar graph of the triple `(a, a′, z)`. -/
abbrev TestVar := ScalarGraphVar a a′ z
private abbrev TestFrac := FractionRing (MvPolynomial (TestVar u v w₀) ℚ)

/-- The values of the parameters and anchors lie in the span of any
independent strictly Monge target along the scalar coefficient-cost path. -/
theorem padicScalarGraph_span_of_geometry
    (hbal : (permutationCoxeterSystem n).length w₀ =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a′)
    (lbl : Label n (numParams a a′ z)) (p : ℕ) [Fact p.Prime]
    (cost : (TestVar u v w₀ →₀ ℕ) →+ ℝ)
    (hn : ∀ e, scalarGraphNum a a′ z lbl e ≠ 0) (hd : scalarGraphDen a a′ z lbl ≠ 0)
    (h : ℝ) (hh : 0 ≤ h)
    (hm : IsStrictMongeValue (padicGraphValues p cost hn hd h))
    (hi : LinearIndependent ℚ (padicGraphValues p cost hn hd h)) :
    Submodule.span ℚ (range fun j : TestVar u v w₀ => cost (Finsupp.single j 1)) ≤
      Submodule.span ℚ (range (padicGraphValues p cost hn hd h)) := by
  classical
  let F := TestFrac u v w₀
  let φ : MvPolynomial (TestVar u v w₀) ℤ →+* F :=
    (algebraMap _ _).comp (MvPolynomial.map (Int.castRingHom ℚ))
  let ν := weightedGaussFrac (scaledPadicVal p h hh) cost
  let q (j : Fin (numParams a a′ z)) := φ (MvPolynomial.X (Sum.inl j))
  let t (j : AllowedPos z) := φ (MvPolynomial.X (Sum.inr j))
  let M := (scalarGraphInc a a′ z).map φ
  let A := M.submatrix (anchorRows z lbl) id
  let s := A⁻¹ *ᵥ t
  have hφ : Function.Injective φ := by
    change Function.Injective ((algebraMap (MvPolynomial (TestVar u v w₀) ℚ) F) ∘
      (MvPolynomial.map (Int.castRingHom ℚ)))
    exact (IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ Int.cast_injective)
  have hxvar (j : TestVar u v w₀) : φ (MvPolynomial.X j) ≠ 0 :=
    (map_ne_zero_iff φ hφ).mpr (MvPolynomial.X_ne_zero j)
  have hvalvar (j : TestVar u v w₀) :
      val0 ν (φ (MvPolynomial.X j)) = cost (Finsupp.single j 1) := by
    have he : φ (MvPolynomial.X j) = algebraMap (MvPolynomial (TestVar u v w₀) ℚ) F
        (MvPolynomial.X j) := by
      change algebraMap _ _ ((MvPolynomial.X j).map (Int.castRingHom ℚ)) = _
      rw [MvPolynomial.map_X]
    have hh : ν (φ (MvPolynomial.X j)) = ↑(cost (Finsupp.single j 1)) := by
      rw [he]
      change weightedGaussFrac (scaledPadicVal p h hh) cost
        (algebraMap (MvPolynomial (TestVar u v w₀) ℚ) F (MvPolynomial.X j)) = _
      rw [weightedGaussFrac_algebraMap, weightedGauss, MvPolynomial.support_X, Finset.inf_singleton,
        weightedTerm, MvPolynomial.coeff_X_same, AddValuation.map_one, zero_add]
    exact congrArg (WithTop.untopD 0) hh
  have hA : A.det = φ (scalarGraphDen a a′ z lbl) :=
    (φ.map_det ((scalarGraphInc a a′ z).submatrix (anchorRows z lbl) id)).symm
  have hden := (map_ne_zero_iff φ hφ).mpr hd
  have hAn : A.det ≠ 0 := hA.symm ▸ hden
  let X := shearX a z (xPart (paramCount a z) q)
  let Yi := shearXInv a′ z (yPart (paramCount a z) q)
  let g := X * Incidence.supportedMatrix s * Yi
  have hM : M = paramMatrix a a′ z q := by
    change ((formalMatZ a a′ z).map (rename Sum.inl).toRingHom).map φ = _
    rw [formalMatZ, paramMatrix_map, paramMatrix_map]
    congr 1
    funext j
    simp [q, Function.comp_def]
  have hg (e : LowerPos n) : g e.row e.col = ((M * A⁻¹) *ᵥ t) e := by
    change (X * Incidence.supportedMatrix s * Yi) e.row e.col = _
    rw [Incidence.supportedMatrix_eq_spaceElem, mul_spaceElem_mul_eq, ← mulVec_mulVec, hM]
    rfl
  have hnonzero (e : LowerPos n) : g e.row e.col ≠ 0 := by
    rw [hg]
    have he := congrFun (scalar_graph_cramer φ (scalarGraphInc a a′ z)
      (anchorRows z lbl) (fun j => MvPolynomial.X (Sum.inr j))) e
    change ((M * A⁻¹) *ᵥ t) e = φ (scalarGraphNum a a′ z lbl e) /
      φ (scalarGraphDen a a′ z lbl) at he
    rw [he]
    exact div_ne_zero ((map_ne_zero_iff φ hφ).mpr (hn e)) hden
  have hvalues : (fun e : LowerPos n => val0 ν (g e.row e.col)) =
      padicGraphValues p cost hn hd h := by
    funext e
    rw [hg]
    exact val0_scalarGraph_cramer a a′ z lbl p cost hh e (hn e) hd
  let dx := paramCount a z
  let dy := paramCount a′ z
  let x (i : Fin dx) := q (Fin.castAdd dy i)
  let y (j : Fin dy) := q (Fin.natAdd dx j)
  have hxe : extendParams x = xPart dx q := by
    funext j
    by_cases hj : j < dx
    · have hdj : j < numParams a a′ z := by dsimp [numParams, dx, dy] at *; omega
      simp [extendParams, xPart, hj, hdj, x, Fin.castAdd]
      rfl
    · simp [extendParams, xPart, hj]
  have hye : extendParams y = yPart dx q := by
    funext j
    by_cases hj : j < dy
    · have hdj : dx + j < numParams a a′ z := by dsimp [numParams, dx, dy] at *; omega
      simp [extendParams, yPart, hj, hdj, y, Fin.natAdd]
      rfl
    · have hdj : ¬ dx + j < numParams a a′ z := by dsimp [numParams, dx, dy] at *; omega
      simp [extendParams, yPart, hj, hdj]
  have hX := isLowerUni_shearX ha (xPart dx q)
  have hY := isLowerUni_shearXInv ha' (yPart dx q)
  have hgl : ∀ i j : Fin n, i < j → g i j = 0 :=
    fun i j hij => Incidence.sandwich_lower hX hY s hij
  have hgz : ∀ i j : Fin n, j ≤ i → g i j ≠ 0 :=
    fun i j hji => hnonzero (LowerPos.mk i j hji)
  have hEq : g = shearX a z (extendParams x) * Incidence.supportedMatrix s *
      shearXInv a′ z (extendParams y) := by rw [hxe, hye]
  obtain ⟨B, hB, he⟩ := Incidence.chart_relation_of_sandwich ha ha'
    (extendParams x) (extendParams y) s hEq (fun j => hgz j j le_rfl)
  have ⟨hSpanX, hSpanY⟩ := chart_values_in_target_span ν (AddMonoidHom.id ℝ) hbal ha ha'
    hgl hgz (hvalues.symm ▸ hm) (hvalues.symm ▸ hi)
    (fun i => hxvar (Sum.inl (Fin.castAdd dy i))) (fun j => hxvar (Sum.inl (Fin.natAdd dx j))) hB he
  have hAt (j : AllowedPos z) : g (anchorRows z lbl j).row (anchorRows z lbl j).col = t j := by
    rw [hg, ← mulVec_mulVec]
    change (A *ᵥ (A⁻¹ *ᵥ t)) j = _
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAn), one_mulVec]
  let S := Submodule.span ℚ (range (padicGraphValues p cost hn hd h))
  have hSpanX' (i : Fin dx) : cost (Finsupp.single (Sum.inl (Fin.castAdd dy i)) 1) ∈ S := by
    have he := hSpanX i
    change val0 ν (x i) ∈
      Submodule.span ℚ (range fun e : LowerPos n => val0 ν (g e.row e.col)) at he
    rw [hvalues, show x i = φ (MvPolynomial.X (Sum.inl (Fin.castAdd dy i))) from rfl, hvalvar] at he
    exact he
  have hSpanY' (i : Fin dy) : cost (Finsupp.single (Sum.inl (Fin.natAdd dx i)) 1) ∈ S := by
    have he := hSpanY i
    change val0 ν (y i) ∈
      Submodule.span ℚ (range fun e : LowerPos n => val0 ν (g e.row e.col)) at he
    rw [hvalues, show y i = φ (MvPolynomial.X (Sum.inl (Fin.natAdd dx i))) from rfl, hvalvar] at he
    exact he
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change cost (Finsupp.single j 1) ∈ S
  cases j with
  | inl j => exact Fin.addCases hSpanX' hSpanY' j
  | inr j =>
      apply Submodule.subset_span
      refine ⟨anchorRows z lbl j, ?_⟩
      rw [← hvalues]
      change val0 ν (g (anchorRows z lbl j).row (anchorRows z lbl j).col) = _
      rw [hAt]
      exact hvalvar (Sum.inr j)

/-- The scalar incidence reduction theorem using the certified flag-span statement. -/
theorem scalarGraph_reduced_iff_zero
    (hbal : (permutationCoxeterSystem n).length w₀ =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a′)
    (lbl : Label n (numParams a a′ z)) (p : ℕ) [Fact p.Prime]
    (cost : (TestVar u v w₀ →₀ ℕ) →+ ℝ)
    (hcard : Module.finrank ℚ
      (Submodule.span ℚ (range fun j : TestVar u v w₀ => cost (Finsupp.single j 1))) =
        Fintype.card (LowerPos n)) (ω : LowerPos n → ℝ) (hm : IsStrictMongeValue ω)
    (hind : LinearIndependent ℚ ω) :
    reducedGraphTest p cost (scalarGraphNum a a′ z lbl) (scalarGraphDen a a′ z lbl) ω ↔
      scalarGraphTestAtZero a a′ z lbl p cost ω := by
  let L := Submodule.span ℚ (range fun j : TestVar u v w₀ => cost (Finsupp.single j 1))
  let _ : FiniteDimensional ℚ L := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hw (m : TestVar u v w₀ →₀ ℕ) : cost m ∈ L := by
    have he : m.sum Finsupp.single = m := Finsupp.sum_single m
    rw [← he, Finsupp.sum, map_sum]
    apply L.sum_mem
    intro j _
    rw [show Finsupp.single j (m j) = m j • Finsupp.single j 1 by simp,
      map_nsmul]
    exact L.nsmul_mem (Submodule.subset_span (mem_range_self j)) _
  exact scalarGraph_reduced_iff_zero_of_span a a′ z lbl p cost ha ha' hcard hw
    isOpen_strictMongeValue_real hm hind fun hn hd h hh _ hm hi =>
      padicScalarGraph_span_of_geometry u v w₀ hbal ha ha' lbl p cost hn hd h hh hm hi

end Counting

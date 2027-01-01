module

public import SchubertCounting.Paper.CountingPerturbCompareRead
public import SchubertCounting.Paper.CountingChartsInverse
public import SchubertCounting.Paper.CountingPerturbCenterInverse

/-! # The two changes of chart are inverse

The reverse change has the same description starting in the new chart. Substituting the change
of chart `S` from the old chart to the new one into the reverse change `S'` gives the identity
(**`flagChange_comp`**): the varied flag `D P_π X(q̃) P_{z₁}` lies on the new chart (the prefix
solves give coordinates on the chart, with the Richardson condition), the substitution carries
the varied new chart to its parameters `q̂`, and the reverse reading `D' P_{π'} X(q̂) P_{z₂}`
returns `q̃` by the recovery of the parameters from the flag.
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {K : Type u} [Field K] {Γ₀ : Type*} [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

local notation "Ser" p:max => MvPowerSeries (Fin p × Fin h × Fin h) K

/-- The constant term of a scalar block. -/
theorem ccMat_algebraMap {σ : Type*} (c : K) :
    ccMat K h σ (algebraMap K (Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) c) =
      algebraMap K (Matrix (Fin h) (Fin h) K) c := by
  ext i l
  simp only [ccMat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp [MvPowerSeries.algebraMap_apply]

/-- A `K`-algebra map of series fixes the scalar blocks. -/
theorem mapMatrix_algebraMap {σ τ : Type*}
    (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K) (c : K) :
    (φ : MvPowerSeries σ K →+* MvPowerSeries τ K).mapMatrix (m := Fin h)
      (algebraMap K (Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) c) =
      algebraMap K (Matrix (Fin h) (Fin h) (MvPowerSeries τ K)) c := by
  refine Matrix.ext fun i l => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
  split_ifs
  · exact φ.commutes c
  · exact map_zero _

/-- **The reverse change of chart undoes the change of chart.** With the scalar centers on both
charts, `D' P_{π'} = (D P_π)⁻¹`, and the varied flag in the Richardson variety of the new chart,
substituting the change `S` into the reverse change `S'` gives the identity. -/
theorem flagChange_comp [NeZero h] {a₁ z₁ a₂ z₂ π π' : Equiv.Perm (Fin n)}
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁)
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) {d d' : Fin n → K} (hd : ∀ r, d r ≠ 0)
    {q q' : ℕ → K} (hw : IndepVals fun j : Fin (paramCount a₁ z₁) => v (q j))
    (hq : ∀ i, q i ≠ 0) (hq' : ∀ i, q' i ≠ 0) {b₀ b₀' : Matrix (Fin n) (Fin n) K}
    (hb₀ : InUpperBorel b₀) (hb₀' : InUpperBorel b₀')
    (hc : diagonal d * permBlock π * chartMatrix a₁ z₁ q = chartMatrix a₂ z₂ q' * b₀)
    (hc' : diagonal d' * permBlock π' * chartMatrix a₂ z₂ q' = chartMatrix a₁ z₁ q * b₀')
    (hMM : diagonal d' * permBlock π' * (diagonal d * permBlock π) = 1)
    (hR : InRichardson a₂ z₂ (rotRep d π a₁ z₁ q (relVar (K := K) (paramCount a₁ z₁) h)))
    (p : Fin (paramCount a₁ z₁) × Fin h × Fin h) :
    MvPowerSeries.subst (flagChange hz₂ d π a₁ z₁ q q' h) (flagChange hz₁ d' π' a₂ z₂ q' q h p) =
      X p := by
  have hs : HasSubst (flagChange hz₂ d π a₁ z₁ q q' h) := hasSubst_of_constantCoeff_zero fun p =>
    (flagChange_mem (v := v) hz₁ hz₂ hd hw hq' hb₀ hc p).2
  set Φ := (substAlgHom (R := K) hs).toRingHom.mapMatrix (m := Fin h)
  set G := rotRep d π a₁ z₁ q (relVar (K := K) (paramCount a₁ z₁) h)
  obtain ⟨Oc, hOi, hOii⟩ :=
    chartMatrix_coords_blocks (R := Ser (paramCount a₁ z₁)) h hz₂
  have hG₁ : G.map (ccMat K h _) = (chartMatrix a₂ z₂ (fun j => algebraMap K
      (Matrix (Fin h) (Fin h) (Ser (paramCount a₁ z₁))) (q' j)) *
        b₀.map (algebraMap K _)).map (ccMat K h _) := by
    rw [rotRep_map_const (relVar_const _ h), hc, Matrix.map_mul, Matrix.map_mul, Matrix.map_map,
      chartMatrix_map_hom, chartMatrix_map_hom]
    simp only [Function.comp_def, ccMat_algebraMap]
  have hread : ∀ j, IsReadable (Oc j) G := fun j =>
    isReadable_of_map_eq hG₁ (hOi _ (fun i => (isUnit_iff_ne_zero.2 (hq' i)).map _) _
      (inUpperBorel_map_hom _ hb₀) j).1
  obtain ⟨qh, bh, hqh, hbh, hGe, -⟩ := hOii G hR hread
  obtain ⟨bh', hbh', -, hbbh⟩ := hbh.exists_inv
  have hφC : ∀ c : K, substAlgHom (R := K) hs (C c) = C c := fun c => (substAlgHom hs).commutes c
  have hφ : ∀ x, Φ.toFun x = x.map (substAlgHom (R := K) hs) := fun x => rfl
  have hrel : ∀ j, j < paramCount a₂ z₂ →
      (C (q' j) : Ser (paramCount a₁ z₁)) • Φ (relVar (K := K) (paramCount a₂ z₂) h j) = qh j := by
    intro j hj
    have hpar : readPar K hz₂ G ⟨j, hj⟩ = qh j := by
      rw [hGe]; exact readPar_chart hz₂ hqh hbh _
    refine Matrix.ext fun i l => ?_
    have hX : substAlgHom (R := K) hs (X (⟨j, hj⟩, i, l)) =
        flagChange hz₂ d π a₁ z₁ q q' h (⟨j, hj⟩, i, l) := by
      rw [coe_substAlgHom, subst_X hs]
    have h1 : substAlgHom (R := K) hs ((1 : Matrix (Fin h) (Fin h) (MvPowerSeries _ K)) i l) =
        (1 : Matrix (Fin h) (Fin h) (MvPowerSeries _ K)) i l := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs
      exacts [map_one _, map_zero _]
    change C (q' j) * substAlgHom (R := K) hs (relVar (K := K) (paramCount a₂ z₂) h j i l) = _
    rw [relVar, Matrix.add_apply, Matrix.of_apply, dite_eq_left hj, map_add, hX, h1]
    simp only [flagChange]
    rw [add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hq' j), map_one, one_mul]
    exact congrFun (congrFun hpar i) l
  have hΦs : ∀ (c : K)
      (B : Matrix (Fin h) (Fin h) (Ser (paramCount a₂ z₂))),
      Φ ((C c : Ser (paramCount a₂ z₂)) • B) =
        (C c : Ser (paramCount a₁ z₁)) • Φ B := by
    intro c B
    refine Matrix.ext fun i l => ?_
    simp only [Φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_mul, hφC]
  set G'' := rotRep d' π' a₂ z₂ q' (relVar (K := K) (paramCount a₂ z₂) h)
  have hGG : G''.map Φ = chartMatrix a₁ z₁
      (fun k => (C (q k) : Ser (paramCount a₁ z₁)) •
        relVar (K := K) (paramCount a₁ z₁) h k) * bh' := by
    have e1 : chartMatrix a₂ z₂ qh = G * bh' := by rw [hGe, Matrix.mul_assoc, hbbh, Matrix.mul_one]
    rw [show G'' = _ from rotRep_eq_map d' π' a₂ z₂ q' _, Matrix.map_mul, chartMatrix_map_hom,
      Matrix.map_map]
    simp only [Function.comp_def, hΦs]
    rw [chartMatrix_congr' hz₂ (q' := qh) fun j hj => hrel j hj, e1,
      show G = _ from rotRep_eq_map d π a₁ z₁ q _,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have e2 : (diagonal d' * permBlock π').map (fun x => Φ (algebraMap K _ x)) *
        (diagonal d * permBlock π).map (algebraMap K _) = 1 := by
      simp only [Φ, AlgHom.toRingHom_eq_coe, mapMatrix_algebraMap]
      rw [← Matrix.map_mul, hMM, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [e2, Matrix.one_mul]
  have hqt : ∀ k, IsUnit ((C (q k) : Ser (paramCount a₁ z₁)) •
      relVar (K := K) (paramCount a₁ z₁) h k) := fun k =>
    isUnit_of_const_smul (hq k) (by
      refine Matrix.ext fun i l => ?_
      have := congrFun (congrFun (relVar_const (K := K) (paramCount a₁ z₁) h k) i) l
      simp only [Matrix.map_apply] at this
      simp [this])
  obtain ⟨k, i, l⟩ := p
  have hread'' := isReadable_rotRep hz₁ hq hb₀' hc' (relVar_const (K := K) (paramCount a₂ z₂) h) k
  rw [← coe_substAlgHom hs]
  simp only [flagChange]
  rw [map_sub, map_mul, hφC]
  change C (q k)⁻¹ * Φ (readPar K hz₁ G'' k) i l -
    substAlgHom (R := K) hs ((1 : Matrix (Fin h) (Fin h) _) i l) = _
  have h1' : substAlgHom (R := K) hs ((1 : Matrix (Fin h) (Fin h) (Ser (paramCount a₂ z₂))) i l) =
      (1 : Matrix (Fin h) (Fin h) (Ser (paramCount a₁ z₁))) i l := by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs
    exacts [map_one _, map_zero _]
  rw [h1', readPar_map Φ hz₁ hread'', hGG, readPar_chart hz₁ hqt hbh' k, Matrix.smul_apply,
    smul_eq_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hq k), map_one, one_mul, relVar,
    Matrix.add_apply, Matrix.of_apply, dite_eq_left k.isLt]
  rw [add_sub_cancel_left]

end Counting

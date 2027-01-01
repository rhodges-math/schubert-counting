module

public import SchubertCounting.Paper.CountingRankLatBasic

/-!
# The volume bound of the optimum formula

Take bases `G_V, G_R` of a feasible pair. For any substitution of size `h` the matrix
`(G_R⁻¹ ⊗ I_h) H(Y) (G_V ⊗ I_h) = ∑_f (G_R⁻¹ A_f G_V) ⊗ Y_f` is integral. Since a repeated basis
has volume exponent multiplied by `h`, additivity gives `h (vol R - vol V) ≤ orddet H(Y)`.

* `rawMat_extend`: the matrices `A_f` over `𝔻_K((π))` are the extensions of those over `𝔻((π))`;
* `conjPencil_apply`: the conjugated pencil is `∑_f (G_R⁻¹ A_f G_V) ⊗ Y_f`;
* `isIntMat_conj_of_feasible`: `G_R⁻¹ A_f G_V` is integral for a feasible pair;
* `isOrdDet_conjPencil`: the conjugated pencil has order `orddet H(Y) - h (vol R - vol V)`;
* `volume_bound`: **the volume bound** `h (vol R - vol V) ≤ orddet H(Y)`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Central

variable {K : Type*} [Field K] {r : ℕ}

/-- The constants of `𝔻_K` are central. -/
theorem constD_comm (c : K) (x : SkewD K r) : constD K r c * x = x * constD K r c :=
  Subtype.ext (Algebra.commutes c x.1)

/-- The constants of `𝔻_K((π))` are central. -/
theorem constL_comm (c : K) (x : Laur (SkewD K r)) : constL K r c * x = x * constL K r c :=
  laur_ext fun a => by
    change coeffL (MNSeries.C (constD K r c) * x) a = coeffL (x * MNSeries.C (constD K r c)) a
    rw [coeffL_C_mul, coeffL_mul_C, constD_comm]

/-- The constants of `𝔻_K((π))` are integral. -/
theorem isIntL_constL (c : K) : IsIntL (constL K r c) := isIntL_C _

/-- The reduction of a constant. -/
theorem redL_constL (c : K) : redL (constL K r c) = constD K r c := redL_C _

end Central

section Extend

variable {k : Type} [Field k] {r : ℕ} {K : Type} [Field K] [Algebra k K]

/-- `extendL` is the coefficientwise map of `extendD`. -/
theorem extendL_eq_mapL : extendL K r (k := k) = mapL (extendD K r) := rfl

/-- `extendL` on constants. -/
theorem extendL_constL (c : k) :
    extendL K r (constL k r c) = constL K r (algebraMap k K c) := by
  rw [extendL_eq_mapL]
  change mapL _ (MNSeries.C (constD k r c)) = MNSeries.C (constD K r (algebraMap k K c))
  rw [mapL_C, extendD_constD]

/-- `extendL` on the letters at costs `a`. -/
theorem extendL_letterL (a : Fin r → ℤ) (i : Fin r) :
    extendL K r (letterL k r a i) = letterL K r a i := by
  rw [extendL_eq_mapL, letterL, letterL, map_mul, mapL_piPow, mapL_C, extendD_letterD]

/-- Evaluation of noncommutative polynomials commutes with ring homomorphisms. -/
theorem map_ncEval {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (c : k →+* R) (X : Fin r → R)
    (p : NCPoly k r) : φ (ncEval c X p) = ncEval (φ.comp c) (φ ∘ X) p := by
  unfold ncEval
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [map_mul, map_list_prod, List.map_map]
  rfl

variable {s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)

omit [Fintype F] in
/-- **The matrices `A_f` over `𝔻_K((π))` are the extensions of those over `𝔻((π))`.** -/
theorem rawMat_extend (f : F) : P.rawMat K f = (P.rawMat k f).map (extendL K r) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, OptData.rawMat, OptData.rawMat, map_mul, extendL_eq_mapL, mapL_piPow,
    ← extendL_eq_mapL, map_ncEval]
  congr 2
  · exact RingHom.ext fun c => by
      simp only [RingHom.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
      exact (extendL_constL (K := K) c).symm
  · exact funext fun i => (extendL_letterL (k := k) (K := K) P.a i).symm

end Extend

/-- Basis vectors with entry `1` are integral. -/
theorem isIntL_single_one {D : Type*} [DivisionRing D] {n : Type*} [DecidableEq n] (j i : n) :
    IsIntL ((Pi.single j 1 : n → Laur D) i) := by
  rw [Pi.single_apply]
  split_ifs
  · exact isIntL_one
  · exact isIntL_zero

section Conj

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)
  {K : Type} [Field K] [Algebra k K] {h : ℕ}

/-- Entries of `(X ⊗ I_h) Z`. -/
theorem kronId_mul_apply {R : Type*} [Ring R] (X : Matrix (Fin s) (Fin s) R)
    (Z : Matrix (Fin s × Fin h) (Fin s × Fin h) R) (p q : Fin s × Fin h) :
    (kronId X * Z : Matrix (Fin s × Fin h) (Fin s × Fin h) R) p q =
      ∑ i, X p.1 i * Z (i, p.2) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [kronId_apply, ite_mul]

/-- Entries of `Z (X ⊗ I_h)`. -/
theorem mul_kronId_apply {R : Type*} [Ring R] (Z : Matrix (Fin s × Fin h) (Fin s × Fin h) R)
    (X : Matrix (Fin s) (Fin s) R) (p q : Fin s × Fin h) :
    (Z * kronId X : Matrix (Fin s × Fin h) (Fin s × Fin h) R) p q =
      ∑ j, Z p (j, q.2) * X j q.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [kronId_apply, mul_ite]

variable (r s) in
/-- `I_s ⊗ Y` with the constant entries of `Y` in `𝔻_K((π))`. -/
noncomputable def constMat (Y : Matrix (Fin h) (Fin h) K) :
    Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)) :=
  fun p q => if p.1 = q.1 then constL K r (Y p.2 q.2) else 0

/-- Entries of `(X ⊗ I_h)(I_s ⊗ Y)`. -/
theorem kronId_mul_constMat (X : Matrix (Fin s) (Fin s) (Laur (SkewD K r)))
    (Y : Matrix (Fin h) (Fin h) K) (p q : Fin s × Fin h) :
    (kronId X * constMat r s Y :
      Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) p q =
      X p.1 q.1 * constL K r (Y p.2 q.2) := by
  rw [kronId_mul_apply]
  simp [constMat, mul_ite]

/-- `I_s ⊗ Y` commutes with `X ⊗ I_h`, the entries of `Y` being central. -/
theorem constMat_mul_kronId (X : Matrix (Fin s) (Fin s) (Laur (SkewD K r)))
    (Y : Matrix (Fin h) (Fin h) K) :
    constMat r s Y * kronId X = kronId X * constMat r s Y := by
  refine Matrix.ext fun p q => ?_
  rw [mul_kronId_apply, kronId_mul_constMat]
  simp [constMat, ite_mul, constL_comm]

/-- `H(Y) = ∑_f (A_f ⊗ I_h)(I_s ⊗ Y_f)`. -/
theorem secondPencil_eq (Y : F → Matrix (Fin h) (Fin h) K) :
    P.secondPencil K Y = ∑ f, kronId (P.rawMat K f) * constMat r s (Y f) := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun f _ => (kronId_mul_constMat _ _ p q).symm

/-- **The conjugated pencil** `(G_R⁻¹ ⊗ I_h) H(Y) (G_V ⊗ I_h) = ∑_f (G_R⁻¹ A_f G_V) ⊗ Y_f`. -/
theorem conjPencil_apply (A B : Matrix (Fin s) (Fin s) (Laur (SkewD K r)))
    (Y : F → Matrix (Fin h) (Fin h) K) (p q : Fin s × Fin h) :
    (kronId A * P.secondPencil K Y * kronId B :
      Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) p q =
      ∑ f, (A * P.rawMat K f * B) p.1 q.1 * constL K r (Y f p.2 q.2) := by
  have : (kronId A * P.secondPencil K Y * kronId B :
      Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) =
      ∑ f, kronId (A * P.rawMat K f * B) * constMat r s (Y f) := by
    rw [secondPencil_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [kronId_mul, kronId_mul, Matrix.mul_assoc (kronId A), Matrix.mul_assoc (kronId _),
      constMat_mul_kronId, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [this, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun f _ => kronId_mul_constMat _ _ p q

omit [Fintype F] in
/-- For a feasible pair with bases `G_V`, `G_R` (`G_R⁻¹ = GRi`), `G_R⁻¹ A_f G_V` is integral. -/
theorem isIntMat_conj_of_feasible {V R : Set (Fin s → Laur (SkewD k r))}
    (hVR : P.IsFeasible V R) {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    (hV : latOf GV = V) (hR : latOf GR = R) (hRi : GRi * GR = 1) (f : F) :
    IsIntMat (GRi * P.rawMat k f * GV) := by
  intro i j
  have hx : GV *ᵥ Pi.single j 1 ∈ V := hV ▸ ⟨Pi.single j 1, isIntL_single_one j, rfl⟩
  obtain ⟨v, hv, he⟩ : P.rawMat k f *ᵥ (GV *ᵥ Pi.single j 1) ∈ latOf GR := hR ▸ hVR.2.2 f _ hx
  have : (GRi * P.rawMat k f * GV) i j = v i := by
    have h1 := congrArg (fun y => (GRi *ᵥ y) i) he
    simp only [Matrix.mulVec_mulVec, hRi, Matrix.one_mulVec] at h1
    rw [← h1, Matrix.mul_assoc GRi, mulVec_single_apply, mul_one]
  rw [this]
  exact hv i

/-- The conjugated pencil of a feasible pair is integral. -/
theorem isIntMat_conjPencil {V R : Set (Fin s → Laur (SkewD k r))}
    (hVR : P.IsFeasible V R) {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    (hV : latOf GV = V) (hR : latOf GR = R) (hRi : GRi * GR = 1)
    (Y : F → Matrix (Fin h) (Fin h) K) :
    IsIntMat (kronId (GRi.map (extendL K r)) * P.secondPencil K Y *
      kronId (GV.map (extendL K r))) := fun p q => by
  rw [conjPencil_apply]
  refine isIntL_sum _ fun f _ => isIntL_mul ?_ (isIntL_constL _)
  rw [rawMat_extend, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
  exact isIntL_mapL (isIntMat_conj_of_feasible P hVR hV hR hRi f _ _)

end Conj

section Bound

variable {D : Type*} [DivisionRing D] {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant order of an inverse. -/
theorem IsOrdDet.inv {G Gi : Matrix n n (Laur D)} {v : ℤ} (h : IsOrdDet G v) (hi : Gi * G = 1) :
    IsOrdDet Gi (-v) := by
  have hGi : IsUnit Gi := ⟨⟨Gi, G, hi, mul_eq_one_comm_of_divisionRing hi⟩, rfl⟩
  obtain ⟨c, hc⟩ := exists_isOrdDet hGi
  have h1 := hc.mul h
  rw [hi] at h1
  have := isOrdDet_unique h1 (isIntUnit_one.isOrdDet)
  rwa [show c = -v by omega] at hc

/-- A basis of a lattice of volume `v` has determinant order `v`. -/
theorem HasVol.isOrdDet_of_latOf {V : Set (n → Laur D)} {v : ℤ} (h : HasVol V v)
    {G : Matrix n n (Laur D)} (hG : latOf G = V) : IsOrdDet G v := by
  obtain ⟨G', hG', hGV, hd⟩ := h
  obtain ⟨U, hU, rfl⟩ := exists_intUnit_of_latOf_eq hG' (hGV.trans hG.symm)
  simpa using hd.mul hU.isOrdDet

end Bound

section Volume

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)
  {K : Type} [Field K] [Algebra k K] {h : ℕ}

/-- **The conjugated pencil has order `orddet H(Y) - h (vol R - vol V)`.** -/
theorem isOrdDet_conjPencil {V R : Set (Fin s → Laur (SkewD k r))} {vV vR e : ℤ}
    (hVv : HasVol V vV) (hRv : HasVol R vR) {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    (hV : latOf GV = V) (hR : latOf GR = R) (hRi : GRi * GR = 1)
    (Y : F → Matrix (Fin h) (Fin h) K) (he : IsOrdDet (P.secondPencil K Y) e) :
    IsOrdDet (kronId (GRi.map (extendL K r)) * P.secondPencil K Y *
      kronId (GV.map (extendL K r))) (e - h * (vR - vV)) := by
  have h1 : IsOrdDet (kronId (GRi.map (extendL K r)) : Matrix (Fin s × Fin h) _ _) (h * -vR) :=
    ((hRv.isOrdDet_of_latOf hR).inv hRi).mapL.kronId
  have h2 : IsOrdDet (kronId (GV.map (extendL K r)) : Matrix (Fin s × Fin h) _ _) (h * vV) :=
    (hVv.isOrdDet_of_latOf hV).mapL.kronId
  convert (h1.mul he).mul h2 using 1
  ring

/-- **The volume bound**: `h (vol R - vol V) ≤ orddet H(Y)` for every feasible pair and every full
substitution of size `h`. -/
theorem volume_bound {V R : Set (Fin s → Laur (SkewD k r))} {vV vR e : ℤ}
    (hVR : P.IsFeasible V R) (hVv : HasVol V vV) (hRv : HasVol R vR)
    (Y : F → Matrix (Fin h) (Fin h) K) (he : IsOrdDet (P.secondPencil K Y) e) :
    h * (vR - vV) ≤ e := by
  obtain ⟨GV, -, hV, -⟩ := id hVv
  obtain ⟨GR, hGR, hR, -⟩ := id hRv
  obtain ⟨GRi, hRi⟩ := hGR.exists_left_inv
  have := (isOrdDet_conjPencil P hVv hRv hV hR hRi Y he).nonneg
    (isIntMat_conjPencil P hVR hV hR hRi Y)
  linarith

end Volume

end Counting

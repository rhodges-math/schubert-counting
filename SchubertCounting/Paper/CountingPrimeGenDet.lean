module

public import SchubertCounting.Paper.CountingPrimeGenSq
public import SchubertCounting.Paper.CountingLatticeNatural
public import Mathlib.Algebra.Field.ZMod

/-!
# The determinant of the generic value of `H(Y)`

The determinant of the generic value of `H(Y)` is the image of the determinant of the incidence
square `H_ℓ(Y) = ∑_f A_{f,ℓ} ⊗ Y_f` with polynomial entries under the specialization `U_i ↦ X_i`,
`Y_f ↦ Y_f` (`Counting.det_primeGenVal_spec`). Hence, by the product bounds, it has no terms below
`ℓ h δ` (`Counting.coeff_det_primeGenVal_lt`), and at `Y_f = 1`, `h = 1`, over `𝕜 = 𝔽_{p₀}`, its
coefficient at `ℓ δ` is nonzero (`Counting.coeff_det_primeGenVal_one`).
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
  (κ : Fin (numParams a a' z) → ℤ)

/-- The determinant of the incidence square `H_ℓ(Y)` commutes with coefficient maps. -/
theorem det_incSquare_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {ℓ h : ℕ}
    (U : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A))
    (Y : (chartCols a' z).IncIdx → Matrix (Fin h) (Fin h) (LaurentSeries A)) :
    lsMap φ ((chartCols a' z).incSquare (sqAt a a' z L κ U) Y).det =
      ((chartCols a' z).incSquare (sqAt a a' z L κ fun i => (U i).map (lsMap φ))
        fun f => (Y f).map (lsMap φ)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ColSystem.incSquare_map, sqAt_map]

variable {K : Type} [Field K] {ℓ : ℕ} {k : Type} [Field k] [Algebra k K]
  {s m : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
  (τ : LowerPos n → ℤ) (gs : ℤ)

/-- **The determinant of the generic value of `H(Y)`** is the image of the determinant of `H_ℓ(Y)`
under any coefficient map sending `U` to the generic matrices and the `Y_f` to the given
second matrices. -/
theorem det_primeGenVal_spec {h : ℕ} (Y : Fin m → Matrix (Fin h) (Fin h) K) {B : Type*}
    [CommRing B] (φ : B →+* GenField K (paramCount a z) ℓ)
    (U : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries B))
    (Yb : (chartCols a' z).IncIdx → Matrix (Fin h) (Fin h) (LaurentSeries B))
    (hU : ∀ i, (U i).map (lsMap φ) = genUc i)
    (hY : ∀ f, (Yb f).map (lsMap φ) = (Y (eF f)).map fun y => HahnSeries.C (algebraMap K _ y)) :
    (flatMat (primeGenVal (primeData L k eS eF κ τ gs) Y ℓ)).det =
      lsMap φ ((chartCols a' z).incSquare (sqAt a a' z L κ U) Yb).det := by
  rw [det_incSquare_map, funext hU, funext hY, incSquare_eq_primeGenVal L (k := k) κ eS eF τ gs Y,
    det_submatrix_equiv_self]

/-- The variables of the product bounds: entries of the `U_i` and of the `Y_f`. -/
abbrev PrimePBVar (a a' z : Equiv.Perm (Fin n)) (ℓ h : ℕ) : Type :=
  (Fin (paramCount a z) × Fin ℓ × Fin ℓ) ⊕ ((chartCols a' z).IncIdx × Fin h × Fin h)

/-- The specialization `U_i ↦ X_i`, `Y_f ↦ Y_f` of the variables of the product bounds. -/
noncomputable def primeSpec {h : ℕ} (Y : Fin m → Matrix (Fin h) (Fin h) K) :
    MvPolynomial (PrimePBVar a a' z ℓ h) k →+* GenField K (paramCount a z) ℓ :=
  eval₂Hom ((algebraMap K _).comp (algebraMap k K))
    (Sum.elim (fun v => algebraMap (MvPolynomial _ K) _ (X v))
      fun y => algebraMap K _ (Y (eF y.1) y.2.1 y.2.2))

/-- **No terms below `ℓ h δ`** (by the product bounds), for the generic value of `H(Y)`. -/
theorem coeff_det_primeGenVal_lt {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hPB : ProductBounds a a' z L κ τ p) (hC : CostComparisons a a' z L κ τ) {h : ℕ}
    (hℓ : 0 < ℓ) (hh : 0 < h) (m₀ : Fin (numParams a a' z) →₀ ℕ)
    (hm₀ : IsLeastMono a a' z κ (anchorDetZ a a' z L) m₀)
    (hγ : ((anchorDetZ a a' z L).coeff m₀ : ZMod p) ≠ 0)
    (Y : Fin m → Matrix (Fin h) (Fin h) K) (u : ℤ)
    (hu : u < ℓ * h * monoWt a a' z κ m₀) :
    (flatMat (primeGenVal (primeData L (ZMod p) eS eF κ τ gs) Y ℓ)).det.coeff u = 0 := by
  obtain ⟨h1, -⟩ := hPB hC ℓ h hℓ hh m₀ hm₀ hγ
  rw [det_primeGenVal_spec L (k := ZMod p) κ eS eF τ gs Y (primeSpec (k := ZMod p) eF Y)
    (fun i => Matrix.of fun α β => HahnSeries.C (X (Sum.inl (i, α, β))))
    (fun f => Matrix.of fun β β' => HahnSeries.C (X (Sum.inr (f, β, β'))))
    (fun i => Matrix.ext fun α β => by
      simp only [Matrix.map_apply, Matrix.of_apply, genUc]
      rw [lsMap_C]
      simp [primeSpec])
    (fun f => Matrix.ext fun β β' => by
      simp only [Matrix.map_apply, Matrix.of_apply]
      rw [lsMap_C]
      simp [primeSpec]), lsMap_coeff, h1 u hu, map_zero]

/-- **The coefficient at `ℓ δ` at `Y_f = 1`** (by the product bounds), over `𝕜 = 𝔽_{p₀}`. -/
theorem coeff_det_primeGenVal_one {p : ℕ} [Fact p.Prime]
    (hPB : ProductBounds a a' z L κ τ p) (hC : CostComparisons a a' z L κ τ)
    (hℓ : 0 < ℓ) (m₀ : Fin (numParams a a' z) →₀ ℕ)
    (hm₀ : IsLeastMono a a' z κ (anchorDetZ a a' z L) m₀)
    (hγ : ((anchorDetZ a a' z L).coeff m₀ : ZMod p) ≠ 0) :
    (flatMat (primeGenVal (K := ZMod p) (primeData L (ZMod p) eS eF κ τ gs)
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) (ZMod p))) ℓ)).det.coeff
        (ℓ * 1 * monoWt a a' z κ m₀) ≠ 0 := by
  obtain ⟨-, h2, -⟩ := hPB hC ℓ 1 hℓ one_pos m₀ hm₀ hγ
  rw [Nat.cast_one] at h2
  set A0 := MvPolynomial (Fin (paramCount a z) × Fin ℓ × Fin ℓ) (ZMod p)
  set U0 : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A0) :=
    fun i => Matrix.of fun α β => HahnSeries.C (X (i, α, β))
  have e0 := det_primeGenVal_spec L (k := ZMod p) κ eS eF τ gs (K := ZMod p) (ℓ := ℓ)
    (fun _ => (1 : Matrix (Fin 1) (Fin 1) (ZMod p)))
    (algebraMap A0 (GenField (ZMod p) (paramCount a z) ℓ)) U0 (fun _ => 1)
    (fun i => Matrix.ext fun α β => by
      simp only [U0, Matrix.map_apply, Matrix.of_apply, genUc]
      rw [lsMap_C])
    (fun f => by
      ext β β'
      simp only [Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp)
  have e1 := det_incSquare_map L κ (rename (R := ZMod p)
    (Sum.inl : _ → PrimePBVar a a' z ℓ 1)).toRingHom (h := 1) U0 (fun _ => 1)
  rw [e0, lsMap_coeff]
  intro hz
  apply h2
  have hz' := IsFractionRing.injective A0 (GenField (ZMod p) (paramCount a z) ℓ)
    (hz.trans (map_zero _).symm)
  have e2 : (fun i => (U0 i).map (lsMap (rename (R := ZMod p)
      (Sum.inl : _ → PrimePBVar a a' z ℓ 1)).toRingHom)) =
      fun i => Matrix.of fun α β => HahnSeries.C (X (Sum.inl (i, α, β))) := by
    funext i
    refine Matrix.ext fun α β => ?_
    simp only [U0, Matrix.map_apply, Matrix.of_apply]
    rw [lsMap_C]
    simp
  rw [e2, show (fun f => ((1 : Matrix (Fin 1) (Fin 1) (LaurentSeries A0)) : Matrix _ _ _).map
      (lsMap (rename (R := ZMod p) (Sum.inl : _ → PrimePBVar a a' z ℓ 1)).toRingHom)) =
      fun _ => 1 from
    funext fun _ => Matrix.map_one _ (map_zero _) (map_one _)] at e1
  rw [← e1, lsMap_coeff, hz', map_zero]

end Counting

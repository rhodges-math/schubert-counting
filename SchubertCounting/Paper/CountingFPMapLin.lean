module

public import SchubertCounting.Paper.CountingFPNormRankBord
public import SchubertCounting.SkewFields.Constants

/-!
# Extending the coefficient field of a linear system

Changing constants commutes with the bordered system code and with the evaluated output.
-/

@[expose] public section

namespace Counting.OptFP

open FPLinearAlgebra LinearProgramming SkewFields SkewFP FPNormRank Matrix

/-- Change the constants of a signed linear system by a field homomorphism. -/
def mapLin {k K : Type} [Field k] [Field K] {ι m q p : Type}
    (ψ : k →+* K) (S : LinSystem k ι m q p) : LinSystem K ι m q p :=
  ⟨S.Q₀.map ψ, fun l => (S.Qℓ l).map ψ, S.B.map ψ, S.C.map ψ⟩

private theorem bordL_mapLin {k K : Type} [Field k] [Field K] {g : ℕ} {m q p : Type}
    (ψ : k →+* K) (S : LinSystem k (Fin g) m q p) (l : ℕ) :
    bordL (mapLin ψ S) l = (bordL S l).map ψ := by
  unfold bordL
  split_ifs
  · ext (x | x) (y | y) <;> simp [mapLin, LinSystem.bord₀]
  · ext (x | x) (y | y) <;> simp [mapLin, LinSystem.bordℓ]
  · ext x y
    simp

/-- Reading an entry of a bordered system commutes with a ring homomorphism of the coefficients. -/
theorem sysAt_mapLin {F H : FieldCode} {z z' : List Bool} {g m n e : ℕ}
    (ψ : F.K z →+* H.K z') (S : Fin e → LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
    (f l i j : ℕ) :
    sysAt H z' (fun t => mapLin ψ (S t)) f l i j = ψ (sysAt F z S f l i j) := by
  unfold sysAt
  split_ifs
  · rw [bordAt_eq_bordL, bordAt_eq_bordL]
    split_ifs
    · rw [bordL_mapLin, Matrix.map_apply]
    · exact (map_zero _).symm
  · exact (map_zero _).symm

section Extension

variable {k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}

private theorem extendConst_letter (a : Fin r → ℤ) (l : Fin r × Bool) :
    extendConst a (MNSeries.of ((costProj a).letter l) : SeriesField k (Fin r) a) =
      (MNSeries.of ((costProj a).letter l) : SeriesField K (Fin r) a) := by
  ext w
  simp only [extendConst, MNSeries.coeff_mapCoeffHom, MNSeries.of_apply, MNSeries.coeff_single]
  split_ifs <;> simp

/-- Changing constants in a system square commutes with evaluating its signed letters. -/
theorem mapLin_square {m q p : Type}
    (S : LinSystem k (Fin r) m q p) (a : Fin r → ℤ) :
    (mapLin (algebraMap k K) S).square a = (S.square a).map (extendConst a) := by
  refine Matrix.ext fun i j => ?_
  change affSeries a (algebraMap k K (S.Q₀ i j)) (fun l => algebraMap k K (S.Qℓ l i j)) =
    extendConst a (affSeries a (S.Q₀ i j) (fun l => S.Qℓ l i j))
  unfold affSeries
  rw [map_add (extendConst a), map_sum (extendConst a), extendConst_algebraMap]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_mul, extendConst_algebraMap, extendConst_letter]

private theorem mapLin_inMat {m q p : Type}
    (S : LinSystem k (Fin r) m q p) (a : Fin r → ℤ) :
    (mapLin (algebraMap k K) S).inMat a = (S.inMat a).map (extendConst a) :=
  Matrix.ext fun i j => (extendConst_algebraMap a (S.B i j)).symm

private theorem mapLin_outMat {m q p : Type}
    (S : LinSystem k (Fin r) m q p) (a : Fin r → ℤ) :
    (mapLin (algebraMap k K) S).outMat a = (S.outMat a).map (extendConst a) :=
  Matrix.ext fun i j => (extendConst_algebraMap a (S.C i j)).symm

/-- Extending constants takes a certified system solution to the solution of the new system. -/
theorem mapLin_value {m q p : Type} [Fintype m] [DecidableEq m]
    (S : LinSystem k (Fin r) m q p) (a : Fin r → ℤ)
    (Qi : Matrix m m (SeriesField k (Fin r) a))
    (h₁ : S.square a * Qi = 1) (h₂ : Qi * S.square a = 1) :
    let S' := mapLin (algebraMap k K) S
    let Qi' := Qi.map (extendConst (K := K) a)
    S'.square a * Qi' = 1 ∧ Qi' * S'.square a = 1 ∧
      S'.outMat a * Qi' * S'.inMat a = (S.outMat a * Qi * S.inMat a).map (extendConst a) := by
  dsimp only
  rw [mapLin_square, mapLin_outMat, mapLin_inMat]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h₁, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, h₂, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, ← Matrix.map_mul]

end Extension

end Counting.OptFP

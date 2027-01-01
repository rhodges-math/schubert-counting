module

public import SchubertCounting.Paper.CountingRankLeadingTheta
public import SchubertCounting.Paper.CountingRankFiniteDet
public import SchubertCounting.Paper.CountingRankOptBound

/-!
# `H_ℓ(θ)`, `E_{0,ℓ}(θ)` and `Σ_ℓ` as evaluations (for the leading-data test)

Once the coefficients of the entries of `H`, `E_0` and `Σ` lie in the domain of the evaluation at
the `U_i(θ)`, the matrices `H_ℓ(θ)`, `E_{0,ℓ}(θ)`, `Σ_ℓ` of the leading-data test are the flattened
entrywise evaluations of `H`, `E_0`, `Σ`: the evaluation is a ring map on coefficients, so it
commutes with the evaluation of the noncommutative polynomials `B_f` and with the powers of `π`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

namespace OptData

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)
  {K : Type} [Field K] [Algebra k K] {ℓ : ℕ} (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K)

/-- The constants into `serSub` of the domain at `U_i(θ)`. -/
noncomputable def constSer : k →+* serSub (G := Multiplicative ℤ) (domSub k (thetaMat Z)) :=
  (constL k r).codRestrict _ fun c => constL_mem_serSub c

omit [Fintype F] in
/-- The letters `π^{a_i} U_i` in `serSub` of the domain at `U_i(θ)`. -/
noncomputable def letterSer (i : Fin r) : serSub (G := Multiplicative ℤ) (domSub k (thetaMat Z)) :=
  ⟨compLetter P.a (some i), compLetter_mem_serSub P.a (some i)⟩

/-- The constants in `K(θ)((π))`. -/
theorem algebraMap_laurent_ratFunc (c : k) :
    algebraMap k (LaurentSeries (RatFunc K)) c =
      HahnSeries.C (algebraMap K (RatFunc K) (algebraMap k K c)) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    ← IsScalarTower.algebraMap_apply]

/-- The evaluated constants are the constants of `Mat_ℓ(K(θ)((π)))`. -/
theorem evalSer_comp_constSer :
    (evalSer k (thetaMat Z)).comp (constSer Z) = thetaConst (K := K) (ℓ := ℓ) := by
  refine RingHom.ext fun c => ?_
  show evalSer k (thetaMat Z) ⟨constL k r c, constL_mem_serSub c⟩ = _
  refine (evalSer_constL (W := thetaMat Z) c).trans ?_
  rw [thetaConst, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal]
  congr 1
  funext _
  rw [Pi.algebraMap_apply, Pi.algebraMap_apply, algebraMap_laurent_ratFunc, Algebra.algebraMap_self,
    RingHom.id_apply]

omit [Fintype F] in
/-- The evaluated letters are `π^{a_i} U_i(θ)`. -/
theorem evalSer_letterSer : evalSer k (thetaMat Z) ∘ P.letterSer Z = P.thetaLetter Z := by
  funext i
  exact evalSer_compLetter P.a (some i)

omit [Fintype F] in
/-- Noncommutative polynomials evaluated inside `serSub`. -/
theorem coe_ncEval_ser (p : NCPoly k r) :
    ((ncEval (constSer Z) (P.letterSer Z) p : serSub (G := Multiplicative ℤ) _) :
      Laur (SkewD k r)) = ncEval (constL k r) (letterL k r P.a) p := by
  exact map_ncEval (serSub (domSub k (thetaMat Z))).subtype (constSer Z) (P.letterSer Z) p

omit [Fintype F] in
/-- The evaluation of `π^e p((π^{a_i} U_i)_i)`. -/
theorem evalSer_term (e : ℤ) (p : NCPoly k r)
    (h : piPow e * ncEval (constL k r) (letterL k r P.a) p ∈ serSub (domSub k (thetaMat Z))) :
    evalSer k (thetaMat Z) ⟨_, h⟩ =
      HahnSeries.single e (1 : RatFunc K) • ncEval (thetaConst (K := K)) (P.thetaLetter Z) p := by
  have e1 : (⟨_, h⟩ : serSub (G := Multiplicative ℤ) (domSub k (thetaMat Z))) =
      ⟨piPow e, piPow_mem_serSub e⟩ * ncEval (constSer Z) (P.letterSer Z) p :=
    Subtype.ext (by rw [Subring.coe_mul, coe_ncEval_ser])
  rw [e1, map_mul, evalSer_piPow, map_ncEval, evalSer_comp_constSer, evalSer_letterSer,
    Matrix.smul_eq_diagonal_mul]

omit [Fintype F] in
/-- The entries of `A_f`. -/
theorem rawMat_apply (f : F) (i j : Fin s) :
    P.rawMat k f i j = piPow (P.b f) * ncEval (constL k r) (letterL k r P.a) (P.B f i j) := by
  rw [rawMat]
  congr 2

omit [Fintype F] in
/-- The entries of `A_f` have coefficients in the domain at `U_i(θ)`. -/
theorem rawMat_mem (f : F) (i j : Fin s) :
    P.rawMat k f i j ∈ serSub (domSub k (thetaMat Z)) := by
  rw [rawMat_apply, ← coe_ncEval_ser P Z]
  exact mul_mem (piPow_mem_serSub _) (Subtype.property _)

/-- The entries of `H` have coefficients in the domain at `U_i(θ)`. -/
theorem pencilSum_mem (i j : Fin s) : P.pencilSum i j ∈ serSub (domSub k (thetaMat Z)) := by
  rw [pencilSum, Matrix.sum_apply]
  exact sum_mem fun f _ => P.rawMat_mem Z f i j

omit [Fintype F] in
/-- The entries of `E_0` have coefficients in the domain at `U_i(θ)`. -/
theorem obsMat_mem {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ)
    (i : Fin t) (j : Fin s) : P.obsMat E0 e0 i j ∈ serSub (domSub k (thetaMat Z)) := by
  rw [obsMat, ← coe_ncEval_ser P Z]
  exact mul_mem (piPow_mem_serSub _) (Subtype.property _)

omit [Fintype F] in
/-- The entries of `Σ` have coefficients in the domain at `U_i(θ)`. -/
theorem sigmaMat_mem (i j : Fin s) : P.sigmaMat i j ∈ serSub (domSub k (thetaMat Z)) :=
  diag_mem_serSub P.g i j

end OptData

end Counting

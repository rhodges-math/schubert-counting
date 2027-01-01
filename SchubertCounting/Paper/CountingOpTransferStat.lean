module

public import SchubertCounting.Paper.CountingOpTransferFields
public import SchubertCounting.Paper.CountingGaussTransferGaussSubstitution

/-! # From `K(q, 𝐗, 𝐘, T)` to `K(q, H, T)`

* `statEmb`: `𝐗_i ↦ Id + H_i`, `𝐘_j ↦ (Id + H_{ℓ(v)+j})ᵀ`, `q ↦ q`, `T ↦ T`; it is the
  renaming `statEquiv` followed by the translation by the identity (`shiftB`).
* `statEmb_val`: at `τ = 0` it carries the valuation of Proposition 5.31(ii) to the Gauss valuation
  `ν^δ` on `K(q, 𝐗, 𝐘, T)` trivial on `K` with `0` on the entries of `𝐗, 𝐘` (Corollary 5.8): the
  translation has cost zero.
* `psiE`: `Ψ^(h)_𝒜(q, Id + H, (Id + H)ᵀ, T)` over `K(q, H, T)`; `statEmb_psi` and `pathEmb_psi`.
* `isUnit_opAnchor_stat_iff`, `isUnit_opAnchor_path_iff`: invertibility of `𝓜_𝒜` in the three
  fields.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec GaussSeries GenReal CyclicText

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (m : ℕ) (K : Type) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "pv" => paramCount α ζ
local notation "pu" => paramCount α′ ζ
local notation "GV" => GVar m (Fin (numParams α α′ ζ)) (ZIdx u v w)

/-- The renaming `𝐗_i ↦ H_i`, `(𝐘_j)_{bc} ↦ (H_{ℓ(v)+j})_{cb}`, `q ↦ q`, `T ↦ T`. -/
def statEquiv : OpVar u v w (m + 1) ≃ GV where
  toFun
    | Sum.inl (i, bc) => Sum.inr (Sum.inl (Fin.castAdd pu i), bc)
    | Sum.inr (Sum.inl (j, bc)) => Sum.inr (Sum.inl (Fin.natAdd pv j), (bc.2, bc.1))
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inl i
    | Sum.inr (Sum.inr (Sum.inr (a, bc))) => Sum.inr (Sum.inr a, bc)
  invFun
    | Sum.inl i => Sum.inr (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inl i, bc) =>
        Sum.elim (fun i' => Sum.inl (i', bc)) (fun j => Sum.inr (Sum.inl (j, (bc.2, bc.1))))
          ((finSumFinEquiv (m := pv) (n := pu)).symm i)
    | Sum.inr (Sum.inr a, bc) => Sum.inr (Sum.inr (Sum.inr (a, bc)))
  left_inv x := by
    rcases x with ⟨i, bc⟩ | ⟨j, bc⟩ | i | ⟨a, bc⟩
    · change Sum.elim _ _ ((finSumFinEquiv (m := pv) (n := pu)).symm (Fin.castAdd pu i)) = _
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    · change Sum.elim _ _ ((finSumFinEquiv (m := pv) (n := pu)).symm (Fin.natAdd pv j)) = _
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    · rfl
    · rfl
  right_inv x := by
    rcases x with i | ⟨i | a, bc⟩
    · rfl
    · rcases hi : (finSumFinEquiv (m := pv) (n := pu)).symm i with j | j
      · have hij : i = Fin.castAdd pu j := by
          have h0 := (finSumFinEquiv (m := pv) (n := pu)).apply_symm_apply i
          rw [hi, finSumFinEquiv_apply_left] at h0
          exact h0.symm
        subst hij
        dsimp only
        rw [finSumFinEquiv_symm_apply_castAdd]
        rfl
      · have hij : i = Fin.natAdd pv j := by
          have h0 := (finSumFinEquiv (m := pv) (n := pu)).apply_symm_apply i
          rw [hi, finSumFinEquiv_apply_right] at h0
          exact h0.symm
        subst hij
        dsimp only
        rw [finSumFinEquiv_symm_apply_natAdd]
        rfl
    · rfl

/-- The translation `H ↦ H + Id`: `1` at the diagonal entries of the `H_i`. -/
def shiftB : GV → K
  | Sum.inr (Sum.inl _, bc) => if bc.1 = bc.2 then 1 else 0
  | _ => 0

/-- The translation of `K[q, H, T]`. -/
def shiftHom : MvPolynomial GV K →ₐ[K] MvPolynomial GV K :=
  aeval fun x => X x + C (shiftB u v w m K x)

/-- The shift of variables is injective. -/
theorem shiftHom_injective : Function.Injective (shiftHom u v w m K) := by
  have h : (aeval fun x => (X x - C (shiftB u v w m K x) : MvPolynomial GV K)).comp
      (shiftHom u v w m K) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [shiftHom]
  intro p q hpq
  have := congrArg (aeval fun x => (X x - C (shiftB u v w m K x) : MvPolynomial GV K)) hpq
  rwa [← AlgHom.comp_apply, h, ← AlgHom.comp_apply, h] at this

/-- The polynomial map `K[q, 𝐗, 𝐘, T] → K[q, H, T]`. -/
def statPoly : MvPolynomial (OpVar u v w (m + 1)) K →+* MvPolynomial GV K :=
  (shiftHom u v w m K).toRingHom.comp (rename (statEquiv u v w m)).toRingHom

/-- The polynomial map `statPoly` is injective. -/
theorem statPoly_injective : Function.Injective (statPoly u v w m K) :=
  (shiftHom_injective u v w m K).comp (rename_injective _ (statEquiv u v w m).injective)

/-- **`K(q, 𝐗, 𝐘, T) → K(q, H, T)`.** -/
def statEmb : opField u v w (m + 1) K →+* EField u v w m K :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial GV K) (EField u v w m K)).comp
    (statPoly u v w m K)) ((IsFractionRing.injective _ _).comp (statPoly_injective u v w m K))

/-- On polynomials, `statEmb` is `statPoly`. -/
theorem statEmb_algebraMap (p : MvPolynomial (OpVar u v w (m + 1)) K) :
    statEmb u v w m K (algebraMap _ _ p) = algebraMap _ _ (statPoly u v w m K p) := by
  rw [statEmb]
  exact IsFractionRing.lift_algebraMap _ _

variable {b : ℕ}

/-- At `τ = 0`, `statEmb` carries the valuation of Proposition 5.31(ii) to `ν^δ`. -/
theorem statEmb_val (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ : ℝ)
    (x : opField u v w (m + 1) K) :
    Counting.weightedGaussFrac zeroConstantValuation (gaussCosts (eWeights u v w m L ω δ 0))
        (statEmb u v w m K x) =
      trivialGauss (realPriority δ b ∘ opCosts u v w (m + 1) ω L) x := by
  have hb (y : GV) : ((eWeights u v w m L ω δ 0 y : ℝ) : WithTop ℝ) ≤
      zeroConstantValuation (shiftB u v w m K y) := by
    rcases y with i | ⟨i | a, bc⟩
    · simp [shiftB]
    · by_cases hbc : bc.1 = bc.2
      · simp [shiftB, hbc, eWeights, realWeights]
      · simp [shiftB, hbc]
    · simp [shiftB]
  have hpoly (p : MvPolynomial (OpVar u v w (m + 1)) K) :
      weightedGauss zeroConstantValuation (gaussCosts (eWeights u v w m L ω δ 0))
        (statPoly u v w m K p) =
      weightedGauss zeroConstantValuation
        (gaussCosts (realPriority δ b ∘ opCosts u v w (m + 1) ω L)) p := by
    have h1 := weightedGaussVal_translate_zero_cost zeroConstantValuation
      (eWeights u v w m L ω δ 0) (shiftB u v w m K) hb (rename (statEquiv u v w m) p)
    rw [weightedGaussVal_apply, weightedGaussVal_apply] at h1
    change weightedGauss _ _ (shiftHom u v w m K (rename (statEquiv u v w m) p)) = _
    rw [shiftHom, h1]
    refine weightedGauss_rename_of_costs _ (statEquiv u v w m).injective _ _ _ (fun x => ?_) p
    rw [gaussCosts_mapDomain]
    congr 2
    funext y
    rcases y with ⟨i, bc⟩ | ⟨j, bc⟩ | i | ⟨a, bc⟩ <;>
      simp [eWeights, realWeights, opCosts, statEquiv] <;> rfl
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective
    (A := MvPolynomial (OpVar u v w (m + 1)) K) x
  rw [map_div₀, statEmb_algebraMap, statEmb_algebraMap, AddValuation.map_div,
    AddValuation.map_div, weightedGaussFrac_algebraMap, weightedGaussFrac_algebraMap, trivialGauss,
    weightedGaussFrac_algebraMap, weightedGaussFrac_algebraMap, hpoly, hpoly]

/-- The parameters `Id + H_i` over `K(q, H, T)`. -/
def eX (i : Fin pv) : Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K) :=
  1 + genZ K m (Fin d) (ZIdx u v w) (Sum.inl (Fin.castAdd pu i))

/-- The parameters `(Id + H_{ℓ(v)+j})ᵀ` over `K(q, H, T)`. -/
def eY (j : Fin pu) : Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K) :=
  (1 + genZ K m (Fin d) (ZIdx u v w) (Sum.inl (Fin.natAdd pv j)))ᵀ

/-- The anchor blocks `T_a` over `K(q, H, T)`. -/
def eT (a : AllowedPos ζ) : Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K) :=
  genZ K m (Fin d) (ZIdx u v w) (Sum.inr a)

/-- `Ψ^(h)_𝒜(q, Id + H, (Id + H)ᵀ, T)` over `K(q, H, T)`. -/
def psiE (L : Label n d) : LowerPos n → Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K) :=
  opPsi α α′ ζ L (genQv K m (Fin d) (ZIdx u v w)) (eX u v w m K) (eY u v w m K) (eT u v w m K)

/-- `statEmb` sends the generic parameters `q, X, Y, T` to those of `K(q, Z)`. -/
theorem statEmb_params :
    (statEmb u v w m K ∘ genQ u v w (m + 1) K = genQv K m (Fin d) (ZIdx u v w)) ∧
    ((fun i => (genX u v w (m + 1) K i).map (statEmb u v w m K)) = eX u v w m K) ∧
    ((fun j => (genY u v w (m + 1) K j).map (statEmb u v w m K)) = eY u v w m K) ∧
    ((fun a => (genT u v w (m + 1) K a).map (statEmb u v w m K)) = eT u v w m K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    simp [genQ, opVar, statEmb_algebraMap, statPoly, statEquiv, shiftHom, shiftB, genQv]
  · funext i
    ext b c
    by_cases hbc : b = c
    · subst hbc
      simp [genX, opVar, statEmb_algebraMap, statPoly, statEquiv, shiftHom, shiftB, eX, genZ]
      ring
    · simp [genX, opVar, statEmb_algebraMap, statPoly, statEquiv, shiftHom, shiftB, eX, genZ,
        hbc]
  · funext j
    ext b c
    by_cases hbc : c = b
    · subst hbc
      simp [genY, opVar, statEmb_algebraMap, statPoly, statEquiv, shiftHom, shiftB, eY, genZ]
      ring
    · simp [genY, opVar, statEmb_algebraMap, statPoly, statEquiv, shiftHom, shiftB, eY, genZ,
        hbc]
  · funext a
    ext b c
    simp [genT, opVar, statEmb_algebraMap, statPoly, statEquiv, shiftHom, shiftB, eT, genZ]

/-- `pathEmb` sends the path parameters `q, X, Y, T` to those of `K(q, Z)`. -/
theorem pathEmb_params :
    (pathEmb u v w m K ∘ (pathHom u v w (m + 1) K ∘ fun i => X i) =
      genQv K m (Fin d) (ZIdx u v w)) ∧
    ((fun i => ((opXH u v w (m + 1) K i).map (pathHom u v w (m + 1) K)).map
      (pathEmb u v w m K)) = eX u v w m K) ∧
    ((fun j => ((opYH u v w (m + 1) K j).map (pathHom u v w (m + 1) K)).map
      (pathEmb u v w m K)) = eY u v w m K) ∧
    ((fun a => (pathT u v w (m + 1) K a).map (pathEmb u v w m K)) = eT u v w m K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    exact pathEmb_q u v w m K i
  · funext i
    ext b c
    simp only [Matrix.map_apply, opXH, hMat, eX, Matrix.add_apply, map_add, pathEmb_H]
    by_cases hbc : b = c <;> simp [Matrix.one_apply, hbc]
  · funext j
    ext b c
    simp only [Matrix.map_apply, opYH, hMat, eY, Matrix.transpose_apply, Matrix.add_apply,
      map_add, pathEmb_H]
    by_cases hbc : c = b <;> simp [Matrix.one_apply, hbc]
  · funext a
    ext b c
    rw [Matrix.map_apply, pathT, pathEmb_T, Equiv.apply_symm_apply]
    rfl

/-- `statEmb` sends `Ψ` to `psiE`. -/
theorem statEmb_psi (L : Label n d) (p : LowerPos n) :
    (opPsi α α′ ζ L (genQ u v w (m + 1) K) (genX u v w (m + 1) K) (genY u v w (m + 1) K)
      (genT u v w (m + 1) K) p).map (statEmb u v w m K) = psiE u v w m K L p := by
  obtain ⟨h1, h2, h3, h4⟩ := statEmb_params u v w m K
  rw [opPsi_map, h1, h2, h3, h4]
  rfl

/-- `pathEmb` sends the path `Ψ` to `psiE`. -/
theorem pathEmb_psi (L : Label n d) (p : LowerPos n) :
    (pathPsi u v w (m + 1) K L p).map (pathEmb u v w m K) = psiE u v w m K L p := by
  obtain ⟨h1, h2, h3, h4⟩ := pathEmb_params u v w m K
  rw [pathPsi, opPsi_map, h1, h2, h3, h4]
  rfl

/-- `𝓜_𝒜` is invertible over `opField` if and only if over `K(q, Z)`. -/
theorem isUnit_opAnchor_stat_iff (L : Label n d) :
    IsUnit (opAnchor α α′ ζ L (genQ u v w (m + 1) K) (genX u v w (m + 1) K)
      (genY u v w (m + 1) K)) ↔
    IsUnit (opAnchor α α′ ζ L (genQv K m (Fin d) (ZIdx u v w)) (eX u v w m K) (eY u v w m K)) := by
  obtain ⟨h1, h2, h3, -⟩ := statEmb_params u v w m K
  rw [← isUnit_opAnchor_map_iff (statEmb u v w m K), h1, h2, h3]

/-- `𝓜_𝒜` is invertible on the path if and only if over `K(q, Z)`. -/
theorem isUnit_opAnchor_path_iff (L : Label n d) :
    IsUnit (opAnchor α α′ ζ L (pathHom u v w (m + 1) K ∘ fun i => X i)
      (fun i => (opXH u v w (m + 1) K i).map (pathHom u v w (m + 1) K))
      (fun j => (opYH u v w (m + 1) K j).map (pathHom u v w (m + 1) K))) ↔
    IsUnit (opAnchor α α′ ζ L (genQv K m (Fin d) (ZIdx u v w)) (eX u v w m K) (eY u v w m K)) := by
  obtain ⟨h1, h2, h3, -⟩ := pathEmb_params u v w m K
  rw [← isUnit_opAnchor_map_iff (pathEmb u v w m K), h2, h3]
  rw [show pathEmb u v w m K ∘ (pathHom u v w (m + 1) K ∘ fun i => X i) =
    genQv K m (Fin d) (ZIdx u v w) from h1]

end

end Counting.OpTransfer

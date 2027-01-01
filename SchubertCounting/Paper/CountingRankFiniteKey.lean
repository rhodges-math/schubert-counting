module

public import SchubertCounting.Paper.CountingRankFiniteBridge
public import SchubertCounting.Paper.CountingRankParamKey
public import SchubertCounting.Paper.CountingLatticeFinite

/-!
# Computations of `𝔻((π))` at matrices (for evaluation at generic matrices)

A computation `e` in `𝔻((π))` at costs `a` (an expression over the letters `π^{a_i} U_i` and `π`)
has, by `Counting.exists_serSub_eval`, a finite list `T ⊂ 𝔻` (the inverted first coefficients)
such that whenever every element of `T` lies in the domain of the evaluation at matrices `W_i`,
the value `x` of `e` has all coefficients in that domain and `e` is defined at the matrices
`π^{a_i} W_i`, `π I` with value the coefficientwise evaluation of `x`
(`Counting.exists_dom_eval`). This is the proof of evaluation at generic matrices: the identity
assertion applies to each coefficient calculation.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type} [Field k] {r : ℕ} {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
  {W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K}

/-- The letters at matrices `W_i` and costs `a`: `U_i ↦ π^{a_i} W_i` and `π ↦ π I`. -/
noncomputable def letterW (a : Fin r → ℤ) (W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    Option (Fin r) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K)
  | some i => fun p q => HahnSeries.single (a i) (W i p q)
  | none => diagonal fun _ => HahnSeries.single 1 1

/-- The generic letters are the letters at the generic matrices. -/
theorem genLetter_eq (a : Fin r → ℤ) :
    genLetter (k := k) ℓ a = letterW a (genMatrix k r ℓ) := by
  funext j
  cases j <;> rfl

/-- The evaluation depends only on the element. -/
theorem domHom_congr {x y : SkewD k r} (h : x = y) (hx : x ∈ domSub k W) (hy : y ∈ domSub k W) :
    domHom k W ⟨x, hx⟩ = domHom k W ⟨y, hy⟩ := by
  subst h
  rfl

/-- The evaluation of a monomial. -/
theorem evalSer_single (j : ℤ) {z : SkewD k r} (hz : z ∈ domSub k W)
    (h : MNSeries.single (Multiplicative.ofAdd j) z ∈ serSub (domSub k W)) (p q : Fin ℓ) :
    evalSer k W ⟨_, h⟩ p q = HahnSeries.single j (domHom k W ⟨z, hz⟩ p q) := by
  ext u
  rw [evalSer_coeff]
  by_cases hu : u = j
  · subst hu
    rw [HahnSeries.coeff_single_same]
    have h1 := domHom_congr (W := W) (MNSeries.coeff_single_same (Multiplicative.ofAdd u) z)
      (mem_serSub_iff.mp h _) hz
    exact congrFun (congrFun h1 p) q
  · rw [HahnSeries.coeff_single_of_ne hu]
    have h0 := domHom_congr (W := W) (MNSeries.coeff_single_of_ne z
      (fun e => hu (Multiplicative.ofAdd.injective e))) (mem_serSub_iff.mp h _)
      (domSub k W).zero_mem
    rw [h0]
    exact congrFun (congrFun (map_zero (domHom k W)) p) q

/-- Powers of `π` have coefficients in the domain. -/
theorem piPow_mem_serSub (j : ℤ) : (piPow j : Laur (SkewD k r)) ∈ serSub (domSub k W) :=
  single_mem_serSub _ (domSub k W).one_mem

/-- The evaluation of `π^j` is `π^j I`. -/
theorem evalSer_piPow (j : ℤ) :
    evalSer k W ⟨piPow j, piPow_mem_serSub j⟩ = diagonal fun _ => HahnSeries.single j 1 := by
  refine Matrix.ext fun p q => ?_
  have h := evalSer_single (W := W) j (domSub k W).one_mem (piPow_mem_serSub j) p q
  have h1 : domHom k W ⟨1, (domSub k W).one_mem⟩ = 1 := map_one _
  rw [h1, Matrix.one_apply] at h
  refine h.trans ?_
  rw [Matrix.diagonal_apply]
  split_ifs
  · rfl
  · exact HahnSeries.single_eq_zero

/-- `π^{a_i} U_i` is a monomial. -/
theorem letterL_eq_single (a : Fin r → ℤ) (i : Fin r) :
    letterL k r a i = MNSeries.single (Multiplicative.ofAdd (a i)) (letterD k r i) := by
  simp [letterL, piPow, MNSeries.C_apply, MNSeries.single_mul_single]

/-- Constants have coefficients in the domain. -/
theorem constL_mem_serSub (c : k) : constL k r c ∈ serSub (domSub k W) :=
  C_mem_serSub (constD_mem_domSub c)

/-- The letters of computations have coefficients in the domain. -/
theorem compLetter_mem_serSub (a : Fin r → ℤ) (j : Option (Fin r)) :
    compLetter a j ∈ serSub (domSub k W) := by
  cases j with
  | none => exact piPow_mem_serSub 1
  | some i =>
    show letterL k r a i ∈ _
    rw [letterL_eq_single]
    exact single_mem_serSub _ (letterD_mem_domSub i)

/-- The evaluation of a constant. -/
theorem evalSer_constL (c : k) :
    evalSer k W ⟨constL k r c, constL_mem_serSub c⟩ = algebraMap k _ c := by
  refine Matrix.ext fun p q => ?_
  have h := evalSer_single (W := W) 0 (constD_mem_domSub c) (constL_mem_serSub c) p q
  rw [domHom_constD] at h
  refine h.trans ?_
  rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
  split_ifs
  · rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply]
  · exact HahnSeries.single_eq_zero

/-- The evaluation of a letter. -/
theorem evalSer_compLetter (a : Fin r → ℤ) (j : Option (Fin r)) :
    evalSer k W ⟨compLetter a j, compLetter_mem_serSub a j⟩ = letterW a W j := by
  cases j with
  | none => exact evalSer_piPow 1
  | some i =>
    refine Matrix.ext fun p q => ?_
    have hm : MNSeries.single (Multiplicative.ofAdd (a i)) (letterD k r i) ∈
        serSub (domSub k W) := single_mem_serSub _ (letterD_mem_domSub i)
    have e : (⟨compLetter a (some i), compLetter_mem_serSub a (some i)⟩ :
        serSub (G := Multiplicative ℤ) (domSub k W)) = ⟨_, hm⟩ :=
      Subtype.ext (letterL_eq_single a i)
    rw [e, evalSer_single (a i) (letterD_mem_domSub i), domHom_letterD]
    rfl

/-- **Computations at matrices.** For a computation `e` with value `x` in `𝔻((π))` at costs
`a` there is a finite list `T ⊂ 𝔻` such that at any matrices `W_i` whose domain contains `T`,
the value `x` has coefficients in the domain and `e` is defined at `π^{a_i} W_i`, `π I`, with
value the coefficientwise evaluation of `x`. -/
theorem exists_dom_eval {a : Fin r → ℤ} {e : RatExpr k (Option (Fin r))} {x : Laur (SkewD k r)}
    (he : e.Eval (constL k r) (compLetter a) x) :
    ∃ T : List (SkewD k r), ∀ {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
      (W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K), (∀ t ∈ T, t ∈ domSub k W) →
      ∃ hx : x ∈ serSub (domSub k W),
        e.Eval (algebraMap k _) (letterW a W) (evalSer k W ⟨x, hx⟩) := by
  obtain ⟨T, hT⟩ := exists_serSub_eval he
  refine ⟨T, fun W hW => ?_⟩
  obtain ⟨hx, hev⟩ := hT (domSub k W) hW (fun c _ => constL_mem_serSub c)
    (compLetter_mem_serSub a)
  refine ⟨hx, ?_⟩
  have h := hev.map (evalSer k W)
  have hc : (evalSer k W) ∘ serConst (domSub k W) (constL k r) = algebraMap k _ := by
    funext c
    rw [Function.comp_apply, serConst_of_mem (constL_mem_serSub c), evalSer_constL]
  have hX : (evalSer k W) ∘ (fun j => (⟨compLetter a j, compLetter_mem_serSub a j⟩ :
      serSub (G := Multiplicative ℤ) (domSub k W))) = letterW a W := by
    funext j
    exact evalSer_compLetter a j
  rw [hc, hX] at h
  exact h

end Counting

module

public import SchubertCounting.Paper.CountingGenericCharts
public import SchubertCounting.Paper.CountingGenericCountIncidenceAlgebra
public import Mathlib.Data.List.OfFn

/-! # The principal open avoiding the smaller Deodhar components -/

@[expose] public section

namespace Counting.Incidence

open Matrix MvPolynomial BruhatIntervals BruhatIntervals.TypeA
open scoped Matrix

noncomputable section

variable {n : ℕ}

private instance : Fintype DeodharStep :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => ![.up, .stay, .down] i
      invFun := fun | .up => 0 | .stay => 1 | .down => 2
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro s; cases s <;> rfl }

private abbrev DeodharSteps (a : Equiv.Perm (Fin n)) :=
  Fin (insertionWord a).length → DeodharStep

private theorem exists_ofFn_of_length {m : ℕ} {steps : List DeodharStep} (h : steps.length = m) :
    ∃ p : Fin m → DeodharStep, List.ofFn p = steps := by
  subst m
  exact ⟨steps.get, List.ofFn_get steps⟩

/-- The finite enumeration of the cover uses only step sequences of the exact
length of the insertion word. -/
private theorem richardson_deodhar_fixedLength {K : Type} [Field K]
    {a z : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE z a)
    {F : Matrix (Fin n) (Fin n) K} (hF : InRichardson a z F) :
    ∃ (p : DeodharSteps a) (q : ℕ → K) (b : Matrix (Fin n) (Fin n) K),
      let steps := List.ofFn p
      InUpperBorel b ∧ DeodharValid 1 (insertionWord a) steps ∧
      F = deodharLower 1 (insertionWord a) steps q * permBlock z * b ∧
      deodharCount steps + steps.count .down = paramCount a z ∧
      (steps.count .down = 0 → ∃ x : ℕ → K, (∀ j, x j ≠ 0) ∧ F = chartMatrix a z x * b) := by
  obtain ⟨⟨b₁, b₂, hb₁, hb₂, hF1⟩, ⟨X, b₃, hX, hb₃, hF2⟩⟩ := hF
  obtain ⟨steps, q, b', hl, hv, hq, hb', he⟩ := exists_deodharProd (insertionWord a) 1 hb₁
  obtain ⟨p, rfl⟩ := exists_ofFn_of_length hl
  rw [wordPerm_insertionWord] at he
  have hFe : F = deodharProd (insertionWord a) (List.ofFn p) q * (b' * b₂) := by
    rw [hF1, he, Matrix.mul_assoc]
  have hlow := permBlock_mul_deodharProd (Q := K) 1 (insertionWord a) (List.ofFn p) q
  rw [permBlock_one, Matrix.one_mul, one_mul] at hlow
  have hFL : F = deodharLower 1 (insertionWord a) (List.ofFn p) q *
      permBlock (deodharPerm (insertionWord a) (List.ofFn p)) * (b' * b₂) := by rw [hFe, hlow]
  have hperm : deodharPerm (insertionWord a) (List.ofFn p) = z :=
    perm_eq_of_lowerUni (isLowerUni_deodharLower hv q) hX (hb'.mul hb₂) hb₃ (hFL.symm.trans hF2)
  refine ⟨p, q, b' * b₂, hb'.mul hb₂, hv, by rw [← hperm]; exact hFL, ?_, fun h0 => ?_⟩
  · have hc := deodharCount_add_length hv hl
    have hlen := length_insertionWord a
    rw [one_mul, hperm, CoxeterSystem.length_one] at hc
    rw [paramCount_eq hz]
    omega
  · refine ⟨q, hq h0, ?_⟩
    have hs := backwardScan_deodhar hv hl h0
    rw [one_mul, hperm] at hs
    rw [hFe, deodharProd_eq_factorProd h0, chartMatrix, scanChoices, hs]

private abbrev PathVars (z : Equiv.Perm (Fin n)) (st₁ st₂ : List DeodharStep) :=
  Fin (deodharCount st₁) ⊕ (AllowedPos z ⊕ Fin (deodharCount st₂))

private abbrev SmallPathPair (a a' z : Equiv.Perm (Fin n)) :=
  {p : DeodharSteps a × DeodharSteps a' //
    Fintype.card (PathVars z (List.ofFn p.1) (List.ofFn p.2)) < numLower n}

variable {k : Type} [Field k]

/-- The image of a pair of lower-dimensional components satisfies a nonzero
polynomial identity in the lower target entries. -/
private theorem smallPathPair_relation (a a' z : Equiv.Perm (Fin n)) (p : SmallPathPair a a' z) :
    ∃ q : LowerTargetRing n k, q ≠ 0 ∧
      aeval (fun e : LowerPos n =>
        (genericTarget (k := k) z (insertionWord a) (insertionWord a')
          (List.ofFn p.val.1) (List.ofFn p.val.2)) e.row e.col) q = 0 := by
  let f (e : LowerPos n) :=
    (genericTarget (k := k) z (insertionWord a) (insertionWord a')
      (List.ofFn p.val.1) (List.ofFn p.val.2)) e.row e.col
  have hAlgebraic : ¬ AlgebraicIndependent k f := by
    intro h
    have hc := h.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.mk_fintype,
      Cardinal.lift_natCast, Nat.cast_le] at hc
    exact (Nat.not_lt_of_ge hc) p.property
  change ¬ Function.Injective (aeval f) at hAlgebraic
  obtain ⟨x, y, he, hn⟩ := Function.not_injective_iff.mp hAlgebraic
  exact ⟨x - y, sub_ne_zero.mpr hn, by rw [map_sub, he, sub_self]⟩

private def smallPathRelation (a a' z : Equiv.Perm (Fin n)) (p : SmallPathPair a a' z) :
    LowerTargetRing n k :=
  (smallPathPair_relation a a' z p).choose

private theorem smallPathRelation_ne_zero (a a' z : Equiv.Perm (Fin n)) (p : SmallPathPair a a' z) :
    (smallPathRelation a a' z p : LowerTargetRing n k) ≠ 0 :=
  (smallPathPair_relation a a' z p).choose_spec.1

private theorem smallPathRelation_eval {K : Type} [Field K] [Algebra k K]
    (a a' z : Equiv.Perm (Fin n)) (p : SmallPathPair a a' z) (q₁ q₂ : ℕ → K)
    (s : AllowedPos z → K) (T : Matrix (Fin n) (Fin n) K)
    (hT : T = deodharLower 1 (insertionWord a) (List.ofFn p.val.1) q₁ * spaceElem s *
      adjugate (deodharLower 1 (insertionWord a') (List.ofFn p.val.2) q₂)) :
      aeval (fun e : LowerPos n => T e.row e.col) (smallPathRelation (k := k) a a' z p) = 0 := by
  let st₁ := List.ofFn p.val.1
  let st₂ := List.ofFn p.val.2
  let x : PathVars z st₁ st₂ → K :=
    Sum.elim (fun i => q₁ i) (Sum.elim s fun i => q₂ i)
  let f (e : LowerPos n) := (genericTarget (k := k) z (insertionWord a) (insertionWord a') st₁ st₂)
    e.row e.col
  have hf : (aeval x).comp (aeval f) = aeval (fun e : LowerPos n => T e.row e.col) := by
    ext e
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    have h := genericTarget_map (k := k) z (insertionWord a) (insertionWord a') st₁ st₂ q₁ q₂ s
    exact (congrFun (congrFun h e.row) e.col).trans (congrFun (congrFun hT e.row) e.col).symm
  have he : aeval f (smallPathRelation (k := k) a a' z p) = 0 :=
    (smallPathPair_relation (k := k) a a' z p).choose_spec.2
  rw [← hf, AlgHom.comp_apply, he, map_zero]

/-- A nonzero polynomial whose nonvanishing excludes all pairs outside the two
Deodhar charts, uniformly over field extensions. -/
theorem exists_principalOpen_pair_mem_charts (a a' z : Equiv.Perm (Fin n))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n) :
    ∃ p : LowerTargetRing n k, p ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (T : Matrix (Fin n) (Fin n) K),
        IsLowerTri T → aeval (fun e : LowerPos n => T e.row e.col) p ≠ 0 →
        ∀ F G, IsPairSolution a a' z T F G →
          ∃ x y : ℕ → K, (∀ j, x j ≠ 0) ∧ (∀ j, y j ≠ 0) ∧
            SameFlagPair (chartMatrix a z x, chartMatrix a' z y) (F, G) := by
  classical
  let p : LowerTargetRing n k := ∏ j : SmallPathPair a a' z, smallPathRelation a a' z j
  refine ⟨p, Finset.prod_ne_zero_iff.mpr (fun j _ => smallPathRelation_ne_zero a a' z j), ?_⟩
  intro K _ _ T hT hNonvanish F G hPair
  obtain ⟨hF, hG, b, hb, hFG⟩ := hPair
  obtain ⟨p₁, q₁, b₁, hb₁, hv₁, hF₁, hcnt₁, hChart₁⟩ := richardson_deodhar_fixedLength hz hF
  obtain ⟨p₂, q₂, b₂, hb₂, hv₂, hG₂, hcnt₂, hChart₂⟩ := richardson_deodhar_fixedLength hz' hG
  by_cases h0 : (List.ofFn p₁).count .down = 0 ∧ (List.ofFn p₂).count .down = 0
  · obtain ⟨x, hx, hFx⟩ := hChart₁ h0.1
    obtain ⟨y, hy, hGy⟩ := hChart₂ h0.2
    exact ⟨x, y, hx, hy, ⟨b₁, hb₁, hFx⟩, ⟨b₂, hb₂, hGy⟩⟩
  exfalso
  obtain ⟨s, hTs⟩ := exists_spaceElem_of_solution hT
    (isLowerUni_deodharLower hv₁ q₁) (isLowerUni_deodharLower hv₂ q₂) hb₁ hb₂ hb
    (by rw [← hF₁, ← hG₂]; exact hFG)
  have hCard : Fintype.card (PathVars z (List.ofFn p₁) (List.ofFn p₂)) < numLower n := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    unfold numParams at hdim
    omega
  let j : SmallPathPair a a' z := ⟨(p₁, p₂), hCard⟩
  change aeval (fun e : LowerPos n => T e.row e.col) (∏ j : SmallPathPair a a' z,
    smallPathRelation a a' z j) ≠ 0 at hNonvanish
  rw [map_prod] at hNonvanish
  exact (Finset.prod_ne_zero_iff.mp hNonvanish j (Finset.mem_univ j))
    (smallPathRelation_eval a a' z j q₁ q₂ s T hTs)

end

end Counting.Incidence

module

public import SchubertCounting.Paper.CountingSpanFiniteZeros
public import SchubertCounting.Paper.CountingFormulaSpace
public import SchubertCounting.Paper.CountingGenericTransfer

/-! # Descent of chart solutions from a field extension -/

@[expose] public section

namespace Counting

open Matrix MvPolynomial BruhatIntervals.TypeA

variable {n : ℕ} {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {a a' z : Equiv.Perm (Fin n)}

/-- Variables for chart coefficients, the supported matrix and the inverse chart coefficients. -/
abbrev ChartFiberVar (a a' z : Equiv.Perm (Fin n)) :=
  Fin (numParams a a' z) ⊕ (AllowedPos z ⊕ Fin (numParams a a' z))

/-- Chart incidence equations together with the equations requiring all chart values to be
nonzero. -/
noncomputable def chartIncidenceSystem (a a' z : Equiv.Perm (Fin n))
    (T : Matrix (Fin n) (Fin n) K) :
    LowerPos n ⊕ Fin (numParams a a' z) → MvPolynomial (ChartFiberVar a a' z) K
  | .inl e => C (T e.row e.col) -
    ((paramMatrix a a' z (fun i => X (Sum.inl i))) *ᵥ fun f => X (Sum.inr (Sum.inl f))) e
  | .inr i => X (Sum.inl i) * X (Sum.inr (Sum.inr i)) - 1

/-- Evaluating the polynomial system gives the ordinary matrix equation and the inverse-coordinate
equations. -/
theorem mem_chartIncidenceZeroLocus_iff (T : Matrix (Fin n) (Fin n) K)
    (x : ChartFiberVar a a' z → E) :
    x ∈ zeroLocus E (Ideal.span (Set.range (chartIncidenceSystem a a' z T))) ↔
      (∀ i, x (Sum.inl i) * x (Sum.inr (Sum.inr i)) = 1) ∧
      ∀ e : LowerPos n, algebraMap K E (T e.row e.col) =
        ((paramMatrix a a' z fun i => x (Sum.inl i)) *ᵥ fun f => x (Sum.inr (Sum.inl f))) e := by
  let φ := (aeval (R := K) x).toRingHom
  have hEval (e : LowerPos n) : aeval (R := K) x (chartIncidenceSystem a a' z T (Sum.inl e)) =
      algebraMap K E (T e.row e.col) -
        ((paramMatrix a a' z fun i => x (Sum.inl i)) *ᵥ fun f => x (Sum.inr (Sum.inl f))) e := by
    change aeval x (C (T e.row e.col) -
      ((paramMatrix a a' z (fun i => X (Sum.inl i))) *ᵥ fun f => X (Sum.inr (Sum.inl f))) e) = _
    rw [map_sub, aeval_C]
    change _ - φ (((paramMatrix a a' z (fun i => X (Sum.inl i))) *ᵥ
      fun f => X (Sum.inr (Sum.inl f))) e) = _
    rw [φ.map_mulVec, paramMatrix_map]
    simp [φ, Function.comp_def]
  have hInv (i : Fin (numParams a a' z)) :
      aeval (R := K) x (chartIncidenceSystem a a' z T (Sum.inr i)) =
        x (Sum.inl i) * x (Sum.inr (Sum.inr i)) - 1 := by
    simp [chartIncidenceSystem]
  rw [zeroLocus_span]
  constructor
  · intro h
    refine ⟨fun i => sub_eq_zero.mp ?_, fun e => sub_eq_zero.mp ?_⟩
    · rw [← hInv]
      exact h _ (Set.mem_range_self (Sum.inr i))
    · rw [← hEval]
      exact h _ (Set.mem_range_self (Sum.inl e))
  · rintro ⟨hr, hs⟩ _ ⟨j, rfl⟩
    cases j with
    | inl e => rw [hEval, hs, sub_self]
    | inr i => rw [hInv, hr, sub_self]

/-- A chart and the prescribed target determine the supported matrix uniquely. -/
theorem paramMatrix_action_injective (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (q : Fin (numParams a a' z) → K) :
    Function.Injective (fun s : AllowedPos z → K => paramMatrix a a' z q *ᵥ s) := by
  intro s t he
  let x := xPart (paramCount a z) q
  let y := yPart (paramCount a z) q
  let X₀ := shearX a z x
  let Xi := shearXInv a z x
  let Y := shearX a' z y
  let Yi := shearXInv a' z y
  have hX := isLowerUni_shearX ha x
  have hYi := isLowerUni_shearXInv ha' y
  have hXX : Xi * X₀ = 1 := shearXInv_mul_shearX _ _ _
  have hYY : Yi * Y = 1 := shearXInv_mul_shearX _ _ _
  have hE : X₀ * spaceElem s * Yi = X₀ * spaceElem t * Yi := by
    ext i j
    by_cases hij : i < j
    · rw [lower_mul (lower_mul hX.1 (spaceElem_lower s)) hYi.1 i j hij,
        lower_mul (lower_mul hX.1 (spaceElem_lower t)) hYi.1 i j hij]
    · let e := LowerPos.mk i j (le_of_not_gt hij)
      change (X₀ * spaceElem s * Yi) e.row e.col = (X₀ * spaceElem t * Yi) e.row e.col
      rw [mul_spaceElem_mul_eq, mul_spaceElem_mul_eq]
      exact congrFun he e
  have hRemove (r : AllowedPos z → K) : Xi * (X₀ * spaceElem r * Yi) * Y = spaceElem r := by
    calc
      _ = (Xi * X₀) * spaceElem r * (Yi * Y) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hXX, hYY, Matrix.one_mul, Matrix.mul_one]
  have hS : spaceElem s = spaceElem t :=
    (hRemove s).symm.trans ((congrArg (fun M => Xi * M * Y) hE).trans (hRemove t))
  funext f
  rw [← spaceElem_apply_allowed s f, ← spaceElem_apply_allowed t f, hS]

/-- A finite chart solution space gives a finite zero locus of the incidence equations. -/
theorem chartIncidenceZeroLocus_finite (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) K} (hT : ∀ r c, r < c → T r c = 0) (hTd : ∀ k, T k k ≠ 0)
    (hf : Finite {q // ChartSolution a a' z T q}) :
    (zeroLocus K (Ideal.span (Set.range (chartIncidenceSystem a a' z T)))).Finite := by
  let Z := zeroLocus K (Ideal.span (Set.range (chartIncidenceSystem a a' z T)))
  have hE (x : Z) := (mem_chartIncidenceZeroLocus_iff T x.val).mp x.property
  have hNz (x : Z) (i : Fin (numParams a a' z)) : x.val (Sum.inl i) ≠ 0 := by
    intro h
    have he := (hE x).1 i
    rw [h, zero_mul] at he
    exact zero_ne_one he
  have hEq (x : Z) (e : LowerPos n) :
      T e.row e.col = ((paramMatrix a a' z fun i => x.val (Sum.inl i)) *ᵥ
        fun f => x.val (Sum.inr (Sum.inl f))) e := by simpa using (hE x).2 e
  let q (x : Z) : {q // ChartSolution a a' z T q} :=
    ⟨fun i => x.val (Sum.inl i), (chartSolution_iff ha ha' hT hTd).mpr
      ⟨hNz x, fun f => x.val (Sum.inr (Sum.inl f)), hEq x⟩⟩
  let : Finite {q // ChartSolution a a' z T q} := hf
  have : Finite Z := Finite.of_injective q (by
    intro x y h
    have hq : (fun i => x.val (Sum.inl i)) = (fun i => y.val (Sum.inl i)) := congrArg Subtype.val h
    have hS : (fun f => x.val (Sum.inr (Sum.inl f))) = (fun f => y.val (Sum.inr (Sum.inl f))) := by
      apply paramMatrix_action_injective ha ha' (fun i => x.val (Sum.inl i))
      funext e
      exact (hEq x e).symm.trans (by rw [hq]; exact hEq y e)
    apply Subtype.ext
    funext j
    cases j with
    | inl i => exact congrFun hq i
    | inr k =>
      cases k with
      | inl f => exact congrFun hS f
      | inr i =>
        have he := (hE y).1 i
        rw [← congrFun hq i] at he
        exact mul_left_cancel₀ (hNz x i) ((hE x).1 i |>.trans he.symm))
  exact Set.toFinite Z

/-- Exhausting the generic flag pairs by a finite list gives finiteness of the chart solutions.
Injectivity uses the exact chart coordinate reading. -/
theorem finite_chartSolution_of_solutionClasses (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) K} {c : ℕ} (hC : SolutionClasses a a' z T c) :
    Finite {q // ChartSolution a a' z T q} := by
  classical
  obtain ⟨sol, -, -, hall⟩ := hC
  have hΦ (q : {q // ChartSolution a a' z T q}) : ∃ i, SameFlagPair (sol i)
      (chartMatrix a z (xPart (paramCount a z) q.val),
        chartMatrix a' z (yPart (paramCount a z) q.val)) :=
    hall _ _ (isPairSolution_of_chartSolution ha ha' q.property)
  choose Φ hΦ using hΦ
  refine Finite.of_injective Φ (fun q r he => ?_)
  obtain ⟨⟨b₁, hb₁, h₁⟩, ⟨b₂, hb₂, h₂⟩⟩ := hΦ q
  obtain ⟨⟨c₁, hc₁, h₁'⟩, ⟨c₂, hc₂, h₂'⟩⟩ := hΦ r
  rw [he] at h₁ h₂
  refine Subtype.ext (eq_of_parts (dx := paramCount a z) (fun j hj => ?_) fun j hj => ?_)
  · exact params_eq_of_sameFlag ha (isUnit_xPart r.property.1) (isUnit_xPart q.property.1)
      hc₁ hb₁ h₁' h₁ j hj
  · exact params_eq_of_sameFlag ha' (isUnit_yPart r.property.1) (isUnit_yPart q.property.1)
      hc₂ hb₂ h₂' h₂ j (by unfold numParams at hj; omega)

/-- If the chart fiber over an algebraically closed base is finite, chart solutions over a
field extension descend to the base. -/
theorem chartSolution_descend [IsAlgClosed K] (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) K} (hT : ∀ r c, r < c → T r c = 0) (hTd : ∀ k, T k k ≠ 0)
    (hf : Finite {q // ChartSolution a a' z T q})
    {q : Fin (numParams a a' z) → E} (hq : ChartSolution a a' z (T.map (algebraMap K E)) q) :
    ∃ r, ChartSolution a a' z T r ∧ ∀ i, algebraMap K E (r i) = q i := by
  have hT' : ∀ r c, r < c → (T.map (algebraMap K E)) r c = 0 :=
    fun r c h => by rw [Matrix.map_apply, hT r c h, map_zero]
  have hTd' (k : Fin n) : (T.map (algebraMap K E)) k k ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K E).injective).mpr (hTd k)
  obtain ⟨hqz, s, hs⟩ := (chartSolution_iff ha ha' hT' hTd').mp hq
  let x : ChartFiberVar a a' z → E := Sum.elim q (Sum.elim s fun i => (q i)⁻¹)
  have hx : x ∈ zeroLocus E (Ideal.span (Set.range (chartIncidenceSystem a a' z T))) := by
    exact (mem_chartIncidenceZeroLocus_iff T x).mpr (by
      constructor
      · intro i
        exact mul_inv_cancel₀ (hqz i)
      · exact hs)
  obtain ⟨y, hy, he⟩ := finite_zeroLocus_descend _
    (chartIncidenceZeroLocus_finite ha ha' hT hTd hf) hx
  obtain ⟨hInv, hEq⟩ := (mem_chartIncidenceZeroLocus_iff T y).mp hy
  refine ⟨fun i => y (Sum.inl i), (chartSolution_iff ha ha' hT hTd).mpr ?_, fun i => he (Sum.inl i)⟩
  refine ⟨fun i hi => ?_, fun f => y (Sum.inr (Sum.inl f)), ?_⟩
  · have hi' := hInv i
    rw [hi, zero_mul] at hi'
    exact zero_ne_one hi'
  · simpa using hEq

end Counting

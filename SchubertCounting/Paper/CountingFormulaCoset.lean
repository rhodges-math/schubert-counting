module

public import SchubertCounting.Paper.CountingFormulaSpace
public import SchubertCounting.Paper.CountingFormulaEval
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The quotient argument in the proof of Theorem 1.5

Fix a solution: lower entries `g_e ≠ 0` with values `ω_e`, nonzero parameters `q` whose values
`W` are linearly independent over `ℚ`, and `g_e = (M(q) s)_e` at every lower position. Two
positions lie in the same coset if their target values agree modulo the span of `W`.
* `sum_lowest`: for rows in distinct cosets, a combination `∑ c_i(q) g_i` with polynomial
  coefficients, not all zero, has a unique summand of lowest value; in particular it is nonzero.
* `det_rows_ne_zero`: the rows `M_I` at positions in distinct cosets are independent over `ℂ(q)`
  (otherwise a dependence would give a vanishing such combination, by (2.10)).
* `cramer_eval`: `g_e det M_I(q) = ∑_f D_{ef}(q) g_{I f}` with `D = M adj(M_I)` (Cramer's rule).
* `exists_lowest_column`: in this sum the summand of lowest value is unique, and its value is
  that of `g_e det M_I(q)`.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux MvPolynomial Matrix

variable {n : ℕ}

/-- `M(q)` is the formal `M` evaluated at `q`. -/
theorem formalMatrix_map_aeval (a a' z : Equiv.Perm (Fin n)) {K : Type*} [CommRing K]
    [Algebra ℂ K] (q : Fin (numParams a a' z) → K) :
    (formalMatrix a a' z).map (aeval q) = paramMatrix a a' z q := by
  have h := paramMatrix_map (aeval q : MvPolynomial (Fin (numParams a a' z)) ℂ →ₐ[ℂ] K).toRingHom
    a a' (z := z) fun i => X i
  rw [formalMatrix]
  convert h using 2
  funext i
  simp

variable {b : ℕ}

/-- **A lowest summand**: if the nonzero summands have pairwise distinct values and one exists,
there is a unique summand of lowest value; the sum is nonzero and has its value. -/
theorem exists_lowest {α : Type*} (s : Finset α) (f : α → IterPuiseux b)
    (hne : ∃ a ∈ s, f a ≠ 0)
    (hinj : ∀ a ∈ s, ∀ a' ∈ s, f a ≠ 0 → f a' ≠ 0 → valVec b (f a) = valVec b (f a') → a = a') :
    ∃ a₀ ∈ s, f a₀ ≠ 0 ∧ ∑ a ∈ s, f a ≠ 0 ∧ valVec b (∑ a ∈ s, f a) = valVec b (f a₀) ∧
      ∀ a ∈ s, a ≠ a₀ → f a ≠ 0 → toLex (valVec b (f a₀)) < toLex (valVec b (f a)) := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := (s.filter fun a => f a ≠ 0).exists_min_image
    (fun a => toLex (valVec b (f a))) (by
      obtain ⟨a, ha, hfa⟩ := hne
      exact ⟨a, Finset.mem_filter.2 ⟨ha, hfa⟩⟩)
  obtain ⟨ha₀s, hfa₀⟩ := Finset.mem_filter.1 ha₀
  have hlt : ∀ a ∈ s, a ≠ a₀ → f a ≠ 0 → toLex (valVec b (f a₀)) < toLex (valVec b (f a)) :=
    fun a ha hne' hfa => lt_of_le_of_ne (hmin a (Finset.mem_filter.2 ⟨ha, hfa⟩))
      fun h => hne' (hinj a ha a₀ ha₀s hfa hfa₀ (toLex.injective h).symm)
  obtain ⟨h1, h2⟩ := valVec_sum_of_lt s f ha₀s hfa₀ hlt
  exact ⟨a₀, ha₀s, hfa₀, h1, h2, hlt⟩

variable (a a' z : Equiv.Perm (Fin n))

/-- The rows of `M` at the positions `rows f`, as a square `M_I`. -/
noncomputable abbrev rowsMat (rows : AllowedPos z → LowerPos n) :
    Matrix (AllowedPos z) (AllowedPos z) (MvPolynomial (Fin (numParams a a' z)) ℂ) :=
  (formalMatrix a a' z).submatrix rows id

/-- **A solution at a valued target with independent parameter values** (proof of Theorem
1.5): lower entries `g_e ≠ 0` of values `ω_e`, nonzero parameters `q` of independent values
and `g_e = (M(q) s)_e` at every lower position (`chartSolution_iff`). -/
structure ValuedSolution (ω : LowerPos n → Fin b → ℚ) where
  /-- The target. -/
  T : Matrix (Fin n) (Fin n) (IterPuiseux b)
  /-- The shear parameters `q = (x, y)`. -/
  q : Fin (numParams a a' z) → IterPuiseux b
  /-- The coordinates of `S ∈ 𝒮`. -/
  s : AllowedPos z → IterPuiseux b
  T_ne : ∀ e : LowerPos n, T e.row e.col ≠ 0
  valVec_T : ∀ e : LowerPos n, valVec b (T e.row e.col) = ω e
  q_ne : ∀ i, q i ≠ 0
  indep : LinearIndependent ℚ fun i => valVec b (q i)
  eq_mulVec : ∀ e : LowerPos n, T e.row e.col = (paramMatrix a a' z q *ᵥ s) e

namespace ValuedSolution

variable {a a' z} {ω : LowerPos n → Fin b → ℚ} (S : ValuedSolution a a' z ω)

/-- The values `W` of the parameters. -/
noncomputable def W : Fin (numParams a a' z) → Fin b → ℚ := fun i => valVec b (S.q i)

/-- Two positions lie in the same coset: their target values agree modulo the span of `W`. -/
def SameCoset (e e' : LowerPos n) : Prop := ω e - ω e' ∈ Submodule.span ℚ (Set.range S.W)

/-- The entries of `M(q)` are those of the formal `M` evaluated at `q`. -/
theorem paramMatrix_apply (e : LowerPos n) (f : AllowedPos z) :
    paramMatrix a a' z S.q e f = aeval S.q (formalMatrix a a' z e f) := by
  rw [← formalMatrix_map_aeval]; rfl

/-- The summand `c(q) g_e` for a nonzero polynomial `c` is nonzero, of value `ν c + ω_e`. -/
theorem term_valVec {c : MvPolynomial (Fin (numParams a a' z)) ℂ} (hc : c ≠ 0)
    (e : LowerPos n) :
    aeval S.q c * S.T e.row e.col ≠ 0 ∧
      valVec b (aeval S.q c * S.T e.row e.col) = polyVec S.W c + ω e := by
  obtain ⟨h1, h2⟩ := aeval_valVec S.q_ne S.indep hc
  refine ⟨mul_ne_zero h1 (S.T_ne e), ?_⟩
  rw [valVec_mul b h1 (S.T_ne e), h2, S.valVec_T]
  rfl

/-- The summand `c(q) g_e` vanishes iff `c = 0`. -/
theorem term_ne_zero_iff (c : MvPolynomial (Fin (numParams a a' z)) ℂ) (e : LowerPos n) :
    aeval S.q c * S.T e.row e.col ≠ 0 ↔ c ≠ 0 := by
  refine ⟨fun h hc => h (by rw [hc, map_zero, zero_mul]), fun hc => (S.term_valVec hc e).1⟩

/-- **Distinct cosets give distinct values**: for rows in pairwise distinct cosets, a
combination `∑ c_i(q) g_i` with polynomial coefficients, not all zero, has a unique summand of
lowest value; the sum is nonzero and has its value. -/
theorem sum_lowest {ι : Type*} [Fintype ι] (rows : ι → LowerPos n)
    (hrows : ∀ i j, S.SameCoset (rows i) (rows j) → i = j)
    (c : ι → MvPolynomial (Fin (numParams a a' z)) ℂ) (hc : ∃ i, c i ≠ 0) :
    ∃ i₀, c i₀ ≠ 0 ∧ ∑ i, aeval S.q (c i) * S.T (rows i).row (rows i).col ≠ 0 ∧
      valVec b (∑ i, aeval S.q (c i) * S.T (rows i).row (rows i).col) =
        polyVec S.W (c i₀) + ω (rows i₀) ∧
      ∀ i, i ≠ i₀ → c i ≠ 0 → toLex (polyVec S.W (c i₀) + ω (rows i₀)) <
        toLex (polyVec S.W (c i) + ω (rows i)) := by
  obtain ⟨i₀, -, h0, h1, h2, h3⟩ := exists_lowest Finset.univ
    (fun i => aeval S.q (c i) * S.T (rows i).row (rows i).col)
    (by obtain ⟨i, hi⟩ := hc; exact ⟨i, Finset.mem_univ _, (S.term_ne_zero_iff _ _).2 hi⟩)
    (fun i _ j _ hi hj hv => by
      rw [S.term_ne_zero_iff] at hi hj
      rw [(S.term_valVec hi _).2, (S.term_valVec hj _).2] at hv
      refine hrows i j ?_
      have : ω (rows i) - ω (rows j) = polyVec S.W (c j) - polyVec S.W (c i) := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm, ← hv, add_comm]
      rw [SameCoset, this]
      exact Submodule.sub_mem _ (polyVec_mem_span _ _) (polyVec_mem_span _ _))
  rw [S.term_ne_zero_iff] at h0
  refine ⟨i₀, h0, h1, by rw [h2, (S.term_valVec h0 _).2], fun i hi hci => ?_⟩
  have := h3 i (Finset.mem_univ _) hi ((S.term_ne_zero_iff _ _).2 hci)
  rwa [(S.term_valVec h0 _).2, (S.term_valVec hci _).2] at this

/-- `∑_f c_f(q) g_{I f} = ∑_g ((c M_I)_g)(q) s_g`, by (2.10). -/
theorem sum_rows_eq (rows : AllowedPos z → LowerPos n)
    (c : AllowedPos z → MvPolynomial (Fin (numParams a a' z)) ℂ) :
    ∑ f, aeval S.q (c f) * S.T (rows f).row (rows f).col =
      ∑ g, aeval S.q ((c ᵥ* rowsMat a a' z rows) g) * S.s g := by
  simp only [S.eq_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum, vecMul, rowsMat,
    Matrix.submatrix_apply, id, map_sum, map_mul, S.paramMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-- **`M_I` is invertible over `ℂ(q)`** for positions `I` in distinct cosets: a dependence among
its rows would give a vanishing combination `∑ c_f(q) g_{I f}` by (2.10). -/
theorem det_rows_ne_zero (rows : AllowedPos z → LowerPos n)
    (hrows : ∀ f g, S.SameCoset (rows f) (rows g) → f = g) :
    (rowsMat a a' z rows).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  obtain ⟨-, -, hne, -⟩ := S.sum_lowest rows hrows c (Function.ne_iff.1 hc)
  rw [S.sum_rows_eq rows c, hcM] at hne
  simp at hne

/-- **Cramer's rule at the solution**: `g_e det M_I(q) = ∑_f D_{ef}(q) g_{I f}` with
`D = M adj(M_I)`. -/
theorem cramer_eval (rows : AllowedPos z → LowerPos n) (e : LowerPos n) :
    aeval S.q (rowsMat a a' z rows).det * S.T e.row e.col =
      ∑ f, aeval S.q ((formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f) *
        S.T (rows f).row (rows f).col := by
  rw [S.sum_rows_eq rows]
  have hmat : formalMatrix a a' z * adjugate (rowsMat a a' z rows) * rowsMat a a' z rows =
      (rowsMat a a' z rows).det • formalMatrix a a' z := by
    rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have hN : (fun f => (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f) ᵥ*
      rowsMat a a' z rows = (rowsMat a a' z rows).det • formalMatrix a a' z e := by
    funext g
    exact congrFun (congrFun hmat e) g
  rw [hN, S.eq_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, S.paramMatrix_apply, mul_assoc]

/-- **The lowest summand of Cramer's rule**: for positions `I` in distinct cosets,
the sum `∑_f D_{ef}(q) g_{I f}` has a unique summand of lowest value, and its value is that of
`g_e det M_I(q)`. -/
theorem exists_lowest_column (rows : AllowedPos z → LowerPos n)
    (hrows : ∀ f g, S.SameCoset (rows f) (rows g) → f = g) (e : LowerPos n) :
    ∃ f₀, (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f₀ ≠ 0 ∧
      polyVec S.W ((formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f₀) + ω (rows f₀) =
        polyVec S.W (rowsMat a a' z rows).det + ω e ∧
      ∀ f, f ≠ f₀ → (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f ≠ 0 →
        toLex (polyVec S.W (rowsMat a a' z rows).det + ω e) <
          toLex (polyVec S.W ((formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f) +
            ω (rows f)) := by
  have hΔ := S.det_rows_ne_zero rows hrows
  have hL := S.term_valVec hΔ e
  have hc : ∃ f, (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := S.cramer_eval rows e
    simp only [h, map_zero, zero_mul, Finset.sum_const_zero] at this
    exact hL.1 this
  obtain ⟨f₀, hf₀, -, hv, hlt⟩ := S.sum_lowest rows hrows
    (fun f => (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f) hc
  have hv' : polyVec S.W (rowsMat a a' z rows).det + ω e =
      polyVec S.W ((formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f₀) + ω (rows f₀) := by
    rw [← hL.2, S.cramer_eval rows e]
    exact hv
  refine ⟨f₀, hf₀, hv'.symm, fun f hf hcf => ?_⟩
  rw [hv']
  exact hlt f hf hcf

end ValuedSolution

end Counting

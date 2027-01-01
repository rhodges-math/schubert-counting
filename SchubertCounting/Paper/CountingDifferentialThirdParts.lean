module

public import SchubertCounting.Paper.CountingDifferentialThirdSol

/-!
# The `x`- and `ζ`-parts from the upper tangent isomorphism of the pair

`LinTangent.xz_parts`: if `δg = N U P_{w₀} τ V + U P_{w₀} d V + U P_{w₀} τ δV`, the `x`- and
`ζ`-parts of a solution at `δg` are the unique solution for `N` of the upper analogue of the tangent
isomorphism of the pair. `upperSol N` is this solution for every upper `N`; it is additive and
linear in `N`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The relation of the upper analogue of the tangent isomorphism of the pair for directions
`(ξ_x, ξ_ζ)`, upper `N` and `β`. -/
def UpperRel (p : ChartPoint R n h a a' z)
    (ξ : (Fin (paramCount a z) → Matrix (Fin h) (Fin h) R) ×
      (Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) R))
    (N β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) : Prop :=
  chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξ.1) -
      p.U * chartDiff (insertionWord a) (scanChoices a (Fin.revPerm * a')) p.ζ
        (extendZero ξ.2) * p.c = N * p.gA + p.gA * β

/-- `extendZero` is additive. -/
theorem extendZero_add {d : ℕ} (ξ ξ' : Fin d → Matrix (Fin h) (Fin h) R) :
    extendZero (ξ + ξ') = fun k => extendZero ξ k + extendZero ξ' k :=
  funext fun k => by unfold extendZero; split_ifs <;> simp

/-- `extendZero` is linear. -/
theorem extendZero_smul {d : ℕ} (t : R) (ξ : Fin d → Matrix (Fin h) (Fin h) R) :
    extendZero (t • ξ) = fun k => t • extendZero ξ k + (fun _ => 0) k :=
  funext fun k => by unfold extendZero; split_ifs <;> simp

/-- The chart differential is additive. -/
theorem chartDiff_add (w : List (Fin (n - 1))) (ch : List Bool)
    (q ξ ξ' : ℕ → Matrix (Fin h) (Fin h) R) :
    chartDiff w ch q (fun k => ξ k + ξ' k) = chartDiff w ch q ξ + chartDiff w ch q ξ' := by
  simpa using chartDiff_lincomb w ch q ξ ξ' 1

/-- The chart differential is linear. -/
theorem chartDiff_smul' (w : List (Fin (n - 1))) (ch : List Bool)
    (q ξ : ℕ → Matrix (Fin h) (Fin h) R) (t : R) :
    chartDiff w ch q (fun k => t • ξ k + (fun _ => 0) k) = t • chartDiff w ch q ξ := by
  rw [chartDiff_lincomb, chartDiff_zero, add_zero]

/-- Sums of upper matrices are upper. -/
theorem IsUpper.add' {M M' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : IsUpper M) (hM' : IsUpper M') : IsUpper (M + M') :=
  fun r c hrc => by rw [Matrix.add_apply, hM r c hrc, hM' r c hrc, add_zero]

/-- Multiples of upper matrices are upper. -/
theorem IsUpper.smul' (t : R) {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : IsUpper M) : IsUpper (t • M) :=
  fun r c hrc => by rw [Matrix.smul_apply, hM r c hrc, smul_zero]

/-- Solutions of the upper relation add. -/
theorem UpperRel.add {p : ChartPoint R n h a a' z} {ξ ξ'} {N N' β β'}
    (h1 : UpperRel p ξ N β) (h2 : UpperRel p ξ' N' β') : UpperRel p (ξ + ξ') (N + N') (β + β') := by
  unfold UpperRel at *
  rw [Prod.fst_add, Prod.snd_add, extendZero_add, extendZero_add, chartDiff_add, chartDiff_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
    show ∀ A A' B B' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      A + A' - (B + B') = (A - B) + (A' - B') from fun _ _ _ _ => by abel, h1, h2]
  abel

/-- Solutions of the upper relation scale. -/
theorem UpperRel.smul {p : ChartPoint R n h a a' z} {ξ} {N β} (t : R)
    (h1 : UpperRel p ξ N β) : UpperRel p (t • ξ) (t • N) (t • β) := by
  unfold UpperRel at *
  rw [Prod.smul_fst, Prod.smul_snd, extendZero_smul, extendZero_smul, chartDiff_smul',
    chartDiff_smul', Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h1, smul_add,
    Matrix.smul_mul, Matrix.mul_smul]

open Classical in
/-- The unique solution of the upper analogue of the tangent isomorphism of the pair for an upper
`N` (`0` otherwise). -/
noncomputable def upperSol (p : ChartPoint R n h a a' z) (hupper : UpperTangentIso p)
    (N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    (Fin (paramCount a z) → Matrix (Fin h) (Fin h) R) ×
      (Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) R) :=
  if hN : IsUpper N then (hupper N hN).exists.choose else 0

/-- `upperSol N` solves the upper analogue of the tangent isomorphism of the pair. -/
theorem upperSol_spec {p : ChartPoint R n h a a' z} (hupper : UpperTangentIso p)
    {N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hN : IsUpper N) :
    ∃ β, IsUpper β ∧ UpperRel p (upperSol p hupper N) N β := by
  rw [upperSol, dite_eq_left_of_eq_true (eq_true hN)]
  exact (hupper N hN).exists.choose_spec

/-- `upperSol N` is the only solution. -/
theorem upperSol_eq {p : ChartPoint R n h a a' z} (hupper : UpperTangentIso p)
    {N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hN : IsUpper N) {ξ}
    (hξ : ∃ β, IsUpper β ∧ UpperRel p ξ N β) : upperSol p hupper N = ξ :=
  (hupper N hN).unique (upperSol_spec hupper hN) hξ

/-- `upperSol` is additive on upper matrices. -/
theorem upperSol_add {p : ChartPoint R n h a a' z} (hupper : UpperTangentIso p)
    {N N' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hN : IsUpper N)
    (hN' : IsUpper N') :
    upperSol p hupper (N + N') = upperSol p hupper N + upperSol p hupper N' := by
  obtain ⟨β, hβ, e⟩ := upperSol_spec hupper hN
  obtain ⟨β', hβ', e'⟩ := upperSol_spec hupper hN'
  exact upperSol_eq hupper (hN.add' hN') ⟨β + β', hβ.add' hβ', e.add e'⟩

/-- `upperSol` is linear on upper matrices. -/
theorem upperSol_smul {p : ChartPoint R n h a a' z} (hupper : UpperTangentIso p)
    {N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hN : IsUpper N) (t : R) :
    upperSol p hupper (t • N) = t • upperSol p hupper N := by
  obtain ⟨β, hβ, e⟩ := upperSol_spec hupper hN
  exact upperSol_eq hupper (hN.smul' t) ⟨t • β, hβ.smul' t, e.smul t⟩

/-- **The `x`- and `ζ`-parts from the upper analogue of the tangent isomorphism of the pair**: if
`δg = N U P_{w₀} τ V + U P_{w₀} d V + U P_{w₀} τ δV` (`N U`, `δV` strictly upper, `d` block
diagonal), then a solution of the linearized system at `δg` has `x`- and `ζ`-parts
`upperSol N`. -/
theorem LinTangent.xz_parts {p : ChartPoint R n h a a' z}
    {δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hlin : LinTangent p δT ξ)
    (hupper : UpperTangentIso p) {N d δV : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hN : IsUpper N) (hNU : IsStrictUpperTri (N * p.U)) (hd : ∀ r c : Fin n, r ≠ c → d r c = 0)
    (hV : IsStrictUpperTri δV)
    (eF : δT = N * p.U * permBlock Fin.revPerm * p.τ * p.V +
      p.U * permBlock Fin.revPerm * d * p.V + p.U * permBlock Fin.revPerm * p.τ * δV) :
    outX ξ = extendZero (upperSol p hupper N).1 ∧
      outZ ξ = extendZero (upperSol p hupper N).2 := by
  obtain ⟨-, δU, δV₀, δc, -, hU, hV₀, hc, -, eTh, eF₀⟩ := hlin
  have hδU : δU = N * p.U := by
    refine sub_eq_zero.mp (fsplit_zero p (hU.sub hNU) (d := p.dTau ξ - d) (fun r c hrc => by
      rw [Matrix.sub_apply, ChartPoint.dTau, diagonal_apply_ne _ hrc, hd r c hrc, sub_zero])
      (hV₀.sub hV) ?_)
    have e := eF₀.symm.trans eF
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    rw [show ∀ A A' B B' C C' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      A - A' + (B - B') + (C - C') = (A + B + C) - (A' + B' + C') from
        fun _ _ _ _ _ _ => by abel, e, sub_self]
  obtain ⟨ci, hci, -, hcci⟩ := p.borel_c.exists_inv
  have hgA : p.gA = p.U * p.gC * p.c := p.third
  set s := upperSol p hupper N
  obtain ⟨β, hβ, es⟩ := upperSol_spec hupper hN
  set ex : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R := fun k => outX ξ k.1 - s.1 k
  set ez : Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) R :=
    fun k => outZ ξ k.1 - s.2 k
  have hex : extendZero ex = fun k => outX ξ k - extendZero s.1 k := funext fun k => by
    by_cases hk : k < paramCount a z
    · simp [ex, extendZero, hk]
    · simp [extendZero, outX, hk]
  have hez : extendZero ez = fun k => outZ ξ k - extendZero s.2 k := funext fun k => by
    by_cases hk : k < paramCount a (Fin.revPerm * a')
    · simp [ez, extendZero, hk]
    · simp [extendZero, outZ, hk]
  have hsol : ∃ β, IsUpper β ∧ UpperRel p (ex, ez) 0 β := by
    refine ⟨ci * δc - β, fun r c hcr => by
      rw [Matrix.sub_apply, (hci.1.mul hc) r c hcr, hβ r c hcr, sub_zero], ?_⟩
    unfold UpperRel at es ⊢
    rw [hex, hez, chartDiff_sub, chartDiff_sub, Matrix.zero_mul, zero_add, Matrix.mul_sub,
      Matrix.sub_mul]
    have e2 : p.dA ξ - p.U * p.dC ξ * p.c = N * p.gA + p.gA * (ci * δc) := by
      rw [eTh, hδU, hgA]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc p.c ci δc, hcci, Matrix.one_mul]
      abel
    simp only [ChartPoint.dA, ChartPoint.dC] at e2
    rw [show ∀ A B C E : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      A - C - (B - E) = (A - B) - (C - E) from fun _ _ _ _ => by abel, e2, es, Matrix.mul_sub]
    abel
  have h00 : ∃ β, IsUpper β ∧ UpperRel p (0, 0) 0 β := ⟨0, fun _ _ _ => rfl, by
    unfold UpperRel; simp [extendZero_zero, chartDiff_zero]⟩
  have huniq := (hupper 0 (fun _ _ _ => rfl)).unique hsol h00
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · have := congrFun (congrArg extendZero (congrArg Prod.fst huniq)) k
    rw [hex, extendZero_zero] at this
    exact sub_eq_zero.mp this
  · have := congrFun (congrArg extendZero (congrArg Prod.snd huniq)) k
    rw [hez, extendZero_zero] at this
    exact sub_eq_zero.mp this

end Counting

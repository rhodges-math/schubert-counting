module

public import SchubertCounting.Paper.CountingPivotMoves
public import SchubertCounting.Paper.CountingOmissionTensor

/-! # The operations of the diagram in the proof of Theorem 4.5

The reflections of an omission chart move one pivot value list to another, and their parameters
are the omission values in order. Following `R_G`, then adding `δ` coordinate by coordinate,
then following `R_F` in reverse and `R_H`, gives one list of operations whose first factors and
second factors are the two sides of each summand in the last line of (4.45). For
`g = U P_{w₀} Λ V` the reversed pivot values of `g` are the valuations of the diagonal of `Λ`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA
open scoped TensorProduct

section Lists

variable {n : ℕ} {V : Type*} [AddCommGroup V]

omit [AddCommGroup V] in
/-- The parameters of the omission reflections are among the omission values. -/
theorem omissionReflections_param_mem (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (steps : List DeodharStep) (xs : List V) :
    ∀ p ∈ omissionReflections σ word steps xs, p.2.2 ∈ xs := by
  induction word generalizing σ steps xs with
  | nil => simp [omissionReflections]
  | cons i word ih =>
    cases steps with
    | nil => simp [omissionReflections]
    | cons s steps =>
      cases s with
      | up => exact ih _ _ _
      | down => exact ih _ _ _
      | stay =>
        cases xs with
        | nil => simp [omissionReflections]
        | cons x xs =>
          intro p hp
          rw [omissionReflections, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih σ steps xs p hp)

omit [AddCommGroup V] in
/-- With one value for each omission, the parameters of the omission reflections are the
omission values in order. -/
theorem omissionReflections_params (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (steps : List DeodharStep) (xs : List V) (hl : steps.length = word.length)
    (hx : xs.length = steps.count .stay) :
    (omissionReflections σ word steps xs).map (fun p => p.2.2) = xs := by
  induction word generalizing σ steps xs with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at hl
    subst hl
    rw [List.count_nil, List.length_eq_zero_iff] at hx
    subst hx
    simp [omissionReflections]
  | cons i word ih =>
    obtain _ | ⟨s, steps⟩ := steps
    · simp at hl
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      cases s with
      | up => exact ih _ steps xs hl (by simpa [List.count_cons] using hx)
      | down => exact ih _ steps xs hl (by simpa [List.count_cons] using hx)
      | stay =>
        obtain _ | ⟨x, xs⟩ := xs
        · simp at hx
        · change ((σ (letterLeft i), σ (letterRight i), x) ::
            omissionReflections σ word steps xs).map _ = x :: xs
          rw [List.map_cons, ih σ steps xs hl (by simpa [List.count_cons] using hx)]

/-- A sequence of reflections records one increment per reflection. -/
theorem length_reflectIncrements [DecidableEq (Fin n)] (ps : List (Fin n × Fin n × V))
    (a : Fin n → V) : (reflectIncrements ps a).length = ps.length := by
  rw [← moveIncrements_reflectMoves, length_moveIncrements, reflectMoves, List.length_map]

/-- The operations of the diagram in the proof of Theorem 4.5: follow `R_G`, add `δ`
coordinate by coordinate in increasing order, follow `R_F` in reverse, then follow `R_H`. -/
def diagramMoves (RF RG RH : List (Fin n × Fin n × V)) (δ : Fin n → V) :
    List (PivotMove (Fin n) × V) :=
  reflectMoves RG ++ (shiftMoves (List.finRange n) δ ++ (reflectMoves RF.reverse ++
    reflectMoves RH))

omit [AddCommGroup V] in
/-- The first factors along the diagram. -/
theorem diagramMoves_firstFactors (RF RG RH : List (Fin n × Fin n × V)) (δ : Fin n → V) :
    (diagramMoves RF RG RH δ).map Prod.snd = RG.map (fun p => p.2.2) ++
      ((List.finRange n).map δ ++ ((RF.map fun p => p.2.2).reverse ++ RH.map fun p => p.2.2)) := by
  simp only [diagramMoves, List.map_append, reflectMoves_firstFactors, shiftMoves_firstFactors,
    List.map_reverse]

/-- The second factors along the diagram. -/
theorem diagramMoves_increments (RF RG RH : List (Fin n × Fin n × V)) (δ a : Fin n → V) :
    moveIncrements (diagramMoves RF RG RH δ) a = reflectIncrements RG a ++
      ((List.finRange n).map (fun i => reflectSeq RG a i + δ i) ++
        (reflectIncrements RF.reverse (reflectSeq RG a + δ) ++
          reflectIncrements RH (reflectSeq RF.reverse (reflectSeq RG a + δ)))) := by
  have hrun : moveRun (shiftMoves (List.finRange n) δ) (reflectSeq RG a) =
      reflectSeq RG a + δ := by
    rw [moveRun_shiftMoves (List.nodup_finRange n)]
    funext j
    simp [List.mem_finRange]
  simp only [diagramMoves, moveIncrements_append, moveRun_reflectMoves,
    moveIncrements_reflectMoves, moveIncrements_shiftMoves (List.nodup_finRange n), hrun]

variable [Module ℚ V] in
/-- A sum of tensors over two lists of length `N` is a sum over `Fin N`. -/
theorem sum_zipWith_tmul_eq_sum_fin {N : ℕ} (l k : List V) (hl : l.length = N)
    (hk : k.length = N) :
    (List.zipWith (fun x y => x ⊗ₜ[ℚ] y) l k).sum =
      ∑ r : Fin N, l[r.val]'(by omega) ⊗ₜ[ℚ] k[r.val]'(by omega) := by
  have h : List.zipWith (fun x y => x ⊗ₜ[ℚ] y) l k =
      List.ofFn (fun r : Fin N => l[r.val]'(by omega) ⊗ₜ[ℚ] k[r.val]'(by omega)) := by
    apply List.ext_getElem
    · simp [hl, hk]
    · intro i _ _
      simp
  rw [h, List.sum_ofFn]

omit [AddCommGroup V] in
/-- The range of the entries of a list of length `N`, indexed by `Fin N`. -/
theorem range_getElem_fin_eq {N : ℕ} (l : List V) (hl : l.length = N) :
    Set.range (fun r : Fin N => l[r.val]'(by omega)) = {x | x ∈ l} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.val, by omega, hr⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, by omega⟩, h⟩

variable [Module ℚ V] in
/-- Negating the second factors negates a sum of tensors. -/
theorem sum_zipWith_tmul_neg (xs ys : List V) :
    (List.zipWith (fun x y => x ⊗ₜ[ℚ] y) xs (ys.map fun v => -v)).sum =
      -(List.zipWith (fun x y => x ⊗ₜ[ℚ] y) xs ys).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih,
        TensorProduct.tmul_neg, neg_add]

end Lists

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ
local notation "Pm" => permMatrixUnit D (m + 1)

/-- `d_{w₀}(g) = P_{w₀} d_id(Λ)` for `g = U P_{w₀} Λ V`. -/
theorem pivotValues_rev_eq_diagonal (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {g Uu Λ Vv : U} (hU : IsUpperUni Uu.val) (hΛ : IsDiagUnit Λ.val) (hV : IsUpperUni Vv.val)
    (hfac : g = Uu * Pm Fin.revPerm * Λ * Vv) (i : Fin (m + 1)) :
    divisionRingOrderedPivotValues ν ψ g Fin.revPerm i =
      ψ (val0 ν (Λ.val (Fin.revPerm i) (Fin.revPerm i))) := by
  have hZ : InUpperBorel (Λ * Vv).val := hΛ.inUpperBorel.mul hV.inUpperBorel
  have hgZ : g = Uu * (Pm Fin.revPerm * (Λ * Vv)) := by
    rw [hfac]
    simp only [mul_assoc]
  rw [hgZ, divisionRingPivotValues_rev_mul_upper ν ψ hU.1,
    divisionRingOrderedPivotValues_upperUni ν ψ hU, zero_add, pivotValues_perm_mul_upper ν ψ hZ,
    Fin.revPerm_symm]
  have hd (j : Fin (m + 1)) : (Λ * Vv).val j j = Λ.val j j := by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j
      (fun k _ hk => by rw [hΛ.1 j k (Ne.symm hk), zero_mul]) (by simp), hV.2 j, mul_one]
  exact congrArg (fun x => ψ (val0 ν x)) (hd _)

end Counting

module

public import SchubertCounting.Paper.CountingFixedJoinProductReadback

/-! # Assembly of the first-list coefficient system at a passive table point -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E γ : Type} [Field E] {ι β : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
  [DecidableEq β] {h N : ℕ}

section Assembly

/-- The scalar matrix obtained by evaluating a coefficient family with passive blocks. -/
noncomputable def passiveTensorLaur (C : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (Y : ι → Matrix β β E) :
    Matrix ((Fin h × β) × γ) ((Fin h × β) × γ) (Laur E) :=
  Matrix.of fun i j => ∑ l, C l (i.1.1, i.2) (j.1.1, j.2) * MNSeries.C (Y l i.1.2 j.1.2)

omit [DecidableEq β] in
/-- Coefficient assembly with scalar matrices on the active factor commutes with returning
the passive matrix blocks. -/
theorem tensorWindow_passiveWindow (C : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (Y : ι → Matrix β β E) :
    tensorWindow (fun i => passiveWindow N (C i)) (fun i => (Y i).map (Matrix.scalar γ)) =
      passiveWindow N (passiveTensorLaur C Y) := by
  refine Matrix.ext fun i j => Matrix.ext fun a b => ?_
  change (∑ l, passiveWindow N (C l) (i.1.1, i.2) j.1 * Matrix.scalar γ (Y l i.1.2 j.2)) a b =
    coeffL (∑ l, C l (i.1.1, a) (j.1, b) * MNSeries.C (Y l i.1.2 j.2)) i.2
  rw [Matrix.sum_apply, coeffL_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, coeffL_mul_C]
  rfl

/-- Read the coefficient contraction in scalar coordinates while retaining the passive
rows and columns. -/
noncomputable def passiveContracted (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (letters : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (sim : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h) :
    Option ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E)
  | none => Matrix.of fun i j => sim i j + if i.1 = e then base (e, i.2) j else 0
  | some l => -letters l

omit [Fintype ι] in
/-- The coefficient contraction can be read directly from the windows of the product tables. -/
theorem contractedWindow_passiveWindow (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (letters : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (sim : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h) (k : Option ι) :
    contractedWindow (passiveWindow N base) (fun i => passiveWindow N (letters i))
      (passiveWindow N sim) e k = passiveWindow N (passiveContracted base letters sim e k) := by
  refine Matrix.ext fun i j => Matrix.ext fun a b => ?_
  cases k with
  | some k => simp [contractedWindow, passiveWindow, passiveContracted, coeffL_neg]
  | none =>
    by_cases hi : i.1 = e
    · simp [contractedWindow, passiveWindow, passiveContracted, hi, coeffL_add]
    · simp [contractedWindow, passiveWindow, passiveContracted, hi, coeffL_add, coeffL_zero]

omit [Fintype ι] [Fintype γ] [DecidableEq γ] in
private theorem passiveContracted_integral (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (letters : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (sim : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h)
    (hBase : IsIntMat base) (hLetters : ∀ l, IsIntMat (letters l)) (hSim : IsIntMat sim)
    (k : Option ι) : IsIntMat (passiveContracted base letters sim e k) := by
  intro i j
  cases k with
  | some l => exact isIntL_neg (hLetters l i j)
  | none =>
    apply isIntL_add (hSim i j)
    split_ifs
    · exact hBase _ _
    · exact isIntL_zero

/-- Repeat the selected base column on the active factor while retaining the passive rows. -/
def repeatPassiveCol (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h) :
    Matrix ((Fin h × β) × γ) (β × γ) (Laur E) :=
  Matrix.of fun i j => if i.1.2 = j.1 then base (i.1.1, i.2) (e, j.2) else 0

/-- Repeat the selected base row on the active factor while retaining the passive columns. -/
def repeatPassiveRow (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h) :
    Matrix (β × γ) ((Fin h × β) × γ) (Laur E) :=
  Matrix.of fun i j => if i.1 = j.1.2 then base (e, i.2) (j.1.1, j.2) else 0

omit [Fintype γ] [DecidableEq γ] in
private theorem repeatPassiveCol_integral (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (e : Fin h) (hBase : IsIntMat base) : IsIntMat (repeatPassiveCol (β := β) base e) := by
  intro i j
  change IsIntL (if i.1.2 = j.1 then base (i.1.1, i.2) (e, j.2) else 0)
  split_ifs
  · exact hBase _ _
  · exact isIntL_zero

omit [Fintype γ] [DecidableEq γ] in
private theorem repeatPassiveRow_integral (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (e : Fin h) (hBase : IsIntMat base) : IsIntMat (repeatPassiveRow (β := β) base e) := by
  intro i j
  change IsIntL (if i.1 = j.1.2 then base (e, i.2) (j.1.1, j.2) else 0)
  split_ifs
  · exact hBase _ _
  · exact isIntL_zero

omit [Fintype γ] [DecidableEq γ] in
private theorem repeatBaseColWindow_passiveWindow (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (e : Fin h) :
    repeatBaseColWindow (β := β) (passiveWindow N base) e =
        passiveWindow N (repeatPassiveCol base e) := by
  refine Matrix.ext fun i j => Matrix.ext fun a b => ?_
  by_cases h : i.1.2 = j
  · simp [repeatBaseColWindow, passiveWindow, repeatPassiveCol, h]
  · simp [repeatBaseColWindow, passiveWindow, repeatPassiveCol, h, coeffL_zero]

omit [Fintype γ] [DecidableEq γ] in
private theorem repeatBaseRowWindow_passiveWindow (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (e : Fin h) :
    repeatBaseRowWindow (β := β) (passiveWindow N base) e =
        passiveWindow N (repeatPassiveRow base e) := by
  refine Matrix.ext fun i j => Matrix.ext fun a b => ?_
  by_cases h : i.1 = j.2
  · simp [repeatBaseRowWindow, passiveWindow, repeatPassiveRow, h]
  · simp [repeatBaseRowWindow, passiveWindow, repeatPassiveRow, h, coeffL_zero]

/-- The exact Laurent scalar system underlying the blocked first-list update. -/
noncomputable def passiveJoinSystem (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (letters : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (sim : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h)
    (bit : Option ι → Bool) (Y : Option ι → Matrix β β E) :
    Matrix ((Fin h × β) × γ) ((Fin h × β) × γ) (Laur E) :=
  passiveTensorLaur
      (fun k => piScale ((bit k).toNat : ℤ) (passiveContracted base letters sim e k)) Y

/-- The blocked table system and ends are the exact windows of their scalar Laurent assembly. -/
theorem passiveJoinReadback_of_congruence [Fintype β]
    (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (letters : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (sim : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h) (b : ℕ)
    (bit : Option ι → Bool) (Y : Option ι → Matrix β β E) (Z : Matrix (β × γ) (β × γ) (Laur E))
    (hBase : IsIntMat base) (hLetters : ∀ l, IsIntMat (letters l)) (hSim : IsIntMat sim)
    (hCong :
      let L := passiveJoinSystem base letters sim e bit Y
      let V := piScale b (repeatPassiveCol (β := β) base e)
      let U := piScale b (repeatPassiveRow (β := β) base e)
      (∃ W : Matrix (((Fin h × β) × γ) × Fin N) (β × γ) E, truncMat N L * W = truncColumns N V) ∧
        ∀ W, truncMat N L * W = truncColumns N V → truncMat N U * W = truncColumns N Z) :
    FixedJoinReadback
        (⟨passiveWindow N base, fun l => passiveWindow N (letters l), passiveWindow N sim⟩ :
        StoredJoinWindows ι (Matrix γ γ E) N h) e b bit (passiveLift Y) (passiveWindow N Z) := by
  let S : StoredJoinWindows ι (Matrix γ γ E) N h :=
    ⟨passiveWindow N base, fun l => passiveWindow N (letters l), passiveWindow N sim⟩
  have hL : finiteJoinSystem S e bit (passiveLift Y) =
      convolutionWindow (passiveWindow N (passiveJoinSystem base letters sim e bit Y)) := by
    unfold finiteJoinSystem passiveJoinSystem passiveLift
    have hRead (k : Option ι) : contractedWindow S.base S.individual S.simultaneous e k =
        passiveWindow N (passiveContracted base letters sim e k) :=
      contractedWindow_passiveWindow base letters sim e k
    simp only [hRead,
        shift_passiveWindow _ (passiveContracted_integral _ _ _ _ hBase hLetters hSim _),
      tensorWindow_passiveWindow]
  have hV : finiteJoinCols (β := β) S e b =
      passiveWindow N (piScale b (repeatPassiveCol base e)) := by
    change shiftWindow b (repeatBaseColWindow (passiveWindow N base) e) = _
    rw [repeatBaseColWindow_passiveWindow,
        shift_passiveWindow _ (repeatPassiveCol_integral _ _ hBase)]
  have hU : finiteJoinReadback (β := β) S e b =
      convolutionWindow (passiveWindow N (piScale b (repeatPassiveRow base e))) := by
    change convolutionWindow (shiftWindow b (repeatBaseRowWindow (passiveWindow N base) e)) = _
    rw [repeatBaseRowWindow_passiveWindow,
        shift_passiveWindow _ (repeatPassiveRow_integral _ _ hBase)]
  change FixedJoinReadback S e b bit (passiveLift Y) (passiveWindow N Z)
  unfold FixedJoinReadback
  rw [hL, hV, hU]
  exact passiveWindow_congruence _ _ _ _ hCong

end Assembly

end Counting.FixedJoin

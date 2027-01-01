module

public import SchubertCounting.Paper.CountingSpanLexFibreCard

/-! # The valuation fibers of lexicographic chart solutions -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n))

/-- For an independently valued strictly Monge monomial target, the solution
quotient by equality of ordered parameter values is the consistent label set.
Each quotient fiber has cardinality equal to the label weight.  -/
theorem exists_chartLabelMap_of_lex
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω) :
    let a := Fin.revPerm * u
    let a' := Fin.revPerm * v
    let z := Fin.revPerm * w
    let X := {q // ChartSolution a a' z (valuedTarget ω) q}
    let J := ↥(consistentLabels a a' z ω)
    ∃ lab : X → J, Function.Surjective lab ∧
      (∀ q r, lab q = lab r ↔ ∀ i, valVec b (q.val i) = valVec b (r.val i)) ∧
      ∀ j : J, Nat.card {q // lab q = j} = j.val.weight := by
  classical
  intro a a' z X J
  let T := valuedTarget ω
  have hT := isValuedTarget_valuedTarget ω
  have ha : (permutationCoxeterSystem n).BruhatLE z a := bruhatLE_rev_mul_iff.mpr hu
  have ha' : (permutationCoxeterSystem n).BruhatLE z a' := bruhatLE_rev_mul_iff.mpr hv
  have hd : Fintype.card (AllowedPos z) + numParams a a' z = numLower n :=
    card_allowedPos_add_numParams u v w hbal ha ha'
  let ψ := (ofLexAddEquiv (Fin b → ℚ)).toAddMonoidHom
  have hValue (e : LowerPos n) :
      val0 (val b) (T e.row e.col) = toLex (ω e) := by
    rw [val0, val_of_ne_zero b (hT.2 e).1, (hT.2 e).2]
    rfl
  have hMonge : IsStrictMongeValue (fun e : LowerPos n => val0 (val b) (T e.row e.col)) := by
    intro i k j l hjl hli hik
    simp only [hValue]
    exact hm i j k l hjl hli hik
  have hIndT : LinearIndependent ℚ (fun e : LowerPos n => ψ (val0 (val b) (T e.row e.col))) := by
    have he : (fun e : LowerPos n => ψ (val0 (val b) (T e.row e.col))) = ω := by
      funext e
      rw [hValue]
      rfl
    rwa [he]
  have hInd (q : X) : LinearIndependent ℚ (fun i => valVec b (q.val i)) := by
    have h := (chartSolution_valueSpan (val b) ψ hbal ha ha' hT.1
      (fun i j h => (hT.2 (LowerPos.mk i j h)).1) hMonge hIndT q.property).1
    have he : (fun i => ψ (val0 (val b) (q.val i))) = fun i => valVec b (q.val i) := by
      funext i
      rw [val0, val_of_ne_zero b (q.property.1 i)]
      rfl
    rwa [he] at h
  have hUnique (q : X) := existsUnique_labelAt ha ha' hT hω hd q.property (hInd q)
  have hEx (q : X) : ∃ j : J, ∀ i, valVec b (q.val i) = j.val.values ω i := by
    obtain ⟨L, ⟨hL, hv⟩, -⟩ := hUnique q
    exact ⟨⟨L, hL⟩, hv⟩
  choose lab hLab using hEx
  have hLab' (q : X) (j : J) : lab q = j ↔ ∀ i, valVec b (q.val i) = j.val.values ω i := by
    constructor
    · rintro rfl
      exact hLab q
    · intro hV
      obtain ⟨P, -, hP⟩ := hUnique q
      exact Subtype.ext ((hP (lab q).val ⟨(lab q).property, hLab q⟩).trans
        (hP j.val ⟨j.property, hV⟩).symm)
  have hCard (j : J) : Nat.card {q // lab q = j} = j.val.weight := by
    obtain ⟨hL, hA⟩ := (mem_consistentLabels a a' z ω).mp j.property
    let e : {q // lab q = j} ≃
        {q // ChartSolution a a' z T q ∧ ∀ i, valVec b (q i) = j.val.values ω i} :=
      { toFun := fun q => ⟨q.val.val, q.val.property, (hLab' q.val j).mp q.property⟩
        invFun := fun q => ⟨⟨q.val, q.property.1⟩, (hLab' _ j).mpr q.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (card_lexLabelSolutions_eq u v w hbal hu hv ω hω hm hL hA)
  refine ⟨lab, ?_, ?_, hCard⟩
  · intro j
    have hL := ((mem_consistentLabels a a' z ω).mp j.property).1
    have hp : 0 < Nat.card {q // lab q = j} := by
      rw [hCard]
      exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hL.det_ne)
    exact (Nat.card_pos_iff.mp hp).1.elim fun q => ⟨q.val, q.property⟩
  · intro q r
    rw [hLab' q (lab r)]
    exact forall_congr' fun i => by rw [hLab r i]

end Counting

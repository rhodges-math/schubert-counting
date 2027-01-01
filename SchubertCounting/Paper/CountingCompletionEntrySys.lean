module

public import SchubertCounting.Paper.CountingDigitsTrialHoldsTwo
public import SchubertCounting.Paper.CountingSkewTight
public import SchubertCounting.Paper.CountingSkewSystemsOps

/-!
# The system `α (I - ∑_ℓ M_ℓ [ℓ])⁻¹ β` of an entry in full canonical form, at two cost lists

The description of the least pair gives each entry of a canonical factor `L` by its full canonical
form `(α, M, β)` at the costs `a`. The series is `α (I - ∑_ℓ M_ℓ [ℓ])⁻¹ β`. Read in `𝔻((π))` with
the letters `π^{a_i} U_i`, this is a system affine in the signed letters with `dim` unknowns, square
`I - ∑_ℓ M_ℓ [ℓ]`, constant input `β` and constant output `α` (`canonSysSq`, `canonSysIn`,
`canonSysOut`).

* `exists_sysOut_canon`: the system is invertible at the costs `a`, and the inclusion of its
  output in `𝕜((F))((π))` is the regrading of the series, i.e. the output is `φ_a` of the entry;
* `IsSysOutAt.exists_at`: a system invertible at one cost list has an output at every cost
  list.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

variable {k : Type} [Field k] {r : ℕ}

/-- The square `I - ∑_ℓ M_ℓ [ℓ]` of `α (I - ∑_ℓ M_ℓ [ℓ])⁻¹ β`, as a family affine in the signed
letters. -/
def canonSysSq (D : CanonData (Fin r × Bool) k) :
    Option (Fin r × Bool) → Matrix (Fin D.dim) (Fin D.dim) k
  | none => 1
  | some ℓ => -D.rep.trans ℓ

/-- The constant input `β` of `α (I - ∑_ℓ M_ℓ [ℓ])⁻¹ β`. -/
def canonSysIn (D : CanonData (Fin r × Bool) k) :
    Option (Fin r × Bool) → Matrix (Fin D.dim) (Fin 1) k :=
  cstFam (Matrix.of fun t _ => D.rep.term t)

/-- The constant output `α` of `α (I - ∑_ℓ M_ℓ [ℓ])⁻¹ β`. -/
def canonSysOut (D : CanonData (Fin r × Bool) k) :
    Option (Fin r × Bool) → Matrix (Fin 1) (Fin D.dim) k :=
  cstFam (Matrix.of fun _ t => D.rep.start t)

/-- The inclusion `𝔻((π)) → 𝕜((F))((π))` is injective. -/
theorem inclL_injective : Function.Injective (inclL (k := k) (r := r)) := fun _ _ h =>
  laur_ext fun j => Subtype.ext (congrArg (fun z => coeffL z j) h :)

variable {a : Fin r → ℤ}

/-- The signed letters of the series field are the letters `[ℓ]`. -/
theorem sgnLetter_seriesU (ℓ : Fin r × Bool) :
    sgnLetter (SeriesField.U (k := k) a) ℓ = MNSeries.of (wordElt a [ℓ]) := by
  obtain ⟨i, _ | _⟩ := ℓ
  · exact (letterVal_false (a := a) i).symm
  · exact (letterVal_true (a := a) i).symm

/-- Over `𝕜((F))` at the costs `a`, the family `canonSysSq D` gives `I - ∑_ℓ M_ℓ [ℓ]`. -/
theorem sgnPencil_canonSysSq (D : CanonData (Fin r × Bool) k) :
    sgnPencil (algebraMap k (SeriesField k (Fin r) a)) (SeriesField.U a) (canonSysSq D) =
      1 - (LinRep.ofData D.rep.start D.rep.trans D.rep.term).letterMat a := by
  ext x y
  have hs : ∀ ℓ, algebraMap k (SeriesField k (Fin r) a) (D.rep.trans ℓ x y) *
      sgnLetter (SeriesField.U a) ℓ =
        MNSeries.of (wordElt a [ℓ]) * MNSeries.C (D.rep.trans ℓ x y) :=
    fun ℓ => by rw [Algebra.commutes, sgnLetter_seriesU]; rfl
  simp only [sgnPencil, canonSysSq, Matrix.sub_apply, LinRep.letterMat, LinRep.ofData,
    Matrix.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, hs, ← sub_eq_add_neg]
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The entry `u Z v` as a double sum. -/
private theorem uZv_alg_sum {n : ℕ} (u v : Fin n → k)
    (Z : Matrix (Fin n) (Fin n) (SeriesField k (Fin r) a)) :
    LinRep.uZv u v Z = ∑ t, algebraMap k _ (u t) * ∑ t', Z t t' * algebraMap k _ (v t') := by
  simp only [LinRep.uZv, LinRep.rowS, LinRep.colS, Matrix.mul_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **The system read at the costs `a`**: for a series in full canonical form `D` at the costs
`a`, the system `(canonSysSq D, canonSysIn D, canonSysOut D)` with `dim` unknowns is invertible in
`𝔻((π))`, and its output `y` has inclusion the regrading of the series (`y = φ_a(f)`). -/
theorem exists_sysOut_canon [DecidableEq k] {D : CanonData (Fin r × Bool) k}
    {x : SeriesField k (Fin r) a} (h : IsCanonOf a D x) :
    ∃ y : Laur (SkewD k r), IsSysOutAt a (canonSysSq D) (canonSysIn D) (canonSysOut D) y ∧
      inclL y = regrade a x := by
  obtain ⟨-, Z, -, hZ1, hZ2, hx⟩ := tight_mem a x h
  set T := 1 - (LinRep.ofData D.rep.start D.rep.trans D.rep.term).letterMat a with hT
  have hmap : (sgnAt a (canonSysSq D)).map inclL = T.map (regrade a) := by
    rw [sgnAt, inclL_sgnPencil, sgnPencil_canonSysSq]
  have hinv : T.map (regrade a) * Z.map (regrade a) = 1 := by
    rw [← Matrix.map_mul, hZ2, Matrix.map_one _ (map_zero _) (map_one _)]
  have hinv' : Z.map (regrade a) * T.map (regrade a) = 1 := by
    rw [← Matrix.map_mul, hZ1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hU : IsUnit (sgnAt a (canonSysSq D)) := by
    rw [← SkewFields.isUnit_map_iff inclL, hmap]
    exact ⟨⟨_, _, hinv, hinv'⟩, rfl⟩
  obtain ⟨u, hu⟩ := hU
  set v := (↑u⁻¹ : Matrix (Fin D.dim) (Fin D.dim) (Laur (SkewD k r))) *ᵥ
    fun t => sgnAt a (canonSysIn D) t 0 with hv
  refine ⟨∑ t, sgnAt a (canonSysOut D) 0 t * v t, ⟨⟨u, hu⟩, v, ?_, rfl⟩, ?_⟩
  · rw [← hu, hv, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hui : (↑u⁻¹ : Matrix (Fin D.dim) (Fin D.dim) (Laur (SkewD k r))).map inclL =
      Z.map (regrade a) := by
    have h1 : (↑u : Matrix (Fin D.dim) (Fin D.dim) (Laur (SkewD k r))).map inclL *
        (↑u⁻¹ : Matrix (Fin D.dim) (Fin D.dim) (Laur (SkewD k r))).map inclL = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    calc (↑u⁻¹ : Matrix (Fin D.dim) (Fin D.dim) (Laur (SkewD k r))).map inclL =
          (Z.map (regrade a) * T.map (regrade a)) *
            (↑u⁻¹ : Matrix (Fin D.dim) (Fin D.dim) (Laur (SkewD k r))).map inclL := by
          rw [hinv', Matrix.one_mul]
      _ = Z.map (regrade a) := by rw [Matrix.mul_assoc, ← hmap, ← hu, h1, Matrix.mul_one]
  have hc : ∀ c : k, inclL (constL k r c) = regrade a (algebraMap k _ c) := fun c =>
    RingHom.congr_fun (inclL_comp_constL a) c
  have hZ : ∀ t t', inclL ((↑u⁻¹ : Matrix (Fin D.dim) (Fin D.dim) (Laur (SkewD k r))) t t') =
      regrade a (Z t t') := fun t t' => congrFun (congrFun hui t) t'
  rw [hx, uZv_alg_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hv, canonSysIn, canonSysOut, sgnAt_cstFam, Matrix.map_apply, Matrix.of_apply,
    mulVec, dotProduct, map_mul, map_sum, hc, hZ]

/-- **A system invertible at one cost list has an output at every cost list**. -/
theorem IsSysOutAt.exists_at {n : Type} [Fintype n] [DecidableEq n]
    {Q : Option (Fin r × Bool) → Matrix n n k} {B : Option (Fin r × Bool) → Matrix n (Fin 1) k}
    {C : Option (Fin r × Bool) → Matrix (Fin 1) n k} {y : Laur (SkewD k r)}
    (h : IsSysOutAt a Q B C y) (a' : Fin r → ℤ) : ∃ y', IsSysOutAt a' Q B C y' := by
  obtain ⟨u, hu⟩ := (isUnit_sgnPencilL_iff a a' Q).1 h.1
  exact ⟨_, ⟨u, hu⟩, (↑u⁻¹ : Matrix n n (Laur (SkewD k r))) *ᵥ fun t => sgnAt a' B t 0,
    by rw [mulVec_mulVec, show sgnAt a' Q = ↑u from hu.symm, Units.mul_inv, one_mulVec], rfl⟩

end Counting

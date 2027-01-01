module

public import SchubertCounting.Paper.CountingResidueNormalizedFunctor
public import SchubertCounting.Paper.CountingSchubertTransverseIncidence

/-! # Lifting normalized equations to chart incidence over a ring -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {R k K S : Type*} [CommRing R] [Field k] [Field K] [Infinite K] [CommRing S]
  [Algebra k K] [Algebra R K] [Algebra K S] [Algebra k S] [Algebra R S]
  [IsScalarTower k K S] [IsScalarTower R K S]

local notation "σ" => Fin (numParams a a' z)

/-- Over a fraction-field algebra, the normalized equations with unit anchor determinant
reconstruct the original pair incidence with its upper Borel factor. -/
theorem normalized_label_pair_over (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (r : σ → K) (E : σ → MvPolynomial σ R)
    (hD : aeval r (anchorDetOver a a' z k L) ≠ 0)
    (hEval : ∀ (i : σ) (x : σ → K),
      let p := L.nonAnchorAt hL.card_nonAnchor i
      let D := anchorDetOver a a' z k L
      let q j := r j * x j
      aeval x (E i) = (aeval q D - ∑ j : AllowedPos z,
        (T (anchorRows z L j).row (anchorRows z L j).col / T p.row p.col) *
          aeval q (cramerNumOver a a' z k L p j)) / aeval r D)
    (x : σ → S) (hZero : ∀ i, aeval x (E i) = 0)
    (hDelta : IsUnit (aeval (fun j => algebraMap K S (r j) * x j) (anchorDetOver a a' z k L))) :
    let q := fun j => algebraMap K S (r j) * x j
    ∃ b : Matrix (Fin n) (Fin n) S, InUpperBorel b ∧
      T.map (algebraMap K S) * chartMatrix a' z (yPart (paramCount a z) q) =
        chartMatrix a z (xPart (paramCount a z) q) * b := by
  classical
  let D := anchorDetOver a a' z k L
  let q (j : σ) := algebraMap K S (r j) * x j
  let J := anchorRows z L
  let M := paramMatrix a a' z q
  let B := M.submatrix J id
  let G (e : LowerPos n) := algebraMap K S (T e.row e.col)
  have hB : aeval q D = B.det := aeval_anchorDetOver L q
  have hCramer (e : LowerPos n) (he : e ∉ Set.range J) :
      B.det * G e = ((M * B.adjugate) *ᵥ (G ∘ J)) e := by
    obtain ⟨i, hi⟩ := L.exists_nonAnchorAt hL.card_nonAnchor (e := e) (by
      intro h
      exact he ⟨labelCol hL e, (anchorRows_labelCol hL e).trans h⟩)
    let N := cramerNumOver a a' z k L e
    let c (j : AllowedPos z) := T (J j).row (J j).col / T e.row e.col
    have hE (y : σ → K) : aeval y (E i) =
        (aeval (fun j => r j * y j) D - ∑ j, c j * aeval (fun j => r j * y j) (N j)) /
          aeval r D := by
      have h := hEval i y
      dsimp only at h
      simpa only [hi] using h
    have hEq := aeval_normalized_cramer_over r D N c (E i) hD hE x
    rw [hZero i, zero_mul] at hEq
    have hClear := congrArg (fun y : S => y * G e) (sub_eq_zero.mp hEq.symm)
    rw [Finset.sum_mul] at hClear
    rw [← hB]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    refine hClear.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_right_comm, show algebraMap K S (c j) * G e = G (J j) by
      change _ * algebraMap K S (T e.row e.col) = _
      rw [← map_mul]
      exact congrArg (algebraMap K S) (div_mul_cancel₀ _ (hTn e))]
    rw [aeval_cramerNumOver, mul_comm]
  obtain ⟨s, hs, -⟩ := (cramerGraph_ring_iff M J G (hB ▸ hDelta)).mpr hCramer
  exact chart_pair_of_param_rows hz hz' (fun i j hij => by simp [hT i j hij])
    (fun j => (isUnit_iff_ne_zero.mpr (hTn (LowerPos.mk j j le_rfl))).map (algebraMap K S))
    (congrFun hs)

end Counting

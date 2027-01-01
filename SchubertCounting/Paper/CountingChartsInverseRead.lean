module

public import SchubertCounting.Paper.CountingChartsInverseRecord

/-!
# Reading the parameters level by level (recovery of the chart parameters)

The two kinds of observation data in the induction on insertions of the recovery of the chart
parameters:

* the parameters of the shorter product are read with the data `liftObs` after the last
  insertion (`levelProduct_lift_reads`);
* the parameters of the last insertion are read at the records (`levelProduct_record_reads`).

Both are the two cases of the proof of `levelProduct_recover`, stated for explicit data so that
the same data serve the converse. We also collect the facts on lower and upper
unitriangular matrices used in the converse.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **Readable data.** The prefix squares of both observation data and the first observation
are invertible at `g`. -/
def IsReadable (O : ObsData n × ObsData n) (g : Matrix (Fin n) (Fin n) Q) : Prop :=
  IsUnit (prefixSquare g O.1.l O.1.hl O.1.R) ∧ IsUnit (prefixSquare g O.2.l O.2.hl O.2.R) ∧
    IsUnit (observation O.1 g)

/-- **The parameter is read** at `g` from the data `O`: `q_j = O₁⁻¹ O₂`. -/
def ReadsParam (O : ObsData n × ObsData n) (g : Matrix (Fin n) (Fin n) Q) (x : Q) : Prop :=
  IsReadable O g ∧ x = Ring.inverse (observation O.1 g) * observation O.2 g

/-- A permutation fixing the positions above `l` gives a matrix fixing them. -/
theorem fixesOutside_permBlock {l : ℕ} {y : Equiv.Perm (Fin n)}
    (hy : ∀ x : Fin n, l < x.val → y x = x) :
    FixesOutside l (permBlock y : Matrix (Fin n) (Fin n) Q) := by
  intro r c h
  rw [permBlock_apply, Matrix.one_apply]
  rcases h with h | h
  · have hiff : r = y c ↔ r = c :=
      ⟨fun e => y.injective ((hy r h).trans e), fun e => by rw [← e, hy r h]⟩
    exact if_congr hiff rfl rfl
  · rw [hy c h]

/-- A lower unitriangular matrix has a lower unitriangular two-sided inverse. -/
theorem IsLowerUni.exists_lowerUni_inv {X : Matrix (Fin n) (Fin n) Q} (hX : IsLowerUni X) :
    ∃ Y : Matrix (Fin n) (Fin n) Q, IsLowerUni Y ∧ Y * X = 1 ∧ X * Y = 1 := by
  set P : Matrix (Fin n) (Fin n) Q := permBlock Fin.revPerm
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have hB : InUpperBorel (P * X * P) := by
    refine ⟨fun r c hcr => ?_, fun k => ?_⟩
    · rw [permBlock_mul_mul_permBlock_apply]
      exact hX.1 _ _ (by simpa [Fin.rev_lt_rev] using hcr)
    · rw [permBlock_mul_mul_permBlock_apply]; simp [hX.2]
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := hB.exists_inv
  have hY : ∀ r c : Fin n, r < c → (P * Z * P) r c = 0 := fun r c hrc => by
    rw [permBlock_mul_mul_permBlock_apply]
    exact hZ.1 _ _ (by simpa [Fin.rev_lt_rev] using hrc)
  have h1 : P * Z * P * X = 1 := by
    calc P * Z * P * X = P * (Z * (P * X * P)) * P := by
          simp only [Matrix.mul_assoc]
          rw [hPP, Matrix.mul_one]
      _ = 1 := by rw [hZ1, Matrix.mul_one, hPP]
  have h2 : X * (P * Z * P) = 1 := by
    calc X * (P * Z * P) = P * ((P * X * P) * Z) * P := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P P, hPP, Matrix.one_mul]
      _ = 1 := by rw [hZ2, Matrix.mul_one, hPP]
  refine ⟨P * Z * P, ⟨hY, fun k => ?_⟩, h1, h2⟩
  have := congrFun (congrFun h1 k) k
  rw [Matrix.mul_apply, Finset.sum_eq_single k, hX.2, mul_one, Matrix.one_apply_eq] at this
  · exact this
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with h | h
    · rw [hX.1 m k h, mul_zero]
    · rw [hY k m h, zero_mul]
  · simp

/-- If `P_e b = N P_e` with `N` lower unitriangular and `b` upper, then `b` is upper
unitriangular. -/
theorem isUpperUni_of_permBlock_mul_eq {e : Equiv.Perm (Fin n)} {b N : Matrix (Fin n) (Fin n) Q}
    (hb : IsUpper b) (hN : IsLowerUni N) (h : permBlock e * b = N * permBlock e) :
    IsUpperUni b :=
  ⟨hb, fun k => by rw [entry_of_permBlock_mul_eq h, hN.2]⟩

/-- The identity is upper unitriangular. -/
theorem isUpperUni_one : IsUpperUni (1 : Matrix (Fin n) (Fin n) Q) :=
  ⟨fun _ _ h => Matrix.one_apply_ne h.ne', fun k => Matrix.one_apply_eq k⟩

/-- **The parameters of the shorter product** are read after the insertion of `m` with the data
`liftObs` (recovery of the chart parameters, the inductive case). -/
theorem levelProduct_lift_reads (a z : Equiv.Perm (Fin n)) (m : ℕ) (hmn : m + 1 < n)
    (O : ObsData n × ObsData n) (h1 : O.1.l ≤ m + 1) (h2 : O.2.l ≤ m + 1) (q : ℕ → Q)
    (hq : ∀ i, IsUnit (q i)) (x : Q) (hO : ReadsParam O (levelProduct a z (m + 1) q) x) :
    ReadsParam (liftObs ⟨m + 1, hmn⟩ (m + 1 - (m + 1 - insertPos a ⟨m + 1, hmn⟩)) O.1,
      liftObs ⟨m + 1, hmn⟩ (m + 1 - (m + 1 - insertPos a ⟨m + 1, hmn⟩)) O.2)
      (levelProduct a z (m + 1 + 1) q) x := by
  set c := m + 1 - insertPos a ⟨m + 1, hmn⟩
  set csb := (backwardScan (insertionBlock a ⟨m + 1, hmn⟩) (levelState a z (m + 1 + 1))).2
  have hlenb : csb.length = c := by
    rw [length_backwardScan]
    exact length_descBlock _ _ _
  obtain ⟨⟨s1, s2, u1⟩, e⟩ := hO
  have hG : FixesOutside m (levelProduct a z (m + 1) q) :=
    fixesOutside_factorProd _ _ _
      (fun i hi => by have := lt_of_mem_insertionWordUpTo hi; omega) q
  have hq' : ∀ i, IsUnit ((fun j => q (j + (levelChoices a z (m + 1)).count false)) i) :=
    fun i => hq _
  obtain ⟨t1, e1⟩ := observation_liftObs (levelProduct a z (m + 1) q) m hmn hG c
    (Nat.sub_le _ _) csb hlenb _ hq' O.1 h1 s1
  obtain ⟨t2, e2⟩ := observation_liftObs (levelProduct a z (m + 1) q) m hmn hG c
    (Nat.sub_le _ _) csb hlenb _ hq' O.2 h2 s2
  have e1' : observation (liftObs ⟨m + 1, hmn⟩ (m + 1 - c) O.1)
      (levelProduct a z (m + 1 + 1) q) = observation O.1 (levelProduct a z (m + 1) q) := by
    rw [levelProduct_succ a z (m + 1) hmn q]; exact e1
  have e2' : observation (liftObs ⟨m + 1, hmn⟩ (m + 1 - c) O.2)
      (levelProduct a z (m + 1 + 1) q) = observation O.2 (levelProduct a z (m + 1) q) := by
    rw [levelProduct_succ a z (m + 1) hmn q]; exact e2
  refine ⟨⟨?_, ?_, e1' ▸ u1⟩, ?_⟩
  · rw [levelProduct_succ a z (m + 1) hmn q]; exact t1
  · rw [levelProduct_succ a z (m + 1) hmn q]; exact t2
  · change x = Ring.inverse (observation (liftObs ⟨m + 1, hmn⟩ (m + 1 - c) O.1) _) *
      observation (liftObs ⟨m + 1, hmn⟩ (m + 1 - c) O.2) _
    rw [e1', e2']; exact e

/-- **The parameters of the last insertion** are read at the records: the omission `d` with the
next record `e` (recovery of the chart parameters, the last insertion). -/
theorem levelProduct_record_reads {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (m : ℕ) (hmn : m < n) (d e : ℕ)
    (hd : d < (backwardScan (insertionBlock a ⟨m, hmn⟩) (levelState a z (m + 1))).2.length)
    (hdf : (backwardScan (insertionBlock a ⟨m, hmn⟩) (levelState a z (m + 1))).2[d] = false)
    (hec : e ≤ (backwardScan (insertionBlock a ⟨m, hmn⟩) (levelState a z (m + 1))).2.length)
    (hrec : e = (backwardScan (insertionBlock a ⟨m, hmn⟩) (levelState a z (m + 1))).2.length ∨
      ∃ he : e < (backwardScan (insertionBlock a ⟨m, hmn⟩) (levelState a z (m + 1))).2.length,
        (backwardScan (insertionBlock a ⟨m, hmn⟩) (levelState a z (m + 1))).2[e] = false)
    (hlam : ∀ q : ℕ → Q,
      prodOmit ((backwardScan (insertionBlock a ⟨m, hmn⟩) (levelState a z (m + 1))).2.take e) q =
      prodOmit ((backwardScan (insertionBlock a ⟨m, hmn⟩) (levelState a z (m + 1))).2.take
        (d + 1)) q)
    (q : ℕ → Q) (hq : ∀ i, IsUnit (q i)) :
    ReadsParam (recordObs m hmn (levelState a z (m + 1)) d,
      recordObs m hmn (levelState a z (m + 1)) e) (levelProduct a z (m + 1) q)
      (q ((levelChoices a z m).count false + ((backwardScan (insertionBlock a ⟨m, hmn⟩)
        (levelState a z (m + 1))).2.take d).count false)) := by
  have hm : m + 1 ≤ n := hmn
  set y := levelState a z (m + 1)
  set c := m - insertPos a ⟨m, hmn⟩
  set csb := (backwardScan (insertionBlock a ⟨m, hmn⟩) y).2
  have hlenb : csb.length = c := by
    rw [length_backwardScan]
    exact length_descBlock _ _ _
  have hdc : d < c := hlenb ▸ hd
  have hm0 : 0 < m := by have := insertPos_le a ⟨m, hmn⟩; simp at this; omega
  have hy : (backwardScan (insertionWordUpTo a m ++ insertionBlock a ⟨m, hmn⟩) y).1 = 1 := by
    rw [← insertionWordUpTo_succ a m hmn]
    exact levelState_scan_eq_one hz (m + 1) hm
  have hw : ∀ i ∈ insertionWordUpTo a m, i.val + 1 < (⟨m, hmn⟩ : Fin n).val :=
    fun i hi => lt_of_mem_insertionWordUpTo hi
  have hst : (backwardScan (descBlock ⟨m, hmn⟩ c (Nat.sub_le _ _)) y).1 = levelState a z m :=
    (levelState_eq a z m hmn).symm
  have hLP : levelProduct a z (m + 1) q =
      factorProd (insertionWordUpTo a m ++ insertionBlock a ⟨m, hmn⟩)
        (backwardScan (insertionWordUpTo a m ++ insertionBlock a ⟨m, hmn⟩) y).2 q := by
    rw [levelProduct, levelChoices, insertionWordUpTo_succ a m hmn]
  have k1 := solveCols_level (insertionWordUpTo a m) ⟨m, hmn⟩ c (Nat.sub_le _ _) hm0 hw y
    hy q d hdc.le (Or.inr ⟨hd, hdf⟩)
  have k2 := solveCols_level (insertionWordUpTo a m) ⟨m, hmn⟩ c (Nat.sub_le _ _) hm0 hw y
    hy q e (hec.trans hlenb.le) (hrec.imp (fun h => h.trans hlenb) id)
  change _ = prodOmit (csb.take d) _ at k1
  change _ = prodOmit (csb.take e) _ at k2
  rw [hst] at k1 k2
  have o1 : observation (recordObs m hmn y d) (levelProduct a z (m + 1) q) =
      prodOmit (csb.take d) fun j => q (j + (levelChoices a z m).count false) := by
    rw [hLP]; exact k1
  have o2 : observation (recordObs m hmn y e) (levelProduct a z (m + 1) q) =
      prodOmit (csb.take e) fun j => q (j + (levelChoices a z m).count false) := by
    rw [hLP]; exact k2
  have hu : IsUnit (prodOmit (csb.take d) fun j => q (j + (levelChoices a z m).count false)) :=
    isUnit_prodOmit _ fun i => hq _
  refine ⟨⟨?_, ?_, o1 ▸ hu⟩, ?_⟩
  · change IsUnit (prefixSquare _ (m - d + 1) _ (y ∘ Fin.castLE _))
    rw [hLP]
    exact isUnit_prefixSquare_scan _ y hy q _ _
  · change IsUnit (prefixSquare _ (m - e + 1) _ (y ∘ Fin.castLE _))
    rw [hLP]
    exact isUnit_prefixSquare_scan _ y hy q _ _
  · change _ = Ring.inverse (observation (recordObs m hmn y d) _) *
      observation (recordObs m hmn y e) _
    rw [o1, o2, hlam, prodOmit_take_succ csb _ d hd, Ring.inverse_mul_cancel_left _ _ hu]
    have hdf' : csb[d] = false := hdf
    simp only [hdf', Bool.false_eq_true, ite_false]
    rw [Nat.add_comm]

end Counting

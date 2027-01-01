module

public import SchubertCounting.Paper.CountingChartsInverseOnto

/-!
# The induction on insertions, both directions (recovery of the chart parameters)

For every level `m` there are observation data `O j`, one pair for each parameter of the
product of the letters inserted before `m`, such that (`levelProduct_reads`):

* every parameter of the shorter product is read by its data;
* conversely, every lower representative `X P_y`, `y` the state at level `m`, in the upper orbit
  of the word inserted before `m` and readable with all the data, is a value of the shorter
  product times an upper unitriangular matrix.

The data are the records of the last insertion, and the data
of the shorter product read with the last row adjoined (`liftObs`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- At level `0` nothing is inserted. -/
theorem insertionWordUpTo_zero (a : Equiv.Perm (Fin n)) : insertionWordUpTo a 0 = [] := by
  simp [insertionWordUpTo]

/-- At level `0` the state is the identity. -/
theorem levelState_zero {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) : levelState a z 0 = 1 := by
  have := levelState_scan_eq_one hz 0 (Nat.zero_le _)
  rwa [insertionWordUpTo_zero] at this

/-- A lower unitriangular matrix that is the identity outside the position `0` is the
identity. -/
theorem eq_one_of_fixesOutside_zero {X : Matrix (Fin n) (Fin n) Q} (hX : IsLowerUni X)
    (h : FixesOutside 0 X) : X = 1 := by
  ext r c
  by_cases hr : 0 < r.val
  · exact h r c (Or.inl hr)
  by_cases hc : 0 < c.val
  · exact h r c (Or.inr hc)
  have : r = c := Fin.ext (by omega)
  subst this
  rw [hX.2, Matrix.one_apply_eq]

/-- **The induction on insertions** (recovery of the chart parameters). At every level `m` there are
data `O j`, one pair for each parameter of the shorter product, with prefix lengths at most `m`,
that read every parameter of the shorter product, and such that every lower representative of the
level in the upper orbit, readable with all the data, is a value of the shorter product. -/
theorem levelProduct_reads {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (m : ℕ) (hm : m ≤ n) :
    ∃ O : Fin ((levelChoices a z m).count false) → ObsData n × ObsData n,
      (∀ j, (O j).1.l ≤ m ∧ (O j).2.l ≤ m) ∧
      (∀ q : ℕ → Q, (∀ i, IsUnit (q i)) → ∀ j, ReadsParam (O j) (levelProduct a z m q) (q j)) ∧
      ∀ X : Matrix (Fin n) (Fin n) Q, IsLowerUni X → FixesOutside (m - 1) X →
        InUpperOrbit (wordPerm (insertionWordUpTo a m)) (X * permBlock (levelState a z m)) →
        (∀ j, IsReadable (O j) (X * permBlock (levelState a z m))) →
        ∃ (q : ℕ → Q) (b : Matrix (Fin n) (Fin n) Q), (∀ i, IsUnit (q i)) ∧ IsUpperUni b ∧
          X * permBlock (levelState a z m) = levelProduct a z m q * b := by
  induction m with
  | zero =>
    have hK : (levelChoices a z 0).count false = 0 := by
      simp [levelChoices, insertionWordUpTo, backwardScan]
    refine ⟨fun j => absurd j.isLt (by omega),
      fun j => absurd j.isLt (by omega),
      fun q _ j => absurd j.isLt (by omega),
      fun X hX hX0 _ _ => ⟨fun _ => 1, 1, fun _ => isUnit_one, isUpperUni_one, ?_⟩⟩
    rw [eq_one_of_fixesOutside_zero hX hX0, levelState_zero hz, permBlock_one, levelProduct,
      insertionWordUpTo_zero]
    simp [factorProd]
  | succ m ih =>
    have hmn : m < n := hm
    set K := (levelChoices a z m).count false with hK_def
    set y := levelState a z (m + 1) with hy_def
    set csb := (backwardScan (insertionBlock a ⟨m, hmn⟩) y).2 with hcsb_def
    obtain ⟨P, hPl, hA, hB⟩ := ih hmn.le
    have hcount : (levelChoices a z (m + 1)).count false = K + csb.count false := by
      rw [levelChoices_succ a z m hmn, List.count_append]
    have hex : ∀ k : Fin (csb.count false), ∃ d, ∃ hd : d < csb.length, csb[d] = false ∧
        (csb.take d).count false = k.val ∧ ∃ e, e ≤ csb.length ∧
          (e = csb.length ∨ ∃ he : e < csb.length, csb[e] = false) ∧
          ∀ q : ℕ → Q, prodOmit (csb.take e) q = prodOmit (csb.take (d + 1)) q := by
      intro k
      obtain ⟨d, hd, hdf, hdk⟩ := exists_index_of_count csb k k.isLt
      obtain ⟨e, -, hec, hrec, hlam⟩ :=
        exists_next_record (Q := Q) csb (csb.length - d - 1) d (by omega)
      exact ⟨d, hd, hdf, hdk, e, hec, hrec, hlam⟩
    choose dd hdd hddf hddk ee hee hrec hlam using hex
    have hlt : ∀ j : Fin ((levelChoices a z (m + 1)).count false), ¬ j.val < K →
        j.val - K < csb.count false := fun j _ => by have := j.isLt; omega
    obtain ⟨O', hO'1, hO'2⟩ : ∃ O' : Fin ((levelChoices a z (m + 1)).count false) →
        ObsData n × ObsData n,
        (∀ (j : Fin ((levelChoices a z (m + 1)).count false)) (h : j.val < K), O' j =
          (liftObs ⟨m, hmn⟩ (m - (m - insertPos a ⟨m, hmn⟩)) (P ⟨j, h⟩).1,
            liftObs ⟨m, hmn⟩ (m - (m - insertPos a ⟨m, hmn⟩)) (P ⟨j, h⟩).2)) ∧
        (∀ (j : Fin ((levelChoices a z (m + 1)).count false)) (h : ¬ j.val < K),
          O' j = (recordObs m hmn y (dd ⟨j.val - K, hlt j h⟩),
            recordObs m hmn y (ee ⟨j.val - K, hlt j h⟩))) :=
      ⟨fun j => if h : j.val < K then
          (liftObs ⟨m, hmn⟩ (m - (m - insertPos a ⟨m, hmn⟩)) (P ⟨j, h⟩).1,
            liftObs ⟨m, hmn⟩ (m - (m - insertPos a ⟨m, hmn⟩)) (P ⟨j, h⟩).2)
        else (recordObs m hmn y (dd ⟨j.val - K, hlt j h⟩),
          recordObs m hmn y (ee ⟨j.val - K, hlt j h⟩)),
        fun j h => by simp [h], fun j h => by simp [h]⟩
    refine ⟨O', fun j => ?_, fun q hq j => ?_, fun X hX hXm hup hread => ?_⟩
    · by_cases h : j.val < K
      · rw [hO'1 j h]
        have := hPl ⟨j, h⟩
        exact ⟨(liftObs_l_le _ _ _).trans (by omega), (liftObs_l_le _ _ _).trans (by omega)⟩
      · rw [hO'2 j h]
        exact ⟨by simp only [recordObs]; omega, by simp only [recordObs]; omega⟩
    · by_cases h : j.val < K
      · rw [hO'1 j h]
        have hm0 : 0 < m := by
          by_contra h0
          have : m = 0 := by omega
          subst this
          simp [hK_def, levelChoices, insertionWordUpTo, backwardScan] at h
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        exact levelProduct_lift_reads a z m' hmn (P ⟨j, h⟩) (hPl _).1 (hPl _).2 q hq _
          (hA q hq ⟨j, h⟩)
      · rw [hO'2 j h]
        have := levelProduct_record_reads hz m hmn (dd ⟨j.val - K, hlt j h⟩)
          (ee ⟨j.val - K, hlt j h⟩) (hdd _) (hddf _) (hee _) (hrec _) (hlam _) q hq
        have e : K + (csb.take (dd ⟨j.val - K, hlt j h⟩)).count false = j.val := by
          rw [hddk]; simp only; omega
        rwa [e] at this
    · refine exists_levelProduct_succ hz m hmn P hPl hB X hX hXm hup (fun j => ?_)
        (fun d hd hdf => ?_)
      · have := hread ⟨j.val, by omega⟩
        rwa [hO'1 _ j.isLt] at this
      · set k : ℕ := (csb.take d).count false
        have hk : k < csb.count false := count_take_lt_count hd hdf
        have hj : ¬ (⟨K + k, by omega⟩ :
            Fin ((levelChoices a z (m + 1)).count false)).val < K := by simp
        have := (hread ⟨K + k, by omega⟩).2.2
        rw [hO'2 _ hj] at this
        have hk' : (⟨(⟨K + k, by omega⟩ :
            Fin ((levelChoices a z (m + 1)).count false)).val - K, hlt _ hj⟩ :
              Fin (csb.count false)) = ⟨k, hk⟩ := Fin.ext (by simp)
        have hd' : dd ⟨k, hk⟩ = d :=
          eq_of_count_take (hdd _) hd (hddf _) hdf (by rw [hddk])
        rw [hk', hd'] at this
        exact this

end Counting

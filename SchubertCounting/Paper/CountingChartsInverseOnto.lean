module

public import SchubertCounting.Paper.CountingChartsInverseRead

/-!
# One insertion of the converse (recovery of the chart parameters)

The inductive step of the converse of the parameter recovery. Let `X P_y` be a lower representative,
`y` the state after the insertion of `m`, lying in the upper orbit of the word inserted up to `m`.
If the records of the last insertion are read with invertible observations, the last insertion
splits off (`exists_block_factor`); the shorter flag is read with the data before the insertion
(`isReadable_of_liftObs`), so it is a value of the shorter product by induction, and the upper
factor moves through the last block (`upper_mul_factorProd_scan`). Hence `X P_y` is a value of the
product up to `m + 1` (`exists_levelProduct_succ`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **Readable data before an insertion.** If `g = G L b` with `L` the factors of the insertion
block of `m` and `b` upper unitriangular, and `g` is readable with the data `liftObs O`, then
`G` is readable with the data `O`. -/
theorem isReadable_of_liftObs (G : Matrix (Fin n) (Fin n) Q) (m : ℕ) (hmn : m < n) (hm0 : 0 < m)
    (hG : FixesOutside (m - 1) G) (c : ℕ) (hc : c ≤ m) (cs : List Bool) (hlen : cs.length = c)
    (q : ℕ → Q) (hq : ∀ j, IsUnit (q j)) {b g : Matrix (Fin n) (Fin n) Q} (hb : IsUpperUni b)
    (hg : g = G * factorProd (descBlock ⟨m, hmn⟩ c hc) cs q * b) (O : ObsData n × ObsData n)
    (h1 : O.1.l ≤ m) (h2 : O.2.l ≤ m)
    (hO : IsReadable (liftObs ⟨m, hmn⟩ (m - c) O.1, liftObs ⟨m, hmn⟩ (m - c) O.2) g) :
    IsReadable O G := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hG' : FixesOutside m G := by simpa using hG
  obtain ⟨b', hb', -, hbb'⟩ := hb.inUpperBorel.exists_inv
  have hGF : G * factorProd (descBlock ⟨m + 1, hmn⟩ c hc) cs q = g * b' := by
    rw [hg, Matrix.mul_assoc _ b, hbb', Matrix.mul_one]
  obtain ⟨s1, s2, u1⟩ := hO
  obtain ⟨s1', e1⟩ := prefixSolve_mul_upper hb' s1
  obtain ⟨s2', -⟩ := prefixSolve_mul_upper hb' s2
  rw [← hGF] at s1' s2' e1
  have t1 := isUnit_prefixSquare_of_liftObs G m hmn hG' c hc cs hlen q hq O.1 h1 s1'
  have t2 := isUnit_prefixSquare_of_liftObs G m hmn hG' c hc cs hlen q hq O.2 h2 s2'
  have o1 := (observation_liftObs G m hmn hG' c hc cs hlen q hq O.1 h1 t1).2
  refine ⟨t1, t2, ?_⟩
  rw [← o1, observation, e1]
  exact u1

/-- **The converse, one insertion.** Let `y` be the state after the insertion of `m` and `X`
lower unitriangular, the identity beyond `m`, with `X P_y` in the upper orbit of the word
inserted up to `m + 1`. Suppose the flags of the shorter level that are readable with the data
`O` are values of the shorter product, `X P_y` is readable with the lifted data, and the
observations at the records of the last insertion are invertible. Then `X P_y` is a value of the
product up to `m + 1` times an upper unitriangular matrix. -/
theorem exists_levelProduct_succ {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (m : ℕ) (hmn : m < n)
    (O : Fin ((levelChoices a z m).count false) → ObsData n × ObsData n)
    (hOl : ∀ j, (O j).1.l ≤ m ∧ (O j).2.l ≤ m)
    (hB : ∀ X : Matrix (Fin n) (Fin n) Q, IsLowerUni X → FixesOutside (m - 1) X →
      InUpperOrbit (wordPerm (insertionWordUpTo a m)) (X * permBlock (levelState a z m)) →
      (∀ j, IsReadable (O j) (X * permBlock (levelState a z m))) →
      ∃ (q : ℕ → Q) (b : Matrix (Fin n) (Fin n) Q), (∀ i, IsUnit (q i)) ∧ IsUpperUni b ∧
        X * permBlock (levelState a z m) = levelProduct a z m q * b)
    (X : Matrix (Fin n) (Fin n) Q) (hX : IsLowerUni X) (hXm : FixesOutside m X)
    (hup : InUpperOrbit (wordPerm (insertionWordUpTo a (m + 1)))
      (X * permBlock (levelState a z (m + 1))))
    (hold : ∀ j, IsReadable (liftObs ⟨m, hmn⟩ (m - (m - insertPos a ⟨m, hmn⟩)) (O j).1,
      liftObs ⟨m, hmn⟩ (m - (m - insertPos a ⟨m, hmn⟩)) (O j).2)
      (X * permBlock (levelState a z (m + 1))))
    (hrec : ∀ d (hd : d < (backwardScan (insertionBlock a ⟨m, hmn⟩)
        (levelState a z (m + 1))).2.length),
      (backwardScan (insertionBlock a ⟨m, hmn⟩) (levelState a z (m + 1))).2[d] = false →
        IsUnit (observation (recordObs m hmn (levelState a z (m + 1)) d)
          (X * permBlock (levelState a z (m + 1))))) :
    ∃ (q : ℕ → Q) (b : Matrix (Fin n) (Fin n) Q), (∀ i, IsUnit (q i)) ∧ IsUpperUni b ∧
      X * permBlock (levelState a z (m + 1)) = levelProduct a z (m + 1) q * b := by
  have hc : m - insertPos a ⟨m, hmn⟩ ≤ m := Nat.sub_le _ _
  generalize hcdef : m - insertPos a ⟨m, hmn⟩ = c at hc hold
  have hblock : insertionBlock a ⟨m, hmn⟩ = descBlock ⟨m, hmn⟩ c hc := by
    simp only [insertionBlock, hcdef]
  rw [hblock] at hrec
  have hlevel := levelProduct_succ a z m hmn (Q := Q)
  simp only [hblock] at hlevel
  have hst : (backwardScan (descBlock ⟨m, hmn⟩ c hc) (levelState a z (m + 1))).1 =
      levelState a z m := by rw [← hblock]; exact (levelState_eq a z m hmn).symm
  have hy : ∀ x : Fin n, m < x.val → levelState a z (m + 1) x = x :=
    fun x hx => levelState_apply_of_le hz (m + 1) hmn x hx
  have hym : levelState a z m ⟨m, hmn⟩ = ⟨m, hmn⟩ :=
    levelState_apply_of_le hz m hmn.le _ le_rfl
  rw [insertionWordUpTo_succ a m hmn, wordPerm_append, hblock] at hup
  generalize levelState a z (m + 1) = y at hup hold hrec hst hlevel hy
  set α := wordPerm (insertionWordUpTo a m) with hα_def
  have hα : ∀ x : Fin n, m ≤ x.val → α x = x := fun x hx =>
    wordPerm_insertionWordUpTo a m hmn.le x x (by simp [restrictPos]; omega)
  -- the row `m` of `X P_y`, from the upper orbit
  obtain ⟨b₁, b₂, hb₁, hb₂, hg⟩ := hup
  have hA : ∀ x : Fin n, (⟨m, hmn⟩ : Fin n) < x →
      (α * wordPerm (descBlock ⟨m, hmn⟩ c hc)) x = x := by
    intro x hx
    have hx' : m < x.val := hx
    rw [Equiv.Perm.mul_apply]
    have : wordPerm (descBlock ⟨m, hmn⟩ c hc) x = x :=
      Fin.ext (by rw [descBlock_prod_apply]; simp only; split_ifs <;> omega)
    rw [this, hα x hx'.le]
  have hAm : (α * wordPerm (descBlock ⟨m, hmn⟩ c hc)).symm ⟨m, hmn⟩ = ⟨m - c, by omega⟩ := by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply]
    have : wordPerm (descBlock ⟨m, hmn⟩ c hc) ⟨m - c, by omega⟩ = ⟨m, hmn⟩ :=
      Fin.ext (by rw [descBlock_prod_apply]; simp)
    rw [this, hα _ le_rfl]
  have hrow : ∀ t : Fin n, t.val ≤ m - c →
      X ⟨m, hmn⟩ (y t) = b₁ ⟨m, hmn⟩ ⟨m, hmn⟩ * b₂ ⟨m - c, by omega⟩ t := by
    intro t ht
    have := upperOrbit_row_apply hb₁.1 ⟨m, hmn⟩ t hA
      (fun x hx => hb₂.1 x t (by show t.val < x.val; have : m < x.val := hx; omega))
    rw [← hg, mul_permBlock_apply, hAm] at this
    exact this
  have hzero : ∀ t : Fin n, t.val < m - c → X ⟨m, hmn⟩ (y t) = 0 := fun t ht => by
    rw [hrow t ht.le, hb₂.1 _ _ (show t.val < m - c from ht), mul_zero]
  have hunit : IsUnit (X ⟨m, hmn⟩ (y ⟨m - c, by omega⟩)) := by
    rw [hrow _ le_rfl]; exact (hb₁.2 _).mul (hb₂.2 _)
  have hscan := scan_descBlock y c ⟨m, hmn⟩ hc
  have homit : ∀ (d : ℕ) (hd : d < (backwardScan (descBlock ⟨m, hmn⟩ c hc) y).2.length),
      (backwardScan (descBlock ⟨m, hmn⟩ c hc) y).2[d] = false →
        IsUnit (X ⟨m, hmn⟩ (y ⟨m - d, by
          have := length_backwardScan (descBlock ⟨m, hmn⟩ c hc) y
          rw [length_descBlock] at this; omega⟩)) := by
    intro d hd hdf
    have hdc : d < c := by
      have := length_backwardScan (descBlock ⟨m, hmn⟩ c hc) y
      rw [length_descBlock] at this; omega
    have hobs : observation (recordObs m hmn y d) (X * permBlock y) =
        X ⟨m, hmn⟩ (y ⟨m - d, by omega⟩) := by
      refine observation_lower hX y (m - d) (by omega) ⟨m, hmn⟩ fun t ht hlt => ?_
      by_cases h1 : t.val < m - c
      · exact hzero t h1
      · rcases lt_or_eq_of_le ht with h2 | h2
        · have := hscan.2.2.2 d hd hdf t (by simp only; omega) (by simp only; omega)
          exact absurd hlt (lt_asymm this)
        · have : t = ⟨m - d, by omega⟩ := Fin.ext h2
          rw [this] at hlt
          exact absurd hlt (lt_irrefl _)
    rw [← hobs]
    exact hrec d hd hdf
  have hup' : InUpperOrbit (α * wordPerm (descBlock ⟨m, hmn⟩ c hc)) (X * permBlock y) :=
    ⟨b₁, b₂, hb₁, hb₂, hg⟩
  obtain ⟨X', q, b, hX', hX'm, hq, hb, -, hup2, hfac⟩ :=
    exists_block_factor m hmn α hα c hc y X hy (by rw [hst]; exact hym) hX hXm hzero hunit
      homit hup'
  rw [hst] at hup2 hfac
  -- the shorter flag is readable with the data `O`
  have hread : ∀ j, IsReadable (O j) (X' * permBlock (levelState a z m)) := by
    intro j
    have hm0 : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      subst this
      have := j.isLt
      simp [levelChoices, insertionWordUpTo, backwardScan] at this
    have hP : FixesOutside (m - 1) (permBlock (levelState a z m) : Matrix (Fin n) (Fin n) Q) :=
      fixesOutside_permBlock fun x hx => levelState_apply_of_le hz m hmn.le x (by omega)
    exact isReadable_of_liftObs _ m hmn hm0 (hX'm.mul hP) c hc _
      (by rw [length_backwardScan, length_descBlock]) q hq hb hfac (O j) (hOl j).1 (hOl j).2
      (hold j)
  obtain ⟨q', b', hq', hb', hfac'⟩ := hB X' hX' hX'm hup2 hread
  -- the upper factor moves through the last block
  obtain ⟨X₀, hX₀, hL⟩ := factorProd_scan_eq (insertionWordUpTo a m) (levelState a z m)
    (levelState_scan_eq_one hz m hmn.le) q'
  have hL' : levelProduct a z m q' = X₀ * permBlock (levelState a z m) := hL
  obtain ⟨Y₀, hY₀, hY1, -⟩ := hX₀.exists_lowerUni_inv
  have hPb : permBlock (levelState a z m) * b' = (Y₀ * X') * permBlock (levelState a z m) := by
    have : Y₀ * (X' * permBlock (levelState a z m)) =
        Y₀ * (X₀ * permBlock (levelState a z m) * b') := by rw [hfac', hL']
    simp only [← Matrix.mul_assoc, hY1, Matrix.one_mul] at this
    exact this.symm
  obtain ⟨b'', N'', hb'', hN'', hPb'', hcomm⟩ := upper_mul_factorProd_scan
    (descBlock ⟨m, hmn⟩ c hc) y q b' (Y₀ * X') hb'.1 (hY₀.mul hX') (by rw [hst]; exact hPb)
  have hb''u := isUpperUni_of_permBlock_mul_eq hb'' hN'' hPb''
  set K := (levelChoices a z m).count false
  refine ⟨fun j => if j < K then q' j else q (j - K), b'' * b, fun i => ?_, hb''u.mul hb, ?_⟩
  · dsimp only; split_ifs; exacts [hq' i, hq _]
  · rw [hlevel]
    have h1 : levelProduct a z m (fun j => if j < K then q' j else q (j - K)) =
        levelProduct a z m q' :=
      factorProd_congr_count _ _ fun j hj => ite_eq_left_iff.2 fun h => absurd hj h
    have h2 : (fun j => (fun j => if j < K then q' j else q (j - K)) (j + K)) = q :=
      funext fun j => by simp
    rw [h1, h2, hfac, hfac', Matrix.mul_assoc _ b', hcomm]
    simp only [Matrix.mul_assoc]

end Counting

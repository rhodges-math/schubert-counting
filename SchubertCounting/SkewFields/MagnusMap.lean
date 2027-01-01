module

public import SchubertCounting.SkewFields.Magnus
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.Ring

/-! # Injectivity of the Magnus expansion

`SkewFields.magnus : FreeGroup ι →* ℤ⟨⟨ξ⟩⟩ˣ` sends `U_i` to `1 + ξ_i`. The run
argument proves injectivity: a nonidentity element is `U_{i_1}^{e_1} ⋯ U_{i_r}^{e_r}` with
consecutive indices different and every `e_j ≠ 0` (`SkewFields.exists_runs`); its expansion is
a product of `r` series in single variables, and its coefficient at `ξ_{i_1} ⋯ ξ_{i_r}` is
`∏ e_j ≠ 0`, since a monomial with `r` runs must take one run from each factor
(`SkewFields.NCSeries.coeff_prod_runs`).
-/

@[expose] public section

namespace SkewFields

open Finset

namespace NCSeries

variable {ι R : Type*} [Ring R]

/-- The coefficient of a product with a single-variable left factor at a word whose consecutive
letters differ: only the empty and one-letter prefixes contribute. -/
theorem coeff_mul_cons_of_singleVar {P Q : NCSeries ι R} {c : ι} (hP : IsSingleVar c P)
    {a : ι} {w : List ι} (hw : (a :: w).IsChain (· ≠ ·)) :
    (P * Q).coeff (a :: w) = P.coeff [] * Q.coeff (a :: w) + P.coeff [a] * Q.coeff w := by
  rw [coeff_mul, List.length_cons, sum_range_succ', sum_range_succ']
  have hz : ∑ i ∈ range w.length,
      P.coeff ((a :: w).take (i + 1 + 1)) * Q.coeff ((a :: w).drop (i + 1 + 1)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hi
      | cons b w' => exact ⟨b, w', rfl⟩
    have hab : a ≠ b := (List.isChain_cons_cons.mp hw).1
    have hP0 : P.coeff ((a :: b :: w').take (i + 1 + 1)) = 0 := by
      by_contra h
      have h1 := hP _ h a (by simp)
      have h2 := hP _ h b (by simp [List.take_succ_cons])
      exact hab (h1.trans h2.symm)
    rw [hP0, zero_mul]
  rw [hz, zero_add]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  exact add_comm _ _

/-- A product of `s` single-variable series vanishes at every word with more than `s` runs. -/
theorem coeff_prod_eq_zero_of_length_lt (L : List (ι × NCSeries ι R))
    (hL : ∀ p ∈ L, IsSingleVar p.1 p.2) (w : List ι) (hw : w.IsChain (· ≠ ·))
    (hlen : L.length < w.length) : ((L.map Prod.snd).prod).coeff w = 0 := by
  induction L generalizing w with
  | nil =>
    rw [List.map_nil, List.prod_nil, coeff_one, ite_eq_right]
    intro h; subst h; simp at hlen
  | cons p L ih =>
    obtain ⟨a, w', rfl⟩ : ∃ a w', w = a :: w' := by
      cases w with
      | nil => simp at hlen
      | cons a w' => exact ⟨a, w', rfl⟩
    have hL' : ∀ q ∈ L, IsSingleVar q.1 q.2 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.prod_cons, coeff_mul_cons_of_singleVar (hL p List.mem_cons_self) hw,
      ih hL' _ hw (by simp at hlen ⊢; omega), ih hL' w' hw.tail (by simp at hlen ⊢; omega)]
    simp

/-- The run argument: the product of single-variable series in the variables `c_1, …, c_r`, with
consecutive variables different, has coefficient `∏_k P_k(ξ_{c_k})` at `ξ_{c_1} ⋯ ξ_{c_r}`. -/
theorem coeff_prod_runs (L : List (ι × NCSeries ι R)) (hL : ∀ p ∈ L, IsSingleVar p.1 p.2)
    (hw : (L.map Prod.fst).IsChain (· ≠ ·)) :
    ((L.map Prod.snd).prod).coeff (L.map Prod.fst) = (L.map fun p => p.2.coeff [p.1]).prod := by
  induction L with
  | nil => simp [coeff_one]
  | cons p L ih =>
    have hL' : ∀ q ∈ L, IsSingleVar q.1 q.2 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hw' : (p.1 :: L.map Prod.fst).IsChain (· ≠ ·) := by simpa using hw
    rw [List.map_cons, List.prod_cons, List.map_cons,
      coeff_mul_cons_of_singleVar (hL p List.mem_cons_self) hw',
      coeff_prod_eq_zero_of_length_lt L hL' _ hw' (by simp), ih hL' hw'.tail]
    simp

end NCSeries

open NCSeries

variable {ι : Type*} [DecidableEq ι]

/-- The unit `1 + ξ_i`, with inverse `∑_k (-ξ_i)^k`. -/
def magnusUnit (i : ι) : (NCSeries ι ℤ)ˣ :=
  ⟨1 + X i, geomX i, one_add_X_mul_geomX i, geomX_mul_one_add_X i⟩

/-- The Magnus expansion `U_i ↦ 1 + ξ_i` of the free group. -/
def magnus : FreeGroup ι →* (NCSeries ι ℤ)ˣ := FreeGroup.lift magnusUnit

/-- The Magnus expansion sends `U_i` to `1 + ξ_i`. -/
theorem magnus_of (i : ι) : magnus (FreeGroup.of i) = magnusUnit i := by
  simp [magnus]

/-- The powers of `1 + ξ_i` are series in `ξ_i` with constant term `1` and linear term `e`. -/
theorem magnusUnit_zpow (i : ι) (e : ℤ) :
    IsSingleVar i ((magnusUnit i ^ e : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ) ∧
      ((magnusUnit i ^ e : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ).coeff [] = 1 ∧
      ((magnusUnit i ^ e : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ).coeff [i] = e := by
  have hu : IsSingleVar i ((magnusUnit i : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ) ∧
      ((magnusUnit i : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ).coeff [] = 1 ∧
      ((magnusUnit i : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ).coeff [i] = 1 :=
    ⟨isSingleVar_one_add_X i, by simp [magnusUnit, coeff_one, coeff_X],
      by simp [magnusUnit, coeff_one, coeff_X]⟩
  have hv : IsSingleVar i (((magnusUnit i)⁻¹ : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ) ∧
      (((magnusUnit i)⁻¹ : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ).coeff [] = 1 ∧
      (((magnusUnit i)⁻¹ : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ).coeff [i] = -1 :=
    ⟨isSingleVar_geomX i, by simp [magnusUnit, coeff_geomX], by simp [magnusUnit, coeff_geomX]⟩
  induction e using Int.induction_on with
  | zero => exact ⟨by simpa using isSingleVar_one i, by simp [coeff_one], by simp [coeff_one]⟩
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul]
    refine ⟨isSingleVar_mul ih.1 hu.1, by rw [coeff_mul_nil, ih.2.1, hu.2.1, mul_one], ?_⟩
    rw [coeff_mul_singleton, ih.2.1, ih.2.2, hu.2.1, hu.2.2]
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul]
    refine ⟨isSingleVar_mul ih.1 hv.1, by rw [coeff_mul_nil, ih.2.1, hv.2.1, mul_one], ?_⟩
    rw [coeff_mul_singleton, ih.2.1, ih.2.2, hv.2.1, hv.2.2]
    ring

/-- Every element of the free group is a product of powers `U_{i_1}^{e_1} ⋯ U_{i_r}^{e_r}` with
consecutive indices different and all exponents nonzero (its runs). -/
theorem exists_runs (g : FreeGroup ι) : ∃ L : List (ι × ℤ),
    (L.map Prod.fst).IsChain (· ≠ ·) ∧ (∀ p ∈ L, p.2 ≠ 0) ∧
      g = (L.map fun p => FreeGroup.of p.1 ^ p.2).prod := by
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = g := ⟨g.toWord, FreeGroup.mk_toWord⟩
  induction w with
  | nil => exact ⟨[], List.isChain_nil, by simp, by simp [FreeGroup.one_eq_mk]⟩
  | cons x w ih =>
    obtain ⟨L, hc, hnz, hL⟩ := ih
    obtain ⟨i, b⟩ := x
    set s : ℤ := if b then 1 else -1 with hs
    have hs0 : s ≠ 0 := by rw [hs]; split_ifs <;> simp
    have hx : FreeGroup.mk ((i, b) :: w) = FreeGroup.of i ^ s * FreeGroup.mk w := by
      rw [show (i, b) :: w = [(i, b)] ++ w from rfl, ← FreeGroup.mul_mk]
      congr 1
      cases b
      · simp [hs, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      · simp [hs, FreeGroup.of]
    rw [hx, hL]
    cases L with
    | nil => exact ⟨[(i, s)], List.isChain_singleton _, by simpa using hs0, by simp⟩
    | cons p L' =>
      obtain ⟨j, e⟩ := p
      by_cases hj : j = i
      · subst hj
        by_cases he : s + e = 0
        · refine ⟨L', hc.tail, fun q hq => hnz q (List.mem_cons_of_mem _ hq), ?_⟩
          simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← zpow_add, he, zpow_zero,
            one_mul]
        · refine ⟨(j, s + e) :: L', by simpa using hc, fun q hq => ?_, ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact he
            · exact hnz q (List.mem_cons_of_mem _ hq)
          · simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← zpow_add]
      · refine ⟨(i, s) :: (j, e) :: L', ?_, fun q hq => ?_, by simp⟩
        · simp only [List.map_cons] at hc ⊢
          exact List.isChain_cons_cons.mpr ⟨Ne.symm hj, hc⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact hs0
          · exact hnz q hq

/-- The Magnus expansion is injective. -/
theorem magnus_injective : Function.Injective (magnus (ι := ι)) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨L, hc, hnz, rfl⟩ := exists_runs g
  cases L with
  | nil => simp
  | cons p L' =>
    exfalso
    set M : List (ι × NCSeries ι ℤ) := (p :: L').map fun q =>
      (q.1, ((magnusUnit q.1 ^ q.2 : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ)) with hM
    have hprod : ((magnus ((p :: L').map fun q => FreeGroup.of q.1 ^ q.2).prod :
        (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ) = (M.map Prod.snd).prod := by
      rw [MonoidHom.map_list_prod, ← Units.coeHom_apply, MonoidHom.map_list_prod]
      simp [hM, magnus_of, map_zpow, Function.comp_def]
    have hM1 : ∀ q ∈ M, IsSingleVar q.1 q.2 := by
      intro q hq
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
      exact (magnusUnit_zpow r.1 r.2).1
    have hfst : M.map Prod.fst = (p :: L').map Prod.fst := by simp [hM]
    have hval := coeff_prod_runs M hM1 (by rw [hfst]; exact hc)
    rw [← hprod, hg, Units.val_one, hfst, coeff_one, ite_eq_right (by simp)] at hval
    refine List.prod_ne_zero ?_ hval.symm
    simp only [hM, List.map_map, List.mem_map, Function.comp_apply, not_exists, not_and]
    intro q hq h
    rw [(magnusUnit_zpow q.1 q.2).2.2] at h
    exact hnz q hq h

end SkewFields

module

public import SchubertCounting.Paper.CountingFPRoundCyclic

/-!
# Rank-preserving scalar choices

A coefficient of either substitution can be chosen from the trial scalars without reducing
the required rank. The cyclic coefficient expansion and the ordinary matrix-unit expansion
are both linear families.
-/

@[expose] public section

namespace Counting.FPNormRank

open SkewFields Matrix FPLinearAlgebra SkewFP

section TrialSet

variable {K : Type*} [DecidableEq K]

/-- The scalars used by a trial search. -/
def roundTrialSet (a : ℕ → K) (T : ℕ) : Finset K := (Finset.range T).image a

/-- For trial values injective below `T`, the trial set has `T` elements. -/
theorem roundTrialSet_card {a : ℕ → K} {T : ℕ}
    (ha : Set.InjOn a (Set.Iio T)) : (roundTrialSet a T).card = T := by
  rw [roundTrialSet, Finset.card_image_of_injOn, Finset.card_range]
  simpa only [Finset.coe_range] using ha

end TrialSet

/-- Changing one coefficient of a linear family preserves rank at some trial scalar. -/
theorem exists_round_update {E L : Type*} [DivisionRing E] [Field L] [Algebra L E]
    [DecidableEq L] {ρ κ : Type*} [Fintype ρ] [Fintype κ] {d s T : ℕ} (N : Fin d → Matrix ρ κ E)
    (a : ℕ → L) (ha : Set.InjOn a (Set.Iio T)) (hT : s < T) (x : ℕ → L)
    {i : ℕ} (hi : i < d) (hx : s ≤ rightRank (∑ j : Fin d, x j.val • N j)) :
    ∃ l < T, s ≤ rightRank (∑ j : Fin d, Function.update x i (a l) j.val • N j) := by
  classical
  let k : Fin d := ⟨i, hi⟩
  let P := ∑ j ∈ Finset.univ.erase k, x j.val • N j
  have he (y : L) : (∑ j : Fin d, Function.update x i y j.val • N j) = P + y • N k := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    change (∑ j ∈ Finset.univ.erase k, Function.update x i y j.val • N j) +
      Function.update x i y i • N k = _
    rw [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h))]
  have h₀ : s ≤ rightRank (P + x i • N k) := by
    rw [← he, Function.update_eq_self]
    exact hx
  obtain ⟨y, hy, hr⟩ := exists_good_scalar P (N k) (le_rank_affZ P (N k) (x i) h₀)
    (roundTrialSet a T) (by rwa [roundTrialSet_card ha])
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨l, Finset.mem_range.mp hl, by rwa [he]⟩

/-- Row-major enumeration of a family of square matrix entries. -/
def roundSlotEquiv (e h : ℕ) : Fin e × Fin h × Fin h ≃ Fin (e * (h * h)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The row-major enumeration sends an entry to its slot `roundSlot`. -/
@[simp] theorem roundSlotEquiv_val {e h : ℕ} (p : Fin e × Fin h × Fin h) :
    (roundSlotEquiv e h p).val = roundSlot h p.1 p.2.1 p.2.2 := by
  simp [roundSlotEquiv, finProdFinEquiv, roundSlot, Nat.mul_comm, Nat.add_comm]

section Cyclic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {e m : ℕ}
  (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (m + 1)) K L)

/-- The basis matrix of the cyclic coefficient family for slot `j` at factor `f`: the cyclic matrix
of a basis vector at the slot's factor, and zero elsewhere. -/
noncomputable def roundCycDir (j : Fin (e * ((m + 1) * (m + 1)))) (f : Fin e) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  let p := (roundSlotEquiv e (m + 1)).symm j
  if f = p.1 then cycV1 σ (Pi.single p.2.1 (b p.2.2)) else 0

/-- The cyclic coefficient formula is the indicated expansion in basis matrices. -/
theorem roundCyc_eq_sum (x : ℕ → L) (f : Fin e) :
    roundCyc σ b x f = ∑ j, x j.val • roundCycDir σ b j f := by
  rw [← Equiv.sum_comp (roundSlotEquiv e (m + 1)), Fintype.sum_prod_type]
  simp only [roundCycDir, Equiv.symm_apply_apply, roundSlotEquiv_val]
  rw [Finset.sum_eq_single f (fun f' _ hf' => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hf'])
    (fun h => absurd (Finset.mem_univ _) h), Fintype.sum_prod_type]
  ext p q
  simp only [roundCyc, ite_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cycV1]
  rw [Finset.sum_eq_single (p - q) (fun j _ hj => Finset.sum_eq_zero fun l _ => by
    rw [Pi.single_apply, ite_eq_right (fun h => hj h.symm), map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same]

/-- A cyclic coefficient can be moved to a trial scalar while preserving the rank threshold. -/
theorem exists_roundCyc_update [DecidableEq L] {g n s T i : ℕ}
    (C : Fin e → Matrix (Fin n) (Fin n) (SkewD L g))
    (a : ℕ → L) (ha : Set.InjOn a (Set.Iio T)) (hT : s < T) (x : ℕ → L)
    (hi : i < e * ((m + 1) * (m + 1))) (hx : s ≤ rightRank (tensMat C (roundCyc σ b x))) :
    ∃ l < T, s ≤ rightRank (tensMat C (roundCyc σ b (Function.update x i (a l)))) := by
  let N := fun j => tensMat C (roundCycDir σ b j)
  have he (y : ℕ → L) : tensMat C (roundCyc σ b y) =
      ∑ j : Fin (e * ((m + 1) * (m + 1))), y j.val • N j := by
    rw [show roundCyc σ b y = _ from funext (roundCyc_eq_sum σ b y), tensMat_sum_smul]
  rw [he] at hx
  obtain ⟨l, hl, hr⟩ := exists_round_update N a ha hT x hi hx
  exact ⟨l, hl, by rwa [he]⟩

end Cyclic

section Solved

variable {K : Type*} [Field K] {F : FieldCode} {z : List Bool} [Algebra K (F.K z)]
  {e m : ℕ} (σ : F.K z ≃ₐ[K] F.K z) (b : Module.Basis (Fin (m + 1)) K (F.K z))
  (Y : Fin e → Matrix (Fin (m + 1)) (Fin (m + 1)) (F.K z))

/-- The flattened vector of solutions of the cyclic-diagonal systems. -/
noncomputable def roundSolved (v : ℕ) : F.K z :=
  roundDiagSol σ b Y (v / ((m + 1) * (m + 1)))
    (v % ((m + 1) * (m + 1)) / (m + 1)) (v % ((m + 1) * (m + 1)) % (m + 1))

/-- Reading the solved coefficients in the cyclic basis recovers the input. -/
theorem roundCyc_solved (hσ : orderOf σ = m + 1) : roundCyc σ b (roundSolved σ b Y) = Y := by
  funext f
  ext p q
  let j := p - q
  have hs := roundDiagSol_spec σ b Y hσ f j q q.isLt
  rw [← Fin.sum_univ_eq_sum_range (fun l => roundGalAt σ b q l *
    roundDiagSol σ b Y f j l) (m + 1)] at hs
  rw [roundDiagY, dite_eq_left ⟨f.isLt, j.isLt, q.isLt⟩] at hs
  change (∑ l : Fin (m + 1), roundSolved σ b Y (roundSlot (m + 1) f j l) *
    (σ ^ q.val) (b l)) = Y f p q
  calc
    _ = ∑ l : Fin (m + 1), roundGalAt σ b q l * roundDiagSol σ b Y f j l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have h := FieldCode.div_mod_pos (a := f.val) (mk_lt_mul j.isLt l.isLt)
      have h' := FieldCode.div_mod_pos (a := j.val) l.isLt
      simp only [roundSolved, roundSlot, h.1, h.2, h'.1, h'.2, roundGalAt, l.isLt, dite_eq_left]
      exact mul_comm _ _
    _ = _ := by
      change (∑ l : Fin (m + 1), _) = Y f (q + (p - q)) q at hs
      simpa only [add_sub_cancel] using hs

end Solved

end Counting.FPNormRank

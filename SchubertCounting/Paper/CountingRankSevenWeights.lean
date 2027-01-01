module

public import SchubertCounting.Paper.CountingRankSevenChart
public import SchubertCounting.Paper.CountingWeights
public import Mathlib.Data.List.Sort

/-!
# The two strictly Monge bases of Remark 5.26

For `n = 7` there are `N = 28` lower positions.
* `stdTab`: the basis (6.18) as a computable table, equal to `stdWeight` (`stdWeight_seven`).
* `quadWeight`: the second basis of Remark 5.26. Its first coordinate is `(i - j)(i - j - 1)/2`
  at the position `(i, j)`, and the other 27 coordinates are the unit vectors of the positions
  other than `(3, 1)`, in row order. It is linearly independent and strictly Monge.
* `lexScan`: a finite test for the lexicographic order on `ℚ^b`.
-/

@[expose] public section

namespace Counting.RankSeven

/-- Scan the last `m` coordinates of `ℚ^b` for the first difference, in increasing order. -/
def lexScan {b : ℕ} (x y : Fin b → ℚ) : ℕ → Bool
  | 0 => false
  | m + 1 =>
    if h : b - (m + 1) < b then
      if x ⟨b - (m + 1), h⟩ < y ⟨b - (m + 1), h⟩ then true
      else if x ⟨b - (m + 1), h⟩ = y ⟨b - (m + 1), h⟩ then lexScan x y m else false
    else false

private theorem lexScan_spec {b : ℕ} (x y : Fin b → ℚ) :
    ∀ m, m ≤ b → lexScan x y m = true → ∃ i : Fin b, b - m ≤ i.val ∧
      (∀ j : Fin b, b - m ≤ j.val → j < i → x j = y j) ∧ x i < y i
  | 0, _, h => by simp [lexScan] at h
  | m + 1, hm, h => by
    have hk : b - (m + 1) < b := by omega
    simp only [lexScan, hk, ↓reduceDIte] at h
    split_ifs at h with hlt heq
    · exact ⟨⟨b - (m + 1), hk⟩, le_rfl,
        fun j hj hjk => absurd hjk (not_lt.2 (Fin.le_def.2 hj)), hlt⟩
    · obtain ⟨i, hi, hpre, hxy⟩ := lexScan_spec x y m (by omega) h
      refine ⟨i, by omega, fun j hj hji => ?_, hxy⟩
      by_cases hjk : j.val = b - (m + 1)
      · rw [show j = ⟨b - (m + 1), hk⟩ from Fin.ext hjk]
        exact heq
      · exact hpre j (by omega) hji

/-- A successful scan certifies the lexicographic comparison. -/
theorem toLex_lt_of_lexScan {b : ℕ} {x y : Fin b → ℚ} (h : lexScan x y b = true) :
    toLex x < toLex y := by
  obtain ⟨i, -, hpre, hxy⟩ := lexScan_spec x y b le_rfl h
  exact ⟨i, fun j hj => hpre j (by omega) hj, hxy⟩

/-- Rows indexed by `ι` are linearly independent if they have a dual family. -/
theorem linearIndependent_of_dual {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (ω : ι → κ → ℚ) (B : κ → ι → ℚ)
    (h : ∀ p p₀, ∑ t, ω p t * B t p₀ = if p = p₀ then 1 else 0) : LinearIndependent ℚ ω := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p₀
  have hz : ∑ t, (∑ p, g p • ω p) t * B t p₀ = 0 := by
    rw [hg]
    simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hz
  rw [Finset.sum_comm] at hz
  simp only [mul_assoc, ← Finset.mul_sum, h, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
  exact hz

/-- The lower positions of rank seven in row order. -/
def posList : List (LowerPos 7) :=
  (List.finRange 7).flatMap fun i =>
    (List.finRange 7).filterMap fun j => if h : j ≤ i then some (LowerPos.mk i j h) else none

/-- The index of a position in row order. -/
def pidx {n : ℕ} (e : LowerPos n) : ℕ := e.row.val * (e.row.val + 1) / 2 + e.col.val

/-- There are 28 lower positions in rank seven. -/
theorem seven_numLower : numLower 7 = 28 := by
  decide +kernel

/-- The weight coordinates of rank seven in increasing order: the strictly lower positions column
by column with decreasing rows, then the diagonal positions. -/
def digitList : List (WeightCoord 7) :=
  let L := List.finRange 7
  (L.flatMap fun j => L.reverse.filterMap fun i =>
    if h : j < i then some (LowerPos.mk i j h.le) else none) ++
      L.map (fun i => LowerPos.mk i i le_rfl)

private theorem digitList_length : digitList.length = numLower 7 := by decide +kernel

private theorem digitList_chain : digitList.IsChain (· < ·) := by decide +kernel

/-- A strictly increasing list of all elements is read by the order isomorphism. -/
theorem list_get_eq_orderIso {α : Type*} [LinearOrder α] [Finite α]
    (L : List α) (hL : L.IsChain (· < ·)) (I : Fin L.length ≃o α) (i : Fin L.length) :
    L.get i = I i := by
  have hPair := List.isChain_iff_pairwise.mp hL
  have hMono : StrictMono L.get := (List.sortedLT_iff_pairwise.mpr hPair).strictMono_get
  have hInj : Function.Injective (I.symm ∘ L.get) := I.symm.injective.comp hMono.injective
  have hSurj (x : α) : ∃ i, L.get i = x := by
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective hInj (I.symm x)
    exact ⟨j, I.symm.injective hj⟩
  let E := hMono.orderIsoOfSurjective L.get hSurj
  exact congrFun (congrArg (fun e : Fin L.length ≃o α => (e : Fin L.length → α))
    (Subsingleton.elim E I)) i

/-- The basis (6.18) in rank seven, read from the coordinate list. -/
def stdTab (e : LowerPos 7) (t : Fin (numLower 7)) : ℚ :=
  match digitList[t.val]? with
  | some c => if (LowerPos.col c).val = e.col.val ∧ (LowerPos.row c).val ≤ e.row.val then 1 else 0
  | none => 0

/-- The table is the basis (6.18). -/
theorem stdWeight_seven : (stdWeight : LowerPos 7 → Fin (numLower 7) → ℚ) = stdTab := by
  funext e t
  let I := (Fin.castOrderIso digitList_length).trans (coordIso 7)
  let j := t.cast digitList_length.symm
  have h := list_get_eq_orderIso digitList digitList_chain I j
  have hc : coordIso 7 t = digitList[t.val]'(by rw [digitList_length]; exact t.isLt) := by
    rw [show coordIso 7 t = I j from rfl, ← h]
    rfl
  rw [stdTab, List.getElem?_eq_getElem (by rw [digitList_length]; exact t.isLt), stdWeight, hc]
  rfl

/-- The first coordinate `(i - j)(i - j - 1)/2` of the second basis. -/
def quadDiag (e : LowerPos 7) : ℚ :=
  ((e.row.val : ℚ) - e.col.val) * ((e.row.val : ℚ) - e.col.val - 1) / 2

/-- The position index of the coordinate `t ≥ 1` of the second basis; the position `(3, 1)`
(index three) is skipped. -/
def quadCoord (t : ℕ) : ℕ := if t - 1 < 3 then t - 1 else t

/-- **The second strictly Monge basis of Remark 5.26.** -/
def quadWeight (e : LowerPos 7) (t : Fin (numLower 7)) : ℚ :=
  if t.val = 0 then quadDiag e else if pidx e = quadCoord t.val then 1 else 0

private def quadDual (t : Fin (numLower 7)) (p : LowerPos 7) : ℚ :=
  if pidx p = 3 then
    (if t.val = 0 then 1 else -quadDiag (posList.getD (quadCoord t.val) p))
  else if t.val ≠ 0 ∧ quadCoord t.val = pidx p then 1 else 0

/-- The second basis is linearly independent. -/
theorem linearIndependent_quadWeight : LinearIndependent ℚ quadWeight :=
  linearIndependent_of_dual quadWeight quadDual (by decide +kernel)

/-- The second basis satisfies the strict Monge inequalities: the first coordinates already
differ, by `(l - j)(k - i) > 0`. -/
theorem isStrictMonge_quadWeight : IsStrictMonge quadWeight := by
  intro i j k l hjl hli hik
  let t₀ : Fin (numLower 7) := ⟨0, by rw [seven_numLower]; norm_num⟩
  refine ⟨t₀, fun s hs => absurd (show s.val < 0 from hs) (Nat.not_lt_zero _), ?_⟩
  simp only [Pi.toLex_apply, Pi.add_apply, quadWeight, t₀, ↓reduceIte, quadDiag,
    LowerPos.row_mk, LowerPos.col_mk]
  have h₁ : (j.val : ℚ) < l.val := by exact_mod_cast hjl
  have h₂ : (i.val : ℚ) < k.val := by exact_mod_cast hik
  nlinarith [mul_pos (sub_pos.2 h₁) (sub_pos.2 h₂)]

end Counting.RankSeven

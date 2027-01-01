module

public import SchubertCounting.Paper.CountingFullDifferentialPivotEdges
public import SchubertCounting.Paper.CountingFullDifferentialAffineSquare
public import SchubertCounting.Paper.CountingTriangleLatticeLocal

/-! # Equality of the row-column logarithmic exchange costs -/

@[expose] public section

namespace Counting

open Matrix FullDifferential
open scoped TensorProduct

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V]
local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

namespace LowerBruhatForm

omit [AddCommGroup V] in
private theorem eq_of_fixed_pair {a b : Fin (m + 1) → V} {l r : Fin (m + 1)}
    (hfix : ∀ i, i ≠ l → i ≠ r → b i = a i) (hp : (b l, b r) = (a l, a r)) : b = a := by
  funext i
  by_cases hl : i = l
  · rw [hl]
    exact congrArg Prod.fst hp
  by_cases hr : i = r
  · rw [hr]
    exact congrArg Prod.snd hp
  exact hfix i hl hr

private theorem log_pair_sum (D : Derivation k K V) {a b : Fin (m + 1) → V}
    {l r : Fin (m + 1)} {t : K} (h : (b l, b r) = logPivotReflect D t (a l, a r)) :
    b l + b r = a l + a r :=
  (congrArg (fun p : V × V => p.1 + p.2) h).trans (logPivotReflect_sum D t _)

/-- For row and column exchanges the two routes across the square give equal
logarithmic tensor contributions, without division by two. -/
theorem log_row_column_local_cost {A : U} (F : LowerBruhatForm A)
    (D : Derivation k K V) (i j : Fin m) :
    let s := adjSwap (n := m + 1) i
    let P := permMatrixUnit K (m + 1) s
    let Q := permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)
    let a := F.logPivots D
    let b := matrixLogPivots D (P * A) ∘ s
    let a' := matrixLogPivots D (A * Q)
    let b' := matrixLogPivots D (P * (A * Q)) ∘ s
    logStepCost (R := K) a b + logStepCost b b' = logStepCost a a' + logStepCost a' b' := by
  classical
  intro s P Q a b a' b'
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  let L := letterLeft (n := m + 1) j
  let R := letterRight (n := m + 1) j
  let t := adjSwap (n := m + 1) j
  let z := F.lower.val r l
  let asc := F.perm.symm l < F.perm.symm r
  let same := (F.perm L = l ∧ F.perm R = r) ∨ (F.perm L = r ∧ F.perm R = l)
  have hne := letterLeft_ne_letterRight (n := m + 1) i
  have hb := F.log_row_exchange D i
  change (∀ k, k ≠ l → k ≠ r → b k = a k) ∧
    (b l, b r) = if asc then logPivotReflect D z (a l, a r) else (a l, a r) at hb
  have hb' (G : LowerBruhatForm (A * Q)) :
      (∀ k, k ≠ l → k ≠ r → b' k = a' k) ∧
      (b' l, b' r) = if G.perm.symm l < G.perm.symm r then
        logPivotReflect D (G.lower.val r l) (a' l, a' r) else (a' l, a' r) := by
    dsimp only [a']
    rw [matrixLogPivots_eq D G]
    exact G.log_row_exchange D i
  have hp (u v : Fin (m + 1)) : F.perm.symm u = v ↔ F.perm v = u := by
    constructor
    · intro h
      rw [← h, Equiv.apply_symm_apply]
    · intro h
      rw [← h, Equiv.symm_apply_apply]
  have common (G : LowerBruhatForm (A * Q)) (hEdge : LogPivotEdge a a')
      (ho : G.perm.symm l < G.perm.symm r ↔ asc) (hz : G.lower.val r l = z) :
      logStepCost (R := K) a b + logStepCost b b' = logStepCost a a' + logStepCost a' b' := by
    have hh := hb.2
    have hh' := (hb' G).2
    by_cases hAsc : asc
    · rw [ite_eq_left hAsc] at hh
      rw [ite_eq_left (ho.mpr hAsc), hz] at hh'
      by_cases h0 : z = 0
      · simp only [logPivotReflect, ite_eq_left h0] at hh hh'
        rw [eq_of_fixed_pair hb.1 hh, eq_of_fixed_pair (hb' G).1 hh']
        simp
      · simp only [logPivotReflect, ite_eq_right h0] at hh hh'
        rw [eq_logReflection hne _ hb.1 hh, eq_logReflection hne _ (hb' G).1 hh']
        exact logStepCost_square_common hne hEdge _
    · rw [ite_eq_right hAsc] at hh
      rw [ite_eq_right (fun ht => hAsc (ho.mp ht))] at hh'
      rw [eq_of_fixed_pair hb.1 hh, eq_of_fixed_pair (hb' G).1 hh']
      simp
  by_cases hsel : F.perm R < F.perm L ∨ upperColumnRatio F.upper j = 0
  · obtain ⟨G, hG, hlow, hpv⟩ := F.log_column_select D j hsel
    have hae : a' = a := by
      change matrixLogPivots D (A * Q) = a
      rw [matrixLogPivots_eq D G, hpv]
    by_cases hS : same
    · rcases hS with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · have hdec : ¬ G.perm.symm l < G.perm.symm r := by
          rw [hG]
          change ¬ t (F.perm.symm l) < t (F.perm.symm r)
          rw [(hp l L).mpr hL, (hp r R).mpr hR]
          change ¬ Equiv.swap L R L < Equiv.swap L R R
          rw [Equiv.swap_apply_left L R, Equiv.swap_apply_right L R]
          exact lt_asymm (letterLeft_lt_letterRight (n := m + 1) j)
        have hv := (hb' G).2
        rw [ite_eq_right hdec] at hv
        have hba := eq_of_fixed_pair (hb' G).1 hv
        have hRev : logStepCost (R := K) b a = -logStepCost a b :=
          logStepCost_reverse (F.log_row_pivotEdge D i)
        rw [hba, hae, hRev]
        simp
      · have hdec : ¬ asc := by
          change ¬ F.perm.symm l < F.perm.symm r
          rw [(hp l R).mpr hR, (hp r L).mpr hL]
          exact lt_asymm (letterLeft_lt_letterRight (n := m + 1) j)
        have hv := hb.2
        rw [ite_eq_right hdec] at hv
        rw [eq_of_fixed_pair hb.1 hv, hae]
    · apply common G (.inl hae.symm)
      · rw [hG]
        change t (F.perm.symm l) < t (F.perm.symm r) ↔ F.perm.symm l < F.perm.symm r
        apply adjSwap_order_preserved j
        · intro h
          exact hS (.inl ⟨(hp l L).mp h.1, (hp r R).mp h.2⟩)
        · intro h
          exact hS (.inr ⟨(hp r L).mp h.2, (hp l R).mp h.1⟩)
      · rw [hlow]
        exact lowerCoeff_mul_shear F.lowerUni i hsel (fun h => hS (.inr h))
  · have hlt : F.perm L < F.perm R := lt_of_le_of_ne
      (le_of_not_gt (fun h => hsel (.inl h)))
      (F.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) j))
    have hne' : upperColumnRatio F.upper j ≠ 0 := fun h => hsel (.inr h)
    let q := (upperColumnRatio F.upper j)⁻¹
    obtain ⟨G, hG, hlow, η, e, heL, heR⟩ := F.log_column_omit D j hlt hne'
    have haG : a' = G.logPivots D := matrixLogPivots_eq D G
    by_cases hS : same
    · have hf : F.perm L = l ∧ F.perm R = r := hS.resolve_right fun h => by
        have hf := hlt
        rw [h.1, h.2] at hf
        exact lt_asymm (letterLeft_lt_letterRight (n := m + 1) i) hf
      have hp' : asc := by
        change F.perm.symm l < F.perm.symm r
        rw [(hp l L).mpr hf.1, (hp r R).mpr hf.2]
        exact letterLeft_lt_letterRight (n := m + 1) j
      have hpG : G.perm.symm l < G.perm.symm r := by rw [hG]; exact hp'
      have hq := inv_ne_zero hne'
      have hlow' : G.lower.val r l = z + q := by
        rw [hlow, hf.1, hf.2, mul_shear_entry, ite_eq_left rfl, F.lowerUni.2, one_mul]
      have ha' : (a' l, a' r) = logPivotReflect D q (a l, a r) := by
        rw [haG, logPivotReflect, ite_eq_right hq]
        apply Prod.ext
        · have he := e.left_xi
          rw [heL, heR, hf.1, hf.2] at he
          exact he
        · have he := e.right_xi
          rw [heL, heR, hf.1, hf.2] at he
          exact he
      have hbPair := hb.2
      have hb'Pair := (hb' G).2
      rw [ite_eq_left hp'] at hbPair
      rw [ite_eq_left hpG, hlow'] at hb'Pair
      have hfix (p) (pl : p ≠ l) (pr : p ≠ r) : a' p = a p := by
        rw [haG]
        exact e.fixed p (by rwa [heL, hf.1]) (by rwa [heR, hf.2])
      refine logStepCost_square_of_pair hne a b a' b' (fun p pl pr =>
        ⟨hb.1 p pl pr, hfix p pl pr, ((hb' G).1 p pl pr).trans (hfix p pl pr)⟩)
        ⟨log_pair_sum D hbPair, log_pair_sum D ha',
            (log_pair_sum D hb'Pair).trans (log_pair_sum D ha')⟩ ?_
      rw [hbPair, hb'Pair, ha']
      exact logPivotSquare_cost D z hq (a l, a r)
    · have hEdge : LogPivotEdge a a' := haG.symm ▸ e.logPivotEdge
      apply common G hEdge (by rw [hG])
      rw [hlow]
      exact lowerCoeff_mul_shear F.lowerUni i (.inl hlt) (fun h => hS (.inl ⟨h.2, h.1⟩))

end LowerBruhatForm
end Counting

module

public import SchubertCounting.Paper.CountingTangentOneChart
public import SchubertCounting.Paper.CountingChartsStabilizer

/-!
# The tensor of the charts `X(q) F_z`

The stabilizer property of the suffixes (`insertion_stabilizer_shear`) gives the hypothesis
`SelStable` along the insertion word of `a` with the choices of the backwards scan from `z`
(`selStable_chart`). Hence the formula for the tensor of a chart holds for the chart `q ↦ X(q) F_z`
of every pair `z ≤ a` (`oneChart`), in the order of the forward product and with the roots of its
shears. -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- `SelStable` from the stabilizer property at every selected position of the word, stated
for the suffixes with their parameters as in `suffixFactor`. -/
theorem selStable_of_forall {Q : Type*} [Ring Q] (w : List (Fin (n - 1))) (ch : List Bool)
    (q : ℕ → Q)
    (H : ∀ (k : ℕ) (hk : k < w.length), ch[k]? = some true → ∀ M : Q,
      ∃ β : Matrix (Fin n) (Fin n) Q, IsUpper β ∧
        (single (letterLeft w[k]) (letterRight w[k]) M : Matrix (Fin n) (Fin n) Q) *
            factorProd (w.drop (k + 1)) (ch.drop (k + 1))
              (fun j => q (j + (ch.take (k + 1)).count false)) =
          factorProd (w.drop (k + 1)) (ch.drop (k + 1))
              (fun j => q (j + (ch.take (k + 1)).count false)) * β) :
    SelStable w ch q := by
  induction w generalizing ch q with
  | nil => trivial
  | cons i w ih =>
    cases ch with
    | nil => trivial
    | cons b ch =>
      cases b with
      | true =>
        exact ⟨fun M => H 0 (Nat.succ_pos _) rfl M,
          ih ch q fun k hk hsel M => H (k + 1) (Nat.succ_lt_succ hk) hsel M⟩
      | false =>
        refine ih ch _ fun k hk hsel M => ?_
        have e := H (k + 1) (Nat.succ_lt_succ hk) hsel M
        simpa only [List.getElem_cons_succ, List.drop_succ_cons, List.take_succ_cons,
          List.count_cons_self, Nat.add_assoc] using e

variable {R : Type*} [CommRing R] {h : ℕ}

/-- **The stabilizer property along the chart of `(a, z)`**: the hypothesis `SelStable` holds for
the insertion word of `a` with the choices of the backwards scan from `z ≤ a`. -/
theorem selStable_chart {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {q : ℕ → Matrix (Fin h) (Fin h) R}
    (hq : ∀ j, IsUnit (q j)) : SelStable (insertionWord a) (scanChoices a z) q := by
  refine selStable_of_forall _ _ _ fun k hk hsel M => ?_
  have hk' : isSelected (insertionWord a) z ⟨k, hk⟩ = true := by
    have hlen : k < ((List.finRange (insertionWord a).length).map
        (isSelected (insertionWord a) z)).length := by simpa using hk
    have e := List.getElem_of_eq (map_isSelected_finRange (insertionWord a) z) hlen
    rw [List.getElem?_eq_some_iff] at hsel
    obtain ⟨_, hsel⟩ := hsel
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at e
    rw [e]
    exact hsel
  obtain ⟨b, hb, e⟩ := insertion_stabilizer_shear hz ⟨k, hk⟩ hk' hq M
  refine ⟨b - 1, fun r c hcr => ?_, ?_⟩
  · rw [Matrix.sub_apply, hb.1 r c hcr, Matrix.one_apply_ne (ne_of_gt hcr), sub_zero]
  · rw [shear, Matrix.add_mul, Matrix.one_mul] at e
    show _ * suffixFactor (insertionWord a) z k q = suffixFactor (insertionWord a) z k q * (b - 1)
    rw [Matrix.mul_sub, Matrix.mul_one, ← e]
    abel

/-- **The tensor of a chart** for the chart `q ↦ X(q) F_z` of a pair `z ≤ a`, with invertible block
parameters `u`. For covectors `κ, κ'` at the flag of `g = X(q) P_z`, the flag tensor
`⟨κ', π_F κ⟩ = tr (κ' r₀(g κ) g)` equals the tensor with zero diagonal blocks, upper blocks
`ρ_i ρ_j*` (`i < j`, forward product order) and their negative adjoints, evaluated on the
pullbacks `dΦ* κ'` and `dΦ* κ`. -/
theorem oneChart {a z : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (u : ℕ → (Matrix (Fin h) (Fin h) R)ˣ)
    (κ κ' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (hκ : IsStrictUpperTri (κ * (shearX a z (unitVals u) * permBlock z)))
    (hκ' : IsStrictUpperTri (κ' * (shearX a z (unitVals u) * permBlock z))) :
    btr (κ' * (rzero (shearX a z (unitVals u) * permBlock z * κ) *
        (shearX a z (unitVals u) * permBlock z))) =
      piForm (chartRows 1 (insertionWord a) (scanChoices a z) u)
        (chartPull (insertionWord a) (scanChoices a z) (unitVals u) κ')
        (chartPull (insertionWord a) (scanChoices a z) (unitVals u) κ) := by
  rw [← chartMatrix_eq hz] at hκ hκ' ⊢
  exact btr_rzero_factorProd 1 _ _ u (selStable_chart hz fun j => (u j).isUnit) κ κ' hκ hκ'

end Counting

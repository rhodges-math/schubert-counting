module

public import SchubertCounting.Paper.CountingOmissionReflections
public import SchubertCounting.Paper.CountingThreeMatrixIdentity
public import SchubertCounting.Paper.CountingSpanChartForm
public import SchubertCounting.Paper.CountingSpanUpperCompat

/-! # Column exchanges along a word over a valued division ring

Starting from a Bruhat normal form `A = L P_ρ B`, exchanging columns along a word restores
Bruhat normal form one letter at a time by Lemma 4.23. This produces a distinguished
subexpression with its parameters, a factorization `B P_word = (Deodhar product) B'`, and the
identity-order pivot valuations at the end, obtained from those at the start by the
reflections `R_{ν(q_j)}` at the omitted letters. The sum of the identity-order edge
contributions is the pairing of the omission values with the second increments.
-/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ
local notation "Pm" => permMatrixUnit D (m + 1)

/-- The sum of the identity-order edge contributions along successive column exchanges. -/
noncomputable def divisionRingColumnCost (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (word : List (Fin m)) : V ⊗[ℚ] V :=
  ∑ i ∈ Finset.range word.length,
    pivotStepCost (divisionRingOrderedPivotValues ν ψ (A * Pm (wordPerm (word.take i))) 1)
      (divisionRingOrderedPivotValues ν ψ (A * Pm (wordPerm (word.take (i + 1)))) 1)

private theorem divisionRingColumnCost_cons (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (j : Fin m) (word : List (Fin m)) :
    divisionRingColumnCost ν ψ A (j :: word) =
      pivotStepCost (divisionRingOrderedPivotValues ν ψ A 1)
        (divisionRingOrderedPivotValues ν ψ (A * Pm (adjSwap (n := m + 1) j)) 1) +
        divisionRingColumnCost ν ψ (A * Pm (adjSwap (n := m + 1) j)) word := by
  unfold divisionRingColumnCost
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  congr 1
  · simp [wordPerm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [List.take_succ_cons, wordPerm_cons, map_mul, mul_assoc]

/-- Moving the diagonal of the right factor through the permutation gives a representative
`A P_τ N` with `A` invertible upper triangular and `N` upper unitriangular. -/
theorem upperOrbit_unitriangular_tail_division {X : U} {τ : Equiv.Perm (Fin (m + 1))}
    (hX : InUpperOrbit τ X.val) :
    ∃ A N : U, InUpperBorel A.val ∧ IsUpperUni N.val ∧ X = A * Pm τ * N := by
  obtain ⟨A, B, hA, hB, h⟩ := hX
  let unitOf (b : Matrix (Fin (m + 1)) (Fin (m + 1)) D) (hb : InUpperBorel b) : U :=
    ⟨b, hb.exists_inv.choose, hb.exists_inv.choose_spec.2.2, hb.exists_inv.choose_spec.2.1⟩
  let Au := unitOf A hA
  let Bu := unitOf B hB
  let P := Pm τ
  let d := fun i => B i i
  have hd (i) : d i ≠ 0 := (hB.2 i).ne_zero
  let Dg := upperDiagonalUnit d hd
  have hD : IsDiagUnit Dg.val := by
    refine ⟨fun _ _ h => diagonal_apply_ne _ h, fun i => ?_⟩
    change IsUnit (diagonal d i i)
    rw [diagonal_apply_eq]
    exact (hd i).isUnit
  let E := P * Dg * P⁻¹
  have hE := isDiagUnit_perm_conj τ hD
  let N := Dg⁻¹ * Bu
  have hN : IsUpperUni N.val := by
    change IsUpperUni (diagonal (fun i => (d i)⁻¹) * B)
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [Matrix.diagonal_mul, hB.1 i j hij, mul_zero]
    · rw [Matrix.diagonal_mul, inv_mul_cancel₀ (hd i)]
  have he : X = Au * P * Bu := Units.ext h
  refine ⟨Au * E, N, hA.mul hE.inUpperBorel, hN, ?_⟩
  rw [he]
  change Au * P * Bu = (Au * (P * Dg * P⁻¹)) * P * (Dg⁻¹ * Bu)
  group

namespace LowerBruhatForm

/-- Exchanging columns along a word, starting from a Bruhat normal form `A = L P_ρ B`,
produces a distinguished subexpression from `ρ` with parameters `q` and a factorization
`B P_word = (Deodhar product) B'`. The identity-order pivot valuations of `A P_word` are
obtained from those of `A` by the reflections of `omissionReflections`, and the sum of the
identity-order edge contributions pairs the omission values with the second increments. -/
theorem exists_columnReflections (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (word : List (Fin m)) {A : U} (F : LowerBruhatForm A) :
    ∃ (s : List DeodharStep) (q : ℕ → D) (B : U),
      s.length = word.length ∧ DeodharValid F.perm word s ∧ DeodharStayNonzero s q ∧
      InUpperBorel B.val ∧
      F.upper.val * permBlock (wordPerm (n := m + 1) word) =
        deodharProd (n := m + 1) word s q * B.val ∧
      divisionRingOrderedPivotValues ν ψ (A * Pm (wordPerm (n := m + 1) word)) 1 =
        reflectSeq (omissionReflections F.perm word s (chartOmissionValues ν ψ s q))
          (divisionRingOrderedPivotValues ν ψ A 1) ∧
      divisionRingColumnCost ν ψ A word =
        (List.zipWith (fun u v => u ⊗ₜ[ℚ] v) (chartOmissionValues ν ψ s q)
          (reflectIncrements (omissionReflections F.perm word s (chartOmissionValues ν ψ s q))
            (divisionRingOrderedPivotValues ν ψ A 1))).sum := by
  induction word generalizing A with
  | nil =>
    refine ⟨[], fun _ => 1, F.upper, rfl, trivial, trivial, F.upperBorel, ?_, ?_, ?_⟩
    · simp [wordPerm, deodharProd, permBlock_one]
    · simp [wordPerm, omissionReflections, reflectSeq]
    · simp [divisionRingColumnCost, chartOmissionValues, omissionCoeffs]
  | cons i word ih =>
    let P := Pm
    let a := adjSwap (n := m + 1) i
    let t := upperColumnRatio F.upper i
    let A₁ := A * P a
    have hEnd : A * P (wordPerm (n := m + 1) (i :: word)) =
        A₁ * P (wordPerm (n := m + 1) word) := by
      rw [wordPerm_cons, map_mul, mul_assoc]
    have hsplit : F.upper.val * permBlock (wordPerm (n := m + 1) (i :: word)) =
        (F.upper.val * permBlock a) * permBlock (wordPerm (n := m + 1) word) := by
      rw [wordPerm_cons, ← permBlock_mul, Matrix.mul_assoc]
    have hne := F.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) i)
    rcases lt_or_gt_of_ne hne with hasc | hdesc
    · by_cases ht : t = 0
      · obtain ⟨G, hπ, _, hcol, hv⟩ := F.column_select_factors ν ψ i (.inr ht)
        obtain ⟨s, q, B, hlen, hvalid, hstay, hB, hprod, hpiv, hcost⟩ := ih G
        have hA₁ : divisionRingOrderedPivotValues ν ψ A₁ 1 =
            divisionRingOrderedPivotValues ν ψ A 1 := by
          rw [G.gaussianValues_one ν ψ, hv, ← F.gaussianValues_one ν ψ]
        refine ⟨.up :: s, q, B, by simp [hlen], ⟨hasc, hπ ▸ hvalid⟩, hstay, hB, ?_, ?_, ?_⟩
        · have hx := congrArg Units.val hcol
          change F.upper.val * permBlock a =
            shear (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) t *
              permBlock a * G.upper.val at hx
          rw [hsplit, hx, ht, shear_zero, Matrix.one_mul, Matrix.mul_assoc, hprod]
          simp only [deodharProd, Matrix.mul_assoc]
          rfl
        · rw [hEnd, hpiv, hπ, hA₁]
          rfl
        · rw [divisionRingColumnCost_cons, hcost, hπ, hA₁, pivotStepCost_self, zero_add]
          rfl
      · obtain ⟨G, hπ, _, hcol, η₀, ex, heL, heR⟩ := F.column_omit_factors ν ψ i hasc ht
        obtain ⟨s, q, B, hlen, hvalid, hstay, hB, hprod, hpiv, hcost⟩ := ih G
        have hA₁ : divisionRingOrderedPivotValues ν ψ A₁ 1 =
            reflectAt (F.perm (letterLeft (n := m + 1) i)) (F.perm (letterRight (n := m + 1) i))
              (ψ (val0 ν t⁻¹)) (divisionRingOrderedPivotValues ν ψ A 1) := by
          rw [G.gaussianValues_one ν ψ, F.gaussianValues_one ν ψ, ← heL, ← heR]
          exact PivotExchange.eq_reflectAt _ ex
        refine ⟨.stay :: s, consParam t⁻¹ q, B, by simp [hlen],
          ⟨hasc, hπ ▸ hvalid⟩, ?_, hB, ?_, ?_, ?_⟩
        · simpa [DeodharStayNonzero, consParam] using And.intro (inv_ne_zero ht) hstay
        · have hx := congrArg Units.val hcol
          change F.upper.val * permBlock a =
            shear (letterRight (n := m + 1) i) (letterLeft (n := m + 1) i) t⁻¹ *
              G.upper.val at hx
          rw [hsplit, hx, Matrix.mul_assoc, hprod]
          simp [deodharProd, consParam, Matrix.mul_assoc]
        · rw [hEnd, hpiv, hπ, hA₁]
          simp [chartOmissionValues, omissionCoeffs, consParam, omissionReflections, reflectSeq]
        · rw [divisionRingColumnCost_cons, hcost, hπ, hA₁, pivotStepCost_reflectAt hne]
          simp [chartOmissionValues, omissionCoeffs, consParam, omissionReflections,
            reflectIncrements]
    · obtain ⟨G, hπ, _, hcol, hv⟩ := F.column_select_factors ν ψ i (.inl hdesc)
      obtain ⟨s, q, B, hlen, hvalid, hstay, hB, hprod, hpiv, hcost⟩ := ih G
      have hA₁ : divisionRingOrderedPivotValues ν ψ A₁ 1 =
          divisionRingOrderedPivotValues ν ψ A 1 := by
        rw [G.gaussianValues_one ν ψ, hv, ← F.gaussianValues_one ν ψ]
      refine ⟨.down :: s, consParam t q, B, by simp [hlen], ⟨hdesc, hπ ▸ hvalid⟩,
        ?_, hB, ?_, ?_, ?_⟩
      · simpa [DeodharStayNonzero, consParam] using hstay
      · have hx := congrArg Units.val hcol
        change F.upper.val * permBlock a =
          shear (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) t *
            permBlock a * G.upper.val at hx
        rw [hsplit, hx, Matrix.mul_assoc, hprod]
        simp [deodharProd, consParam, Matrix.mul_assoc]
        rfl
      · rw [hEnd, hpiv, hπ, hA₁]
        simp [chartOmissionValues, omissionCoeffs, consParam, omissionReflections]
      · rw [divisionRingColumnCost_cons, hcost, hπ, hA₁, pivotStepCost_self, zero_add]
        simp [chartOmissionValues, omissionCoeffs, consParam, omissionReflections]

end LowerBruhatForm

end Counting

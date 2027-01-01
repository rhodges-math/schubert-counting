module

public import SchubertCounting.Paper.CountingFixedJoinProductYSpec
public import SchubertCounting.Paper.CountingFixedJoinProductXSpec

/-! # Exact product updates from local order profiles and specialized witnesses -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E : Type} [Field E] [DecidableEq E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s hX hY N : ℕ}

section Factors

variable {β γ m : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype m] [DecidableEq m] {h : ℕ}

omit [DecidableEq E] [DecidableEq ι] in
/-- Two specialized integral witnesses give exactly the ordinary Laurent congruence needed
by the first-list product readback. -/
theorem passiveJoin_congruence_of_factors
    (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (letters : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (sim : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h) (b : ℕ)
    (bit : Option ι → Bool) (Y : Option ι → Matrix β β E) (A : (Matrix m m (Laur E))ˣ)
    (F : Matrix ((Fin h × β) × γ) m (Laur E)) (Q : Matrix m ((Fin h × β) × γ) (Laur E))
    (U : Matrix (β × γ) m (Laur E)) (V : Matrix m (β × γ) (Laur E))
    (X : Matrix ((Fin h × β) × γ) (β × γ) (Laur E))
    (W : Matrix (β × γ) ((Fin h × β) × γ) (Laur E))
    (hX : Q * X = piScale b ((A⁻¹).val * V))
    (hW : W * F = piScale b (U * (A⁻¹).val))
    (hXi : IsIntMat X) (hWi : IsIntMat W)
    (hL : F * A.val * Q = passiveJoinSystem base letters sim e bit Y)
    (hV : F * V = repeatPassiveCol base e) (hU : U * Q = repeatPassiveRow base e)
    (hInt : IsIntMat (F * A.val * Q)) :
    let L := passiveJoinSystem base letters sim e bit Y
    let right := piScale b (repeatPassiveCol (β := β) base e)
    let left := piScale b (repeatPassiveRow (β := β) base e)
    let Z := piScale (2 * (b : ℤ)) (U * (A⁻¹).val * V)
    (∃ P : Matrix (((Fin h × β) × γ) × Fin N) (β × γ) E,
      truncMat N L * P = truncColumns N right) ∧
      ∀ P : Matrix (((Fin h × β) × γ) × Fin N) (β × γ) E,
        truncMat N L * P = truncColumns N right → truncMat N left * P = truncColumns N Z := by
  have hc := bit_congruence_spec N b A F Q U V X W hX hW hInt hXi hWi
  rw [hL, hV, hU] at hc
  exact hc

end Factors

end Counting.FixedJoin

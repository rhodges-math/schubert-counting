module

public import SchubertCounting.Paper.CountingDifferentialMixed
public import SchubertCounting.Paper.CountingDifferentialTau
public import SchubertCounting.Paper.CountingDifferentialAssembly

/-!
# `D R_g D* = 𝒦`

The blocks computed in the proof of the differential identity `D R_g D* = 𝒦` assemble by
`form_eq_of_parts`: the symmetric sum (`IsDiff.form_symm`), the alternating parts on the pair
(`IsDiff.form_alt_pair`) and on the third flag (`IsDiff.form_alt_third`), the mixed blocks
(`IsDiff.form_mixed`) and the diagonal factor (`IsDiff.form_tau`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- Every position of `Q` is exactly one of an `x`/`y`, a `τ` or a `ζ` position. -/
theorem outPos_partition (i : Fin (outLen n a a' z)) :
    (IsXPos i ∧ ¬ IsTauPos i ∧ ¬ IsZPos i) ∨ (¬ IsXPos i ∧ IsTauPos i ∧ ¬ IsZPos i) ∨
      (¬ IsXPos i ∧ ¬ IsTauPos i ∧ IsZPos i) := by
  have hi := i.2
  unfold IsXPos IsTauPos IsZPos
  unfold outLen at hi
  omega

namespace IsDiff

variable {K : Type*} [Field K] {p : ChartPoint K n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}

/-- **`D R_g D* = 𝒦`**, as an identity of forms: `⟨φ, D R_g D* ψ⟩ = ⟨φ, 𝒦 ψ⟩` for all lists `φ, ψ`.
-/
theorem form_eq_kForm (hD : IsDiff p D) (h2 : (2 : K) ≠ 0) (hpair : PairTangentIso p)
    (hupper : UpperTangentIso p) (hcover : ChartTangentCover p)
    (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzB : (permutationCoxeterSystem n).BruhatLE z a')
    (hzC : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a)
    (φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K) :
    hD.form φ ψ = lpair φ (kForm p.rows ψ) :=
  form_eq_of_parts h2 IsXPos IsTauPos IsZPos outPos_partition
    (B := hD.form) (C := fun φ ψ => lpair φ (kForm p.rows ψ))
    ⟨hD.form_add_left, hD.form_add_right⟩
    ⟨fun φ φ' ψ => lpair_add_left _ _ _, fun φ ψ ψ' => by rw [kForm_add, lpair_add_right]⟩
    (fun φ ψ => by
      rw [hD.form_symm, lpair_comm ψ (kForm p.rows φ), lpair_kForm, ← lpair_add_right,
        kForm_add_kFormAdj])
    (fun _ _ hφ hψ => hD.form_alt_pair hpair hzA hzB hφ hψ)
    (fun _ _ hφ hψ => hD.form_alt_third hupper hzA hzC hφ hψ)
    (fun _ _ hφ hψ => hD.form_mixed hpair hupper hcover hφ hψ)
    (fun φ _ hψ => hD.form_tau hψ φ) φ ψ

end IsDiff

end Counting

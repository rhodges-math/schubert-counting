module

public import SchubertCounting.Paper.CountingIndependenceDiff
public import SchubertCounting.Paper.CountingDifferentialUnit

/-!
# The form `D R_g D*` reduces to zero against a reducing covector

Blocks of size `1` over `𝔽`, at a valued target `g` with strictly Monge values (2.46). Let `η_φ`,
`η_ψ` represent `D*φ`, `D*ψ` (`RepresentsAdj`). In relative target coordinates the covector
`D*φ` has the entries `A_e = ⟨φ, D (g_e E_e)⟩`, i.e. `(η_φ)_{ij} g_{ji} = A_{ji}`
(`btr_mul_single`). Expanding `tr(η_φ R_g η_ψ)` by the target form
`R_g η = (g η)_{≥} g - g (η g)_{>}`, each term with nonzero coefficient is `± A_{ji} B_{kl}` times
the relative coefficient `g_{jl} g_{ki} / (g_{ji} g_{kl})`, which is integral by (2.46)
(`monge_le`). Hence if every `A_e` reduces to zero and every `B_e` is integral,
`tr(η_φ R_g η_ψ)` has positive value (`val_btr_targetForm_pos`). This is the reduction of the
identity `D R_g D* = 𝒦`, with `R_g` integral.
-/

@[expose] public section

namespace Counting

open SeriesFields SeriesFields.IterPuiseux Matrix

variable {n m : ℕ} {ω : LowerPos n → Fin m → ℚ}
  {T : Matrix (Fin n) (Fin n) (IterPuiseux m)}

/-- The value of a lower entry of a valued target. -/
theorem val_target (hT : IsValuedTarget ω T) {r c : Fin n} (h : c ≤ r) :
    val m (T r c) = ((toLex (ω (LowerPos.mk r c h)) : Lex (Fin m → ℚ)) :
      WithTop (Lex (Fin m → ℚ))) := by
  have e := val_of_ne_zero m (hT.2 (LowerPos.mk r c h)).1
  rw [(hT.2 (LowerPos.mk r c h)).2] at e
  exact e

/-- The coefficient `[j ≤ k] - [l < i]` of the term `g_{jl} η_{lk} g_{ki}` in the `(j, i)`
entry of the target form `R_g η`. -/
noncomputable def termCoeff (j i k l : Fin n) : IterPuiseux m :=
  (if j ≤ k then (1 : IterPuiseux m) else 0) - if l < i then 1 else 0

/-- **A term of the target form in relative coordinates**: for an output position `(j, i)` with
`α g_{ji} = A` of positive value, and `β g_{kl} = B` integral whenever `l ≤ k`, the term
`α ([j ≤ k] - [l < i]) g_{jl} β g_{ki}` has positive value. -/
theorem val_term_pos (hM : IsStrictMonge ω) (hT : IsValuedTarget ω T) {i j k l : Fin n}
    (hij : i ≤ j) {α β A B : IterPuiseux m} (hA : α * T j i = A)
    (hApos : 0 < val m A)
    (hB : l ≤ k → β * T k l = B ∧ B ∈ integers m) :
    0 < val m (α * (termCoeff j i k l * (T j l * β * T k i))) := by
  have h0 : (0 : WithTop (Lex (Fin m → ℚ))) < ⊤ := WithTop.coe_lt_top 0
  by_cases hlj : l ≤ j
  swap; · rw [hT.1 j l (not_le.1 hlj)]; simp
  by_cases hik : i ≤ k
  swap; · rw [hT.1 k i (not_le.1 hik)]; simp
  have core : ∀ (hlk : l ≤ k), toLex (ω (LowerPos.mk j i hij) + ω (LowerPos.mk k l hlk)) ≤
      toLex (ω (LowerPos.mk j l hlj) + ω (LowerPos.mk k i hik)) →
      0 < val m (α * (T j l * β * T k i)) := fun hlk hmon => by
    obtain ⟨hB', hBint⟩ := hB hlk
    refine val_pos_of_mul_eq (X := T j i * T k l) (Y := A * B * T j l * T k i)
      (by rw [← hA, ← hB']; ring) ?_
    have hX : val m (T j i * T k l) = ((toLex (ω (LowerPos.mk j i hij)) +
        toLex (ω (LowerPos.mk k l hlk)) : Lex (Fin m → ℚ)) :
          WithTop (Lex (Fin m → ℚ))) := by
      rw [(val _).map_mul, val_target hT hij, val_target hT hlk, WithTop.coe_add]
    have hY : val m (A * B * T j l * T k i) = val m A +
        (val m B + ((toLex (ω (LowerPos.mk j l hlj)) +
          toLex (ω (LowerPos.mk k i hik)) : Lex (Fin m → ℚ)) :
            WithTop (Lex (Fin m → ℚ)))) := by
      rw [(val _).map_mul, (val _).map_mul, (val _).map_mul, val_target hT hlj,
        val_target hT hik, WithTop.coe_add]
      simp only [add_assoc]
    rw [hX, hY]
    have hBv : 0 ≤ val m B := (mem_integers_iff _ B).1 hBint
    calc (((toLex (ω (LowerPos.mk j i hij)) + toLex (ω (LowerPos.mk k l hlk)) :
          Lex (Fin m → ℚ))) : WithTop (Lex (Fin m → ℚ)))
        ≤ ((toLex (ω (LowerPos.mk j l hlj)) + toLex (ω (LowerPos.mk k i hik)) :
          Lex (Fin m → ℚ))) := WithTop.coe_le_coe.2 hmon
      _ < val m A + ((toLex (ω (LowerPos.mk j l hlj)) +
          toLex (ω (LowerPos.mk k i hik)) : Lex (Fin m → ℚ))) :=
          lt_add_of_val_pos hApos _
      _ ≤ val m A + (val m B + ((toLex (ω (LowerPos.mk j l hlj)) +
          toLex (ω (LowerPos.mk k i hik)) : Lex (Fin m → ℚ)))) := by
          gcongr
          exact le_add_of_nonneg_left hBv
  unfold termCoeff
  by_cases hjk : j ≤ k <;> by_cases hli : l < i
  · simp only [hjk, hli, ite_true, sub_self, zero_mul, mul_zero, AddValuation.map_zero]
    exact h0
  · simp only [hjk, hli, ite_true, ite_false, sub_zero, one_mul]
    exact core (hlj.trans hjk) (monge_le hM hij _ hlj hik (Or.inl ⟨hjk, not_lt.1 hli⟩))
  · simp only [hjk, hli, ite_true, ite_false, zero_sub, neg_mul, one_mul, mul_neg,
      AddValuation.map_neg]
    exact core (hli.le.trans hik) (monge_le hM hij _ hlj hik (Or.inr ⟨not_le.1 hjk, hli⟩))
  · simp only [hjk, hli, ite_false, sub_self, zero_mul, mul_zero, AddValuation.map_zero]
    exact h0

/-- The block trace pairing at blocks of size `1`. -/
theorem btr_mul_fin_one {A : Type*} [CommRing A]
    (M N : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) A)) :
    btr (M * N) = ∑ i, ∑ j, M i j 0 0 * N j i 0 0 := by
  simp only [btr, Matrix.trace_fin_one, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_one]

variable {a a' z : Equiv.Perm (Fin n)} (p : ChartPoint (IterPuiseux m) n 1 a a' z)

/-- The entries of the target form `R_g η` at blocks of size `1`. -/
theorem targetForm_fin_one (hpT : p.T = T.map (Matrix.scalar (Fin 1)))
    (η : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) (IterPuiseux m)))
    (j i : Fin n) :
    targetForm p.T η j i 0 0 = ∑ k, ∑ l, termCoeff j i k l * (T j l * η l k 0 0 * T k i) := by
  rw [targetForm_apply_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_one, hpT, Matrix.map_apply, scalar_fin_one_apply, termCoeff]

/-- The entries of a representative of `D*χ` against the relative coordinate variations:
`η_{cr} g_{rc} = ⟨χ, D (g_{rc} E_{rc})⟩`. -/
theorem rep_mul_target
    {D : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) (IterPuiseux m)) →
      Fin (outLen n a a' z) → Matrix (Fin 1) (Fin 1) (IterPuiseux m)}
    {η : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) (IterPuiseux m))}
    {χ : Fin (outLen n a a' z) → Matrix (Fin 1) (Fin 1) (IterPuiseux m)}
    (hχ : RepresentsAdj D η χ) {r c : Fin n} (h : c ≤ r) :
    η c r 0 0 * T r c = lpair χ (D (Matrix.single r c (Matrix.scalar (Fin 1) (T r c)))) := by
  have e := hχ _ (isLowerTri_single (LowerPos.mk r c h) (Matrix.scalar (Fin 1) (T r c)))
  change btr (η * Matrix.single r c (Matrix.scalar (Fin 1) (T r c))) = _ at e
  rw [btr_mul_single, Matrix.trace_fin_one, Matrix.mul_apply, Fin.sum_univ_one,
    scalar_fin_one_apply] at e
  exact e

/-- **`tr(η_φ R_g η_ψ)` reduces to zero**: if the relative entries `⟨φ, D (g_e E_e)⟩` of `D*φ`
have positive value and those of `D*ψ` are integral, then `tr(η_φ R_g η_ψ)` has positive
value. -/
theorem val_btr_targetForm_pos (hM : IsStrictMonge ω) (hT : IsValuedTarget ω T)
    (hpT : p.T = T.map (Matrix.scalar (Fin 1)))
    {D : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) (IterPuiseux m)) →
      Fin (outLen n a a' z) → Matrix (Fin 1) (Fin 1) (IterPuiseux m)}
    {φ ψ : Fin (outLen n a a' z) → Matrix (Fin 1) (Fin 1) (IterPuiseux m)}
    {ηφ ηψ : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) (IterPuiseux m))}
    (hφ : RepresentsAdj D ηφ φ) (hψ : RepresentsAdj D ηψ ψ)
    (hA : ∀ e : LowerPos n, 0 < val m
      (lpair φ (D (Matrix.single e.row e.col (Matrix.scalar (Fin 1) (T e.row e.col))))))
    (hB : ∀ e : LowerPos n,
      lpair ψ (D (Matrix.single e.row e.col (Matrix.scalar (Fin 1) (T e.row e.col)))) ∈
        integers m) :
    0 < val m (btr (ηφ * targetForm p.T ηψ)) := by
  rw [btr_mul_fin_one]
  refine val_sum_pos _ _ fun i _ => val_sum_pos _ _ fun j _ => ?_
  by_cases hij : i ≤ j
  · rw [targetForm_fin_one p hpT, Finset.mul_sum]
    refine val_sum_pos _ _ fun k _ => ?_
    rw [Finset.mul_sum]
    refine val_sum_pos _ _ fun l _ => ?_
    exact val_term_pos hM hT hij (rep_mul_target hφ hij) (hA (LowerPos.mk j i hij))
      fun hlk => ⟨rep_mul_target hψ hlk, hB (LowerPos.mk k l hlk)⟩
  · rw [isLowerTri_targetForm p.lower ηψ j i (not_le.1 hij)]
    simp only [Matrix.zero_apply, mul_zero, AddValuation.map_zero]
    exact WithTop.coe_lt_top 0

end Counting

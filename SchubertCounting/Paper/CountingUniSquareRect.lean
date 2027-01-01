module

public import SchubertCounting.Paper.CountingUniSquareData
public import SchubertCounting.Paper.CountingFoldedDehomogenize

/-! # The coded square data realize Construction 7.36

The table algorithm of Lemma 7.37 computes the tuple from a `FoldedSquareData`, whose
rectangular matrices interpolate on the stretches `γ⁰, γ¹, …` and whose matrices `Q_i(β)` are
written through the cyclic diagonals. This module identifies these objects with those of
Construction 7.36:

* `rectDivSubst_std_eq`: the matrices `H_i` of Construction 7.6 on the first positive powers of
  `γ` equal the interpolation matrices on the powers from `γ⁰` (multiplying all nodes and the
  evaluation point by `γ` does not change a Lagrange value);
* `adjoin_eq_top_of_frob`: an element with `[L : F]` distinct Frobenius conjugates generates `L`;
* `UniSquareData.ofSquare` and `UniSquareData.tuple_ofSquare`: square data with the Frobenius and
  the degrees of Construction 7.36 give a datum of Construction 7.36 with the same tuple.
-/

@[expose] public section

namespace Counting

open Matrix Module Polynomial

noncomputable section

section Rect

variable {k : Type*} [Field k] {m b h : ℕ}

private theorem std_in (γ : k) (r : Fin (rectDivStd m b h).bc) :
    rectDivIn (rectDivStd m b h) γ r = γ * foldedNodes γ 0 b r := by
  change γ ^ (1 + r.val) = γ * γ ^ (0 + r.val)
  rw [zero_add, add_comm, pow_succ']

private theorem std_out (γ : k) (r : Fin (rectDivStd m b h).br) :
    rectDivOut (rectDivStd m b h) γ r = γ * foldedNodes γ b h r := by
  change γ ^ (1 + b + r.val) = γ * γ ^ (b + r.val)
  rw [← pow_succ']
  congr 1
  omega

private theorem std_priv (γ : k) (i : Fin m) (u : Fin ((rectDivStd m b h).privLen i)) :
    rectDivPriv (rectDivStd m b h) γ i u = γ * foldedNodes γ (b + i.succ.val * h) h u := by
  change γ ^ (1 + b + h + i.val * h + u.val) = γ * γ ^ (b + i.succ.val * h + u.val)
  rw [← pow_succ', Fin.val_succ]
  congr 1
  ring

/-- The matrices `H_i` of Construction 7.6 on the stretches `rectDivStd m b h` (first positive
powers of `γ`) are the interpolation matrices `foldedRectFamily` on the powers from `γ⁰`. -/
theorem rectDivSubst_std_eq (γ : k) (hγ : γ ≠ 0) (hL : (rectDivStd m b h).Distinct γ)
    (i : Fin m) :
    rectDivSubst (rectDivStd m b h) γ i = foldedRectFamily (l := m) (b := b) (h := h) γ i := by
  let x := foldedNodes γ 0 b
  let y := foldedNodes γ (b + i.succ.val * h) h
  let z := foldedNodes γ b h
  have hn (p : Fin (b + h)) : rectDivNodes (rectDivStd m b h) γ i p = γ * Fin.append x y p := by
    refine Fin.addCases (fun r => ?_) (fun u => ?_) p
    · rw [Fin.append_left]
      exact (Fin.append_left _ _ r).trans (std_in γ r)
    · rw [Fin.append_right]
      exact (Fin.append_right _ _ u).trans (std_priv γ i u)
  have hinj : Function.Injective (Fin.append x y) := by
    intro p q hpq
    apply rectDivNodes_injective hL i
    rw [hn, hn, hpq]
  refine Matrix.ext fun (r : Fin h) (j : Fin b) => ?_
  let c := foldedCoeffs (E := k) x y (Pi.single j 1)
  let f : k[X] := ∑ t : Fin (b + h), C (c t * γ⁻¹ ^ t.val) * X ^ t.val
  have hf (w : k) : f.eval (γ * w) = foldedEval w c := by
    simp only [f, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, foldedEval,
      Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hu : γ⁻¹ ^ t.val * γ ^ t.val = 1 := by rw [← mul_pow, inv_mul_cancel₀ hγ, one_pow]
    calc c t * γ⁻¹ ^ t.val * (γ * w) ^ t.val = c t * (γ⁻¹ ^ t.val * γ ^ t.val) * w ^ t.val := by
          ring
      _ = w ^ t.val * c t := by rw [hu]; ring
  have hLag : f = rectDivLagrange (rectDivStd m b h) γ i j := by
    apply rectDivLagrange_unique hL i j f (degree_sum_fin_lt _)
    · intro r'
      have e1 : rectDivIn (rectDivStd m b h) γ r' = γ * x r' := std_in γ r'
      rw [e1, hf]
      exact (foldedCoeffs_on_input x y hinj _ r').trans (Pi.single_apply j 1 r')
    · intro u
      have e2 : rectDivPriv (rectDivStd m b h) γ i u = γ * y u := std_priv γ i u
      rw [e2, hf]
      exact foldedCoeffs_on_private x y hinj _ u
  have hcol : foldedRect x y z r j = foldedEval (z r) c := by
    have hc := congrFun (foldedRect_mulVec (E := k) x y z (Pi.single j 1)) r
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hc
  change (rectDivLagrange (rectDivStd m b h) γ i j).eval (rectDivOut (rectDivStd m b h) γ r) =
    foldedRect x y z r j
  have e3 : rectDivOut (rectDivStd m b h) γ r = γ * z r := std_out γ r
  rw [← hLag, e3, hf, hcol]

end Rect

/-- An element with `n = [L : F]` pairwise distinct Frobenius conjugates generates `L` over `F`. -/
theorem adjoin_eq_top_of_frob {F L : Type} [Field F] [Fintype F] [Field L] [Finite L]
    [Algebra F L] (α : L) {n : ℕ} (hn : n = finrank F L)
    (h : Function.Injective fun p : Fin n => (UniSquareData.frob F L ^ p.val) α) :
    IntermediateField.adjoin F {α} = ⊤ := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_finite
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hsub : (Finset.univ.image fun p : Fin n => (UniSquareData.frob F L ^ p.val) α) ⊆
      ((minpoly F α).map (algebraMap F L)).roots.toFinset := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
      IsRoot.def, eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin] at hcard
  have h2 := (Multiset.toFinset_card_le _).trans
    (card_roots' ((minpoly F α).map (algebraMap F L)))
  rw [natDegree_map] at h2
  apply IntermediateField.eq_of_le_of_finrank_le le_top
  rw [IntermediateField.finrank_top', ← hn, IntermediateField.adjoin.finrank hint]
  omega

namespace UniSquareData

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M] {s l d : ℕ}

/-- The datum of Construction 7.36 carried by square data with the parameters, degrees,
generators and stretch generator of Construction 7.36. -/
def ofSquare (T : FoldedSquareData (K := F) (L := L) (M := M) s (l + 1))
    (hm : T.m + 1 = foldedCycle s (l + 1))
    (hF : finrank K F = foldedWorkingDegree (Fintype.card K) s (l + 1))
    (hL : finrank F L = T.m + 1) (hM : finrank F M = foldedOrbitCount s (l + 1))
    (hγ : foldedStretchLimit s (l + 1) < orderOf T.γ)
    (hα : IntermediateField.adjoin F {T.α} = ⊤) (hβ : IntermediateField.adjoin F {T.β} = ⊤)
    (u : Basis (Fin d) K M) : UniSquareData K F L M s l where
  m := T.m
  m_succ := hm
  degF := hF
  degL := hL
  degM := hM
  γ := T.γ
  γ_order := hγ
  α := T.α
  α_gen := hα
  β := T.β
  β_gen := hβ
  d := d
  basis := u

variable [Fintype F] [Finite L]

/-- When the square data use the Frobenius `Frob_F`, the matrices `Q_i(β)` of the datum are the
homogeneous matrices of the square data. -/
theorem homog_ofSquare (T : FoldedSquareData (K := F) (L := L) (M := M) s (l + 1))
    (hm hF hL hM hγ hα hβ) (u : Basis (Fin d) K M) (hσ : T.σ = frob F L) (i : Fin (l + 1)) :
    (ofSquare T hm hF hL hM hγ hα hβ u).homog i = T.homogeneous i := by
  obtain ⟨b, m, q, γ, α, β, σ, τ, gap, large, order_bound, distinct_α, σ_pow, τ_extends, β_ne,
    distinct_β, orbit_bound⟩ := T
  change σ = frob F L at hσ
  subst hσ
  change m + 1 = foldedCycle s (l + 1) at hm
  change foldedStretchLimit s (l + 1) < orderOf γ at hγ
  have hb : b = foldedInputCount s (l + 1) := by
    symm
    rw [foldedInputCount, ← hm, gap, foldedGap, Nat.add_sub_cancel]
  subst hb
  have hpos : 0 < orderOf γ := by omega
  have hγ0 : γ ≠ 0 := (orderOf_pos_iff.mp hpos).isUnit.ne_zero
  have hD : (rectDivStd (l + 1) (foldedInputCount s (l + 1)) (m + 1)).Distinct γ := by
    apply rectDivStd_distinct
    unfold foldedStretchLimit at hγ
    rw [hm, add_comm]
    exact hγ
  refine Matrix.ext fun p r => ?_
  change Polynomial.eval₂ (algebraMap L M) β (C (foldedConjugate (frob F L) α
      (foldedPadded (rectDivSubst (rectDivStd (l + 1) (foldedInputCount s (l + 1)) (m + 1)) γ i))
      p r) * (if p < r then X else 1)) =
    algebraMap L M (cycV1 (frob F L) (fun p => foldedConjugate (frob F L) α
      (foldedPadded (foldedRectFamily (b := foldedInputCount s (l + 1)) (h := m + 1) γ i))
      p 0) p r) * (if p < r then β else 1)
  rw [rectDivSubst_std_eq γ hγ0 hD i, ← foldedConjugate_eq_cycV1 (frob F L) α distinct_α σ_pow]
  split_ifs <;> simp only [eval₂_mul, eval₂_C, eval₂_X, mul_one] <;> rfl

/-- The normalized matrices of the datum are those of the square data. -/
theorem affine_ofSquare (T : FoldedSquareData (K := F) (L := L) (M := M) s (l + 1))
    (hm hF hL hM hγ hα hβ) (u : Basis (Fin d) K M) (hσ : T.σ = frob F L) :
    (ofSquare T hm hF hL hM hγ hα hβ u).affine = T.affine := by
  funext i
  change (ofSquare T hm hF hL hM hγ hα hβ u).homog i.succ *
      Ring.inverse ((ofSquare T hm hF hL hM hγ hα hβ u).homog 0) =
    T.homogeneous i.succ * Ring.inverse (T.homogeneous 0)
  rw [homog_ofSquare T hm hF hL hM hγ hα hβ u hσ, homog_ofSquare T hm hF hL hM hγ hα hβ u hσ]
  rfl

/-- The tuple of the datum is the restriction of scalars of the normalized square data. -/
theorem tuple_ofSquare (T : FoldedSquareData (K := F) (L := L) (M := M) s (l + 1))
    (hm hF hL hM hγ hα hβ) (u : Basis (Fin d) K M) (hσ : T.σ = frob F L) :
    (ofSquare T hm hF hL hM hγ hα hβ u).tuple = fun i => regularSubMatrix u (T.affine i) := by
  funext i
  change regularSubMatrix u ((ofSquare T hm hF hL hM hγ hα hβ u).affine i) = _
  rw [affine_ofSquare T hm hF hL hM hγ hα hβ u hσ]
  rfl

end UniSquareData

end

end Counting

module

public import SchubertCounting.Paper.CountingAnchorBlockLemma

/-!
# Decoding the orders of Theorem 6.12 (proof of Theorem 6.16)

Apply Theorem 6.12 to the pencil of Lemma 6.10 with the integer exponents `a_i = λ(W_i)`, the
column `σ_a` and the rows `ρ_p`. By Corollary 6.13, decoding each returned order gives
`min_{b,c} ν([ρ_p A(qZ)⁻¹ σ_a]_{bc})`.

* `blockOrder`: the order `ord_π(ρ_p A(π^a Z)⁻¹ σ_a)` returned by Theorem 6.12.
* `blkDecode`: the inverse of the packing, with `+∞` for a zero block.
* `decode_blockOrder`: the decoded order is `min_{b,c} ν([ρ_p A(qZ)⁻¹ σ_a]_{bc})`.
-/

@[expose] public section

namespace Counting.AnchorBlock

open CentralMultivar GaussSeries Incidence Matrix SkewFields VectorValuation OrderPrice
  BruhatIntervals.TypeA

noncomputable section

variable {n : ℕ} {u v w : Equiv.Perm (Fin n)} {k : Type} [Field k] {h : ℕ}

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "TF" => TensorGenField k (Fin g) (Fin r) h h
local notation "Ix" => ((Fin (blockSize u v w) × Fin h) × Fin h)
local notation "Ox" => ((Unit × Fin h) × Fin h)
local notation "Lbl" => Label n d

/-- **The returned order** `ord_π(ρ_p A(π^a Z)⁻¹ σ_a)` of Theorem 6.12. -/
def blockOrder (A : (Matrix Ix Ix (Laur TF))ˣ) (p : LowerPos n) (a : AllowedPos ζ) :
    WithTop ℤ :=
  Finset.univ.inf fun ij : Ox × Ox => ordL (FixedJoin.scalarTensorOutput
    (algebraMap k TF ∘ blockRow u v w k p) (algebraMap k TF ∘ blockColumn u v w k a) (A⁻¹).val
    ij.1 ij.2)

/-- **Decoding** an order: `+∞` stays, and a finite order is read back by `unpack`. -/
def blkDecode (N : ℕ) (D β T : ℤ) (o : WithTop ℤ) : WithTop (Lex (Fin N → ℚ)) :=
  o.map (unpack N D β T)

/-- **The decoded order is `min_{b,c} ν([ρ_p A(qZ)⁻¹ σ_a]_{bc})`** (Corollary 6.13), for the
Gauss valuation `ν` with `ν(q_i) = W_i`. -/
theorem decode_blockOrder (L : Lbl) {N : ℕ} (W : Fin d → Lex (Fin N → ℚ)) {D R β : ℤ}
    (hD : 0 < D) (hR : 0 ≤ R) (hβ : β = 2 * (2 * (blockSize u v w * h * h : ℕ) * R) + 1)
    (hW : ∀ l, IntDigits D R (ofLex (W (blkVar u v w l)))) (cost : Fin d → ℤ)
    (hcost : ∀ x, (cost x : ℚ) = pack N D β (W x)) (A : (Matrix Ix Ix (Laur TF))ˣ)
    (hA : A.val = FixedJoin.scalarOrdinarySquare (blockCoeffs u v w k (anchorObs ζ L))
      (cost ∘ blkVar u v w) h h) (Q : (Matrix Ix Ix (Frac TF (Fin d)))ˣ)
    (hQ : Q.val = qSquare k h (blkVar u v w) (blockCoeffs u v w k (anchorObs ζ L)))
    (p : LowerPos n) (a : AllowedPos ζ) :
    blkDecode N D β (2 * (blockSize u v w * h * h : ℕ) * R) (blockOrder A p a) =
      Finset.univ.inf fun ij : Ox × Ox => fractionGaussValue (gaussCosts W)
        (qOutput k h (blockRow u v w k p) (blockColumn u v w k a) (Q⁻¹).val ij.1 ij.2) := by
  obtain ⟨hmap, hdig⟩ := vectorValuation_order (blockCoeffs u v w k (anchorObs ζ L)) hD hR hβ
    W hW cost hcost A hA Q hQ (blockRow u v w k p) (blockColumn u v w k a)
  change WithTop.map _ (blockOrder A p a) = _ at hmap
  cases hν : (Finset.univ.inf fun ij : Ox × Ox => fractionGaussValue (gaussCosts W)
      (qOutput k h (blockRow u v w k p) (blockColumn u v w k a) (Q⁻¹).val ij.1 ij.2))
      using WithTop.recTopCoe with
  | top =>
    rw [hν, WithTop.map_top] at hmap
    have h0 : blockOrder A p a = ⊤ := by
      cases ho : blockOrder A p a using WithTop.recTopCoe with
      | top => rfl
      | coe o =>
        rw [ho, WithTop.map_coe] at hmap
        exact absurd hmap WithTop.coe_ne_top
    rw [blkDecode, h0, WithTop.map_top]
  | coe γ =>
    rw [hν, WithTop.map_coe] at hmap
    obtain ⟨o, ho⟩ : ∃ o : ℤ, blockOrder A p a = ↑o := by
      cases ho : blockOrder A p a using WithTop.recTopCoe with
      | top =>
        rw [ho, WithTop.map_top] at hmap
        exact absurd hmap.symm WithTop.coe_ne_top
      | coe o => exact ⟨o, rfl⟩
    rw [ho, WithTop.map_coe, WithTop.coe_eq_coe] at hmap
    rw [blkDecode, ho, WithTop.map_coe, WithTop.coe_eq_coe]
    choose c hc hcT using hdig γ hν
    exact unpack_pack hD (by positivity) hβ c hcT hc o hmap

end

end Counting.AnchorBlock

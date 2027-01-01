module

public import SchubertCounting.Paper.CountingOpTransferIncidence
public import SchubertCounting.Paper.CountingSpecDefs

/-! # The generic operator data of Proposition 5.36

The coordinates of `q` and the entries of the matrices `𝐗 = (𝐗_i)`, `𝐘 = (𝐘_j)` and
`T = (T_a)_{a ∈ 𝒜}` are independent indeterminates over `K`. Here the anchors are indexed by the
allowed positions through `anchorRows`, as for `𝓜_𝒜`.

* `OpVar`: the indeterminates, `opField K`: the field `K(q, 𝐗, 𝐘, T)`.
* `genQ`, `genX`, `genY`, `genT`: the generic `q`, `𝐗_i`, `𝐘_j` and `T_a`.
* `opCosts ω L`: `ν(q) = Val_ω(L)`, `ν((T_a)_ij) = ω_a`, and `0` on the entries of `𝐗` and `𝐘`;
  `lexGauss (opCosts ω L)` is the Gauss valuation `ν : K(q, 𝐗, 𝐘, T)^× → ℚ^b` of
  Proposition 5.36; the entries of `𝐗` and `𝐘` have value `0`, so it is trivial on `K(𝐗, 𝐘)`.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w

/-- The indeterminates of `K(q, 𝐗, 𝐘, T)`: the entries of the `𝐗_i`, the entries of the `𝐘_j`,
the coordinates of `q`, and the entries of the `T_a`. -/
abbrev OpVar := (Fin (paramCount α ζ) × (Fin h × Fin h)) ⊕
  (Fin (paramCount α′ ζ) × (Fin h × Fin h)) ⊕ Fin (numParams α α′ ζ) ⊕
  (AllowedPos ζ × (Fin h × Fin h))

/-- The field `K(q, 𝐗, 𝐘, T)`. -/
abbrev opField (K : Type*) [Field K] := FractionRing (MvPolynomial (OpVar u v w h) K)

variable (K : Type*) [Field K]

/-- An indeterminate of `K(q, 𝐗, 𝐘, T)`. -/
def opVar (x : OpVar u v w h) : opField u v w h K :=
  algebraMap (MvPolynomial (OpVar u v w h) K) _ (X x)

/-- The generic `q`. -/
def genQ (i : Fin (numParams α α′ ζ)) : opField u v w h K := opVar u v w h K (.inr (.inr (.inl i)))

/-- The generic `𝐗_i`. -/
def genX (i : Fin (paramCount α ζ)) : Matrix (Fin h) (Fin h) (opField u v w h K) :=
  fun b c => opVar u v w h K (.inl (i, (b, c)))

/-- The generic `𝐘_j`. -/
def genY (j : Fin (paramCount α′ ζ)) : Matrix (Fin h) (Fin h) (opField u v w h K) :=
  fun b c => opVar u v w h K (.inr (.inl (j, (b, c))))

/-- The generic `T_a`, indexed by the allowed position matched with the anchor `a`. -/
def genT (f : AllowedPos ζ) : Matrix (Fin h) (Fin h) (opField u v w h K) :=
  fun b c => opVar u v w h K (.inr (.inr (.inr (f, (b, c)))))

variable {b : ℕ}

/-- The values `ν(q) = Val_ω(L)`, `ν((T_a)_ij) = ω_a`, and `0` on the entries of `𝐗`, `𝐘`. -/
def opCosts (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams α α′ ζ)) :
    OpVar u v w h → Fin b → ℚ :=
  Sum.elim 0 (Sum.elim 0 (Sum.elim (L.values ω) fun x => ω (anchorRows ζ L x.1)))

end

end Counting.OpTransfer

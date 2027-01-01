module

public import SchubertCounting.Paper.CountingFoldedRowData
public import Mathlib.LinearAlgebra.Lagrange

/-! # The rectangular substitution

Construction 7.6. For `ℓ, s ≥ 1` put `e = 2ℓ²s`, take `h > s e` and `b = h - e`. A central
element `γ` of multiplicative order greater than `(ℓ + 1) h + b` gives pairwise disjoint
stretches of consecutive powers of `γ`: the input stretch `α` of length `b` at the powers
`0, …, b - 1`, the output stretch `β` of length `h` after it, and the private stretches
`S₁, …, S_ℓ` of length `h` after that. The collection `𝒮` is indexed by
`Option (Fin (ℓ + 1))`: `none` is the input stretch, `some 0` the output stretch and
`some (i + 1)` the private stretch `S_{i+1}`.

The Lagrange basis polynomial `L_{i,j}` has degree below `b + h`, takes the value `δ_{jr}` at
`α_r` and vanishes on `S_i`; the matrix `Hᵢ` has entries `(Hᵢ)_{rj} = L_{i,j}(β_r)`. It is the
folded rectangular matrix `foldedRectFamily γ i`, and it is injective.
-/

@[expose] public section

namespace Counting

open Matrix Polynomial

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {b h l s : ℕ}

/-- The gap `e = 2ℓ²s` between the output and input lengths. -/
def rectGap (l s : ℕ) : ℕ := 2 * l * l * s

/-- The input stretch `α = (γ⁰, …, γ^{b-1})`. -/
def rectInStretch (γ : k) (b : ℕ) : Fin b → k := foldedNodes γ 0 b

/-- The output stretch `β = (γ^b, …, γ^{b+h-1})`. -/
def rectOutput (γ : k) (b h : ℕ) : Fin h → k := foldedNodes γ b h

/-- The private stretch `S_{i+1}`, of length `h`, starting at `γ^{b + (i+1) h}`. -/
def rectPrivate (γ : k) (b h : ℕ) (i : Fin l) : Fin h → k :=
  foldedNodes γ (b + i.succ.val * h) h

/-- The collection `𝒮` of stretches: input (`none`), output (`some 0`), and the private
stretches (`some (i + 1)`). -/
def rectStretches (γ : k) (b h : ℕ) (S : Option (Fin (l + 1))) :
    Fin (foldedBandLength b h S) → k :=
  foldedNodes γ (foldedBandStart b h S) (foldedBandLength b h S)

/-- The `b + h` interpolation nodes for the private stretch `S_{i+1}`: the input stretch
followed by `S_{i+1}`. -/
def rectInterpNodes (γ : k) (b h : ℕ) (i : Fin l) : Fin (b + h) → k :=
  Fin.append (rectInStretch γ b) (rectPrivate γ b h i)

/-- The Lagrange basis polynomial `L_{i,j}` at the nodes of `α` and `S_i`. -/
noncomputable def rectLagrange (γ : k) (b h : ℕ) (i : Fin l) (j : Fin b) : k[X] :=
  Lagrange.basis Finset.univ (rectInterpNodes γ b h i) (Fin.castAdd h j)

/-- The rectangular matrix `Hᵢ ∈ Mat_{h×b}(k)`, `(Hᵢ)_{rj} = L_{i,j}(β_r)`. -/
noncomputable def rectSubst (γ : k) (b h : ℕ) (i : Fin l) : Matrix (Fin h) (Fin b) k :=
  Matrix.of fun r j => (rectLagrange γ b h i j).eval (rectOutput γ b h r)

/-- The lengths of Construction 7.6 satisfy the hypotheses `(1 - 1/s) h < b ≤ h` of
Lemma 7.2. -/
theorem rectGap_width (hs : 0 < s) (hh : s * rectGap l s < h) :
    (1 - 1 / (s : ℚ)) * h < (h - rectGap l s : ℕ) ∧ h - rectGap l s ≤ h := by
  refine ⟨?_, Nat.sub_le _ _⟩
  set e := rectGap l s
  have heh : e ≤ h := (Nat.le_mul_of_pos_left e hs).trans hh.le
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have hhQ : (s : ℚ) * e < h := by exact_mod_cast hh
  have hlt : (e : ℚ) < h / s := by rw [lt_div_iff₀ hsQ]; linarith
  rw [Nat.cast_sub heh]
  have he : (1 - 1 / (s : ℚ)) * h = h - h / s := by ring
  rw [he]
  linarith

/-- The lengths of Construction 7.6 satisfy `h = b + 2ℓ²s`. -/
theorem rectGap_add (hs : 0 < s) (hh : s * rectGap l s < h) :
    h = (h - rectGap l s) + 2 * l * l * s := by
  have heh : rectGap l s ≤ h := (Nat.le_mul_of_pos_left _ hs).trans hh.le
  unfold rectGap at heh ⊢
  omega

/-- All `(ℓ + 1) h + b` points of the stretches in `𝒮` are pairwise distinct. -/
theorem rectStretches_injective (γ : k) (hγ : b + (l + 1) * h ≤ orderOf γ) :
    Function.Injective (fun w : (S : Option (Fin (l + 1))) × Fin (foldedBandLength b h S) =>
      rectStretches γ b h w.1 w.2) := by
  have hw := foldedBandWindows_inj (b := b) (h := h) (l := l) (t := 1) γ one_pos hγ
  rintro ⟨S, u⟩ ⟨T, v⟩ he
  have he' := @hw ⟨S, ⟨u.val, by omega⟩⟩ ⟨T, ⟨v.val, by omega⟩⟩ he
  have hST : S = T := congrArg Sigma.fst he'
  subst hST
  have huv : u = v := Fin.ext (congrArg (fun w => w.2.val) he')
  subst huv
  rfl

/-- The interpolation nodes `α` and `S_i` are pairwise distinct. -/
theorem rectInterpNodes_injective (γ : k) (hγ : b + (l + 1) * h ≤ orderOf γ) (i : Fin l) :
    Function.Injective (rectInterpNodes γ b h i) :=
  foldedBandInterp_inj γ hγ i.succ

section Lagrange

variable (γ : k) (i : Fin l)

/-- `L_{i,j}(α_r)` is `1` for `r = j` and `0` otherwise. -/
theorem rectLagrange_input (hγ : b + (l + 1) * h ≤ orderOf γ) (j r : Fin b) :
    (rectLagrange γ b h i j).eval (rectInStretch γ b r) = if r = j then 1 else 0 := by
  have hinj := (rectInterpNodes_injective γ hγ i).injOn
    (s := ((Finset.univ : Finset (Fin (b + h))) : Set (Fin (b + h))))
  have hr : rectInStretch γ b r = rectInterpNodes γ b h i (Fin.castAdd h r) := by
    simp [rectInterpNodes]
  rw [hr, rectLagrange]
  split_ifs with hrj
  · subst hrj
    exact Lagrange.eval_basis_self hinj (Finset.mem_univ _)
  · exact Lagrange.eval_basis_of_ne (fun he => hrj (Fin.castAdd_injective _ _ he).symm)
      (Finset.mem_univ _)

/-- `L_{i,j}` vanishes on the private stretch `S_i`. -/
theorem rectLagrange_private (j : Fin b) (r : Fin h) :
    (rectLagrange γ b h i j).eval (rectPrivate γ b h i r) = 0 := by
  have hr : rectPrivate γ b h i r = rectInterpNodes γ b h i (Fin.natAdd b r) := by
    simp [rectInterpNodes]
  rw [hr, rectLagrange]
  refine Lagrange.eval_basis_of_ne (fun he => ?_) (Finset.mem_univ _)
  have hv := congrArg Fin.val he
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- `L_{i,j}` has degree below `b + h`. -/
theorem rectLagrange_degree (hγ : b + (l + 1) * h ≤ orderOf γ) (j : Fin b) :
    (rectLagrange γ b h i j).degree < ↑(b + h) := by
  have hinj := (rectInterpNodes_injective γ hγ i).injOn
    (s := ((Finset.univ : Finset (Fin (b + h))) : Set (Fin (b + h))))
  rw [rectLagrange, Lagrange.degree_basis hinj (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  have hj := j.isLt
  exact_mod_cast (show b + h - 1 < b + h by omega)

/-- The interpolant `fᵢ = ∑ⱼ vⱼ L_{i,j}` has degree below `b + h`, takes the values `v` on
the input stretch and vanishes on `S_i`. -/
theorem rectLagrange_interp (hγ : b + (l + 1) * h ≤ orderOf γ) (v : Fin b → k) :
    (∑ j, v j • rectLagrange γ b h i j).degree < ↑(b + h) ∧
      (∀ r, (∑ j, v j • rectLagrange γ b h i j).eval (rectInStretch γ b r) = v r) ∧
      ∀ r, (∑ j, v j • rectLagrange γ b h i j).eval (rectPrivate γ b h i r) = 0 := by
  refine ⟨?_, fun r => ?_, fun r => ?_⟩
  · rw [← mem_degreeLT]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (mem_degreeLT.mpr (rectLagrange_degree γ i hγ j))
  · simp only [eval_finsetSum, eval_smul, rectLagrange_input γ i hγ, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp [eval_finsetSum, rectLagrange_private γ i]

end Lagrange

end Counting

module

public import SchubertCounting.Paper.CountingLinearizeEval

/-! # Solutions of `Lin(Σ)` and the free entries of `S`

Let `L_F`, `L_G` be given by ordered factorizations (6.1) with all positions below the
diagonal. A solution of `Lin(Σ)` determines `S = L_F⁻¹ g L_G ∈ im(pr_w)` by the prescribed zeros,
and its free entries `s = lex_{I_w}(S)` solve `Inc^𝔄_𝒜(s) = T`; conversely, such an `s` gives the
solution with `g = L_F S L_G⁻¹` and the intermediate entries computed as in Construction 6.4.

* `lowerOf g`: the lower triangular matrix with entries `g`.
* `freeOf`: the free entries `lex_{I_w}(L_F⁻¹ g L_G)` of a solution.
* `isSol_run`: the solution attached to `s`.
* `free_of_isSol`: the free entries of a solution solve `Inc^𝔄_𝒜(s) = T`, and the solution is the
  one attached to them.
* `incA_injective`: `Inc^𝔄` is injective.
-/

@[expose] public section

namespace Counting.Linearize

open Matrix Incidence IncMap

noncomputable section

variable {n mF mG : ℕ} {𝔄 : Type*} [Ring 𝔄]

/-- The lower triangular matrix with lower triangular entries `g`. -/
def lowerOf (g : LowerPos n → 𝔄) : Matrix (Fin n) (Fin n) 𝔄 :=
  fun i j => if h : j ≤ i then g (LowerPos.mk i j h) else 0

/-- `lowerOf g` is lower triangular. -/
theorem lowerOf_lower (g : LowerPos n → 𝔄) : ∀ r c, r < c → lowerOf g r c = 0 := by
  intro r c h
  rw [lowerOf, dite_eq_right (fun h' => absurd h' (not_le.mpr h))]

/-- The entry of `lowerOf g` at a lower triangular position `p` is `g_p`. -/
theorem lowerOf_apply_pos (g : LowerPos n → 𝔄) (p : LowerPos n) :
    lowerOf g p.row p.col = g p := by
  rw [lowerOf, dite_eq_left p.col_le_row]
  rfl

/-- The lower triangular entries of `lowerOf g` are `g`. -/
theorem lowerEntries_lowerOf (g : LowerPos n → 𝔄) : lowerEntries (lowerOf g) = g :=
  funext (lowerOf_apply_pos g)

variable {z : Equiv.Perm (Fin n)}

/-- A lower triangular matrix vanishing outside `I_w` is the matrix with free entries at `I_w`
given by its entries. -/
theorem supportedMatrix_of_zero (S : Matrix (Fin n) (Fin n) 𝔄) (hS : ∀ r c, r < c → S r c = 0)
    (hz : ∀ p : ZeroPos z, S p.1.row p.1.col = 0) :
    supportedMatrix (fun f : AllowedPos z => S f.1.row f.1.col) = S := by
  ext i j
  rcases lt_or_ge i j with hij | hji
  · rw [supportedMatrix_lower _ hij, hS i j hij]
  by_cases hw : z.symm i ≤ z.symm j
  · exact supportedMatrix_apply_allowed (fun f : AllowedPos z => S f.1.row f.1.col)
      ⟨LowerPos.mk i j hji, hw⟩
  · have h := supportedMatrix_perm_upper (fun f : AllowedPos z => S f.1.row f.1.col)
      (not_le.mp hw)
    simp only [Equiv.apply_symm_apply] at h
    rw [h]
    exact (hz ⟨LowerPos.mk i j hji, hw⟩).symm

/-- The free entries `lex_{I_w}(L_F⁻¹ g L_G)` of values `v` of the unknowns. -/
def freeOf (LF LG : Matrix (Fin n) (Fin n) 𝔄) {mF mG : ℕ} (U : List (Upd n mF mG))
    (v : Unk U → 𝔄) : AllowedPos z → 𝔄 :=
  fun f => (Ring.inverse LF * lowerOf (fun p => v (.inl p)) * LG) f.1.row f.1.col

variable {K : Type*} [Field K] [Algebra K 𝔄]
  {F : Fin mF → Fin n × Fin n} {G : Fin mG → Fin n × Fin n} {x : Fin mF → 𝔄} {y : Fin mG → 𝔄}

/-- `Inc^𝔄 s` is the list of lower triangular entries of `L_F S L_G⁻¹`. -/
theorem incA_eq_lowerEntries (LF LG : Matrix (Fin n) (Fin n) 𝔄) (s : AllowedPos z → 𝔄) :
    incA K 𝔄 z LF LG s = lowerEntries (LF * supportedMatrix s * Ring.inverse LG) := rfl

private theorem mul_cancel_sides {LF LG M : Matrix (Fin n) (Fin n) 𝔄} (hF : IsUnit LF)
    (hG : IsUnit LG) :
    Ring.inverse LF * (LF * M * Ring.inverse LG) * LG = M ∧
      LF * (Ring.inverse LF * M * LG) * Ring.inverse LG = M := by
  constructor
  · rw [show Ring.inverse LF * (LF * M * Ring.inverse LG) * LG =
        (Ring.inverse LF * LF) * M * (Ring.inverse LG * LG) by simp only [Matrix.mul_assoc],
      Ring.inverse_mul_cancel _ hF, Ring.inverse_mul_cancel _ hG, Matrix.one_mul, Matrix.mul_one]
  · rw [show LF * (Ring.inverse LF * M * LG) * Ring.inverse LG =
        (LF * Ring.inverse LF) * M * (LG * Ring.inverse LG) by simp only [Matrix.mul_assoc],
      Ring.mul_inverse_cancel _ hF, Ring.mul_inverse_cancel _ hG, Matrix.one_mul, Matrix.mul_one]

/-- **The solution attached to free entries `s`**: `g = L_F S L_G⁻¹` with the intermediate
entries of Construction 6.4 solves `Lin(Σ)` with anchor values `T = Inc^𝔄_𝒜(s)`. -/
theorem isSol_run (hF : ∀ i, (F i).2 < (F i).1) (hG : ∀ j, (G j).2 < (G j).1)
    (I : AllowedPos z → LowerPos n) (s : AllowedPos z → 𝔄) :
    IsSol x y I (upds F G) (incAOn K 𝔄 z (facProd F x) (facProd G y) I s)
      (run x y (upds F G) (incA K 𝔄 z (facProd F x) (facProd G y) s)) := by
  have hF' := isLowerUni_facProd hF x
  have hG' := isLowerUni_facProd hG y
  funext e
  rcases e with (f | k) | p
  · rfl
  · change run x y _ _ (.inr k) - _ + _ = 0
    rw [run_upd]
    abel
  · change run x y _ _ (hold _ _ _) = 0
    rw [run_hold_length, incA_eq_lowerEntries,
      foldl_upds hF hG (facProd F x * supportedMatrix s * Ring.inverse (facProd G y))
      (lower_mul (lower_mul hF'.1 (fun _ _ h => supportedMatrix_lower s h))
        (lowerUni_ringInverse hG').1),
      (mul_cancel_sides (isUnit_lowerUni hF') (isUnit_lowerUni hG')).1]
    have h := supportedMatrix_perm_upper s (not_le.mp p.2)
    simp only [Equiv.apply_symm_apply] at h
    exact h

/-- **The free entries of a solution.** If `v` solves `Lin(Σ)` with anchor values `T`, then
`S = L_F⁻¹ g L_G` vanishes outside `I_w`, its free entries `s` satisfy `Inc^𝔄_𝒜(s) = T` and
`Inc^𝔄(s) = lex(g)`, and `v` is the solution attached to `s`. -/
theorem free_of_isSol (hF : ∀ i, (F i).2 < (F i).1) (hG : ∀ j, (G j).2 < (G j).1)
    (I : AllowedPos z → LowerPos n) (T : AllowedPos z → 𝔄) (v : Unk (upds F G) → 𝔄)
    (hv : IsSol x y I (upds F G) T v) :
    (∀ p : ZeroPos z, (Ring.inverse (facProd F x) * lowerOf (fun p => v (.inl p)) *
        facProd G y) p.1.row p.1.col = 0) ∧
      incAOn K 𝔄 z (facProd F x) (facProd G y) I (freeOf (facProd F x) (facProd G y) _ v) = T ∧
      incA K 𝔄 z (facProd F x) (facProd G y) (freeOf (facProd F x) (facProd G y) _ v) =
        (fun p => v (.inl p)) ∧
      v = run x y (upds F G) (fun p => v (.inl p)) := by
  have hF' := isLowerUni_facProd hF x
  have hG' := isLowerUni_facProd hG y
  have hupd : UpdEqs x y (upds F G) v := by
    intro k
    have h := congrFun hv (.inl (.inr k))
    change v (.inr k) - _ + _ = 0 at h
    rw [← sub_eq_zero, ← h]
    abel
  have hrun := eq_run_of_updEqs _ v hupd
  set g : LowerPos n → 𝔄 := fun p => v (.inl p) with hg
  set S := Ring.inverse (facProd F x) * lowerOf g * facProd G y with hSdef
  have hSl : ∀ r c, r < c → S r c = 0 :=
    lower_mul (lower_mul (lowerUni_ringInverse hF').1 (lowerOf_lower g)) hG'.1
  have hz : ∀ p : ZeroPos z, S p.1.row p.1.col = 0 := by
    intro p
    have h := congrFun hv (.inr p)
    change v (hold _ _ p.1) = 0 at h
    rw [hrun, run_hold_length, ← lowerEntries_lowerOf g, foldl_upds hF hG _ (lowerOf_lower g)]
      at h
    exact h
  have hsupp : supportedMatrix (freeOf (facProd F x) (facProd G y) (upds F G) v) = S :=
    supportedMatrix_of_zero S hSl hz
  have hinc : incA K 𝔄 z (facProd F x) (facProd G y)
      (freeOf (facProd F x) (facProd G y) (upds F G) v) = g := by
    rw [incA_eq_lowerEntries, hsupp, hSdef,
      (mul_cancel_sides (isUnit_lowerUni hF') (isUnit_lowerUni hG')).2, lowerEntries_lowerOf]
  refine ⟨hz, ?_, hinc, hrun⟩
  funext f
  change incA K 𝔄 z _ _ _ (I f) = T f
  rw [hinc]
  exact congrFun hv (.inl (.inl f))

/-- `Inc^𝔄` is injective, since `ι` and `lex` are. -/
theorem incA_injective {LF LG : Matrix (Fin n) (Fin n) 𝔄} (hF : IsLowerUni LF)
    (hG : IsLowerUni LG) : Function.Injective (incA K 𝔄 z LF LG) := by
  intro s t h
  have hs := incA_lexOn (K := K) hF hG (supported s)
  have ht := incA_lexOn (K := K) hF hG (supported t)
  rw [lexOn_supported] at hs ht
  rw [hs, ht] at h
  have h' := incMap_injective hF hG (lex_injective h)
  rw [← lexOn_supported (K := K) s, ← lexOn_supported (K := K) t, h']

end

end Counting.Linearize

module

public import SchubertCounting.Paper.CountingFPNormRankSys

/-!
# The bordered matrices of the system of `M(Y)`

The code of a linear system (`Counting.SkewFP.sysCode`) lists the entries of its bordered
matrices `[[Q₀, -B], [C, 0]]` and `[[Q_ℓ, 0], [0, 0]]`. For the system
`Counting.FPNormRank.tensSys` of
`M(Y) = ∑_f C_f ⊗ Y_f` each such entry is an entry of the bordered matrix of one system `C_f`,
times an entry of `Y_f` in the block of `B`, or `0`:

* `Counting.FPNormRank.bordAt_tens_ll`: the block of `Q` is `diag(Q_f ⊗ I_h)`;
* `Counting.FPNormRank.bordAt_tens_lr`: the block of `-B` has entries `-(B_f)_{s q} (Y_f)_{a b}`;
* `Counting.FPNormRank.bordAt_tens_rl`: the block of `C` is `(C_f ⊗ I_h)_f`;
* `Counting.FPNormRank.bordAt_tens_rr`: the last block is `0`.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields FPLinearAlgebra Matrix SkewFP

section Letter

variable {K : Type*} [Field K] {g : ℕ} {m q p m' q' p' : Type*}

/-- The bordered matrix of the letter index `l`: `[[Q₀, -B], [C, 0]]` for `l = 0`,
`[[Q_ℓ, 0], [0, 0]]` for the signed letter `ℓ` of index `l - 1 < 2g`, and `0` beyond. -/
def bordL (sys : LinSystem K (Fin g) m q p) (l : ℕ) : Matrix (m ⊕ p) (m ⊕ q) K :=
  if l = 0 then sys.bord₀ else if hl : l - 1 < 2 * g then sys.bordℓ (letOf (l - 1) hl) else 0

/-- The bordered matrices of a renamed system are renamed. -/
theorem bordL_reixSys (sys : LinSystem K (Fin g) m q p) (em : m' ≃ m) (eq : q' ≃ q)
    (ep : p' ≃ p) (l : ℕ) :
    bordL (reixSys sys em eq ep) l = (bordL sys l).submatrix (Sum.map em ep) (Sum.map em eq) := by
  unfold bordL
  split_ifs
  · ext (i | i) (j | j) <;> simp [LinSystem.bord₀, reixSys]
  · ext (i | i) (j | j) <;> simp [LinSystem.bordℓ, reixSys]
  · ext i j
    simp

end Letter

/-- The entries of the code of a system are those of its bordered matrices. -/
theorem bordAt_eq_bordL (F : FieldCode) (z : List Bool) {g nm np nq : ℕ}
    (sys : LinSystem (F.K z) (Fin g) (Fin nm) (Fin nq) (Fin np)) (l r c : ℕ) :
    bordAt F z sys l r c = if h : r < nm + np ∧ c < nm + nq then
      bordL sys l (finSumFinEquiv.symm ⟨r, h.1⟩) (finSumFinEquiv.symm ⟨c, h.2⟩) else 0 := by
  unfold bordAt bordL
  split_ifs <;> rfl

/-- The finite-sum equivalence below `n₁`. -/
theorem fsum_lt {n₁ n₂ x : ℕ} (hx : x < n₁) (h : x < n₁ + n₂) :
    finSumFinEquiv.symm (⟨x, h⟩ : Fin (n₁ + n₂)) = Sum.inl ⟨x, hx⟩ := by
  rw [finSumFinEquiv_symm_mk, dite_eq_left hx]

/-- The finite-sum equivalence from `n₁` on. -/
theorem fsum_ge {n₁ n₂ x : ℕ} (hx : n₁ ≤ x) (h : x < n₁ + n₂) :
    finSumFinEquiv.symm (⟨x, h⟩ : Fin (n₁ + n₂)) = Sum.inr ⟨x - n₁, by omega⟩ := by
  rw [finSumFinEquiv_symm_mk, dite_eq_right (by omega)]

section Tens

variable {K : Type*} [Field K] [DecidableEq K] {g e m n h : ℕ}
  (sys : Fin e → LinSystem K (Fin g) (Fin m) (Fin n) (Fin n))
  (Y : Fin e → Matrix (Fin h) (Fin h) K) (l : ℕ)

omit [DecidableEq K] in
/-- The block of `Q` of the product system. -/
theorem bordL_tensSysP_ll (x y : Fin e × Fin m × Fin h) :
    bordL (tensSysP sys Y) l (Sum.inl x) (Sum.inl y) =
      if x.1 = y.1 ∧ x.2.2 = y.2.2 then bordL (sys x.1) l (Sum.inl x.2.1) (Sum.inl y.2.1)
      else 0 := by
  unfold bordL
  by_cases h0 : l = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : l - 1 < 2 * g
    · rw [dite_eq_left h1, dite_eq_left h1]
      rfl
    · rw [dite_eq_right h1, dite_eq_right h1]
      simp

omit [DecidableEq K] in
/-- The block of `-B` of the product system. -/
theorem bordL_tensSysP_lr (x : Fin e × Fin m × Fin h) (u : Fin n × Fin h) :
    bordL (tensSysP sys Y) l (Sum.inl x) (Sum.inr u) =
      bordL (sys x.1) l (Sum.inl x.2.1) (Sum.inr u.1) * Y x.1 x.2.2 u.2 := by
  unfold bordL
  by_cases h0 : l = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    show -((sys x.1).B x.2.1 u.1 * Y x.1 x.2.2 u.2) = -(sys x.1).B x.2.1 u.1 * Y x.1 x.2.2 u.2
    rw [neg_mul]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : l - 1 < 2 * g
    · rw [dite_eq_left h1, dite_eq_left h1]
      exact (zero_mul _).symm
    · rw [dite_eq_right h1, dite_eq_right h1]
      simp

omit [DecidableEq K] in
/-- The block of `C` of the product system. -/
theorem bordL_tensSysP_rl (v : Fin n × Fin h) (y : Fin e × Fin m × Fin h) :
    bordL (tensSysP sys Y) l (Sum.inr v) (Sum.inl y) =
      if v.2 = y.2.2 then bordL (sys y.1) l (Sum.inr v.1) (Sum.inl y.2.1) else 0 := by
  unfold bordL
  by_cases h0 : l = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : l - 1 < 2 * g
    · rw [dite_eq_left h1, dite_eq_left h1]
      exact (ite_self _).symm
    · rw [dite_eq_right h1, dite_eq_right h1]
      simp

omit [DecidableEq K] in
/-- The last block of the product system. -/
theorem bordL_tensSysP_rr (v u : Fin n × Fin h) :
    bordL (tensSysP sys Y) l (Sum.inr v) (Sum.inr u) = 0 := by
  unfold bordL
  split_ifs <;> rfl

omit [DecidableEq K] in
/-- The row-major numbering of the states. -/
theorem stIdx_mk {r : ℕ} (hr : r < e * (m * h)) :
    stIdx e m h ⟨r, hr⟩ = (⟨r / (m * h), div_lt_of_lt_mul' hr⟩,
      ⟨r % (m * h) / h, div_lt_of_lt_mul' (mod_lt_of_lt_mul' hr)⟩,
      ⟨r % (m * h) % h, mod_lt_of_lt_mul' (mod_lt_of_lt_mul' hr)⟩) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
    simp [stIdx, Fin.coe_divNat, Fin.coe_modNat]

omit [DecidableEq K] in
/-- The row-major numbering of inputs and outputs. -/
theorem ioIdx_mk {x : ℕ} (hx : x < n * h) :
    ioIdx n h ⟨x, hx⟩ = (⟨x / h, div_lt_of_lt_mul' hx⟩, ⟨x % h, mod_lt_of_lt_mul' hx⟩) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [ioIdx, Fin.coe_divNat, Fin.coe_modNat]

end Tens

section Code

variable (F : FieldCode) (z : List Bool) {g e m n h : ℕ}

/-- Entry `(l, i, j)` of the code of the system of `C_f`, and `0` for `f ≥ e`. -/
def sysAt (sys : Fin e → LinSystem (F.K z) (Fin g) (Fin m) (Fin n)
    (Fin n)) (f l i j : ℕ) : F.K z :=
  if hf : f < e then bordAt F z (sys ⟨f, hf⟩) l i j else 0

/-- Entry `(a, b)` of `Y_f`, and `0` out of range. -/
def yAt {K : Type*} [Zero K] (Y : Fin e → Matrix (Fin h) (Fin h) K) (f a b : ℕ) : K :=
  if hy : f < e ∧ a < h ∧ b < h then Y ⟨f, hy.1⟩ ⟨a, hy.2.1⟩ ⟨b, hy.2.2⟩ else 0

variable {F z} (sys : Fin e → LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
  (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) (l : ℕ)

/-- **The block of `Q`**: `diag(Q_f ⊗ I_h)`. -/
theorem bordAt_tens_ll {r c : ℕ} (hr : r < e * (m * h)) (hc : c < e * (m * h)) :
    bordAt F z (tensSys sys Y) l r c =
      if r / (m * h) = c / (m * h) ∧ r % (m * h) % h = c % (m * h) % h then
        sysAt F z sys (r / (m * h)) l (r % (m * h) / h) (c % (m * h) / h) else 0 := by
  have hs := div_lt_of_lt_mul' (mod_lt_of_lt_mul' hr)
  have hs' := div_lt_of_lt_mul' (mod_lt_of_lt_mul' hc)
  rw [bordAt_eq_bordL,
      dite_eq_left ⟨by omega, by omega⟩, fsum_lt hr, fsum_lt hc, tensSys,
    bordL_reixSys, submatrix_apply, Sum.map_inl, Sum.map_inl, stIdx_mk hr, stIdx_mk hc,
    bordL_tensSysP_ll]
  simp only [Fin.mk.injEq]
  split_ifs
  · rw [sysAt, dite_eq_left (div_lt_of_lt_mul' hr), bordAt_eq_bordL,
      dite_eq_left ⟨by omega, by omega⟩,
      fsum_lt hs, fsum_lt hs']
  · rfl

/-- **The block of `-B`**: entries `-(B_f)_{s q} (Y_f)_{a b}`. -/
theorem bordAt_tens_lr {r c : ℕ} (hr : r < e * (m * h)) (hc : e * (m * h) ≤ c)
    (hc' : c < e * (m * h) + n * h) :
    bordAt F z (tensSys sys Y) l r c =
      sysAt F z sys (r / (m * h)) l (r % (m * h) / h) (m + (c - e * (m * h)) / h) *
        yAt Y (r / (m * h)) (r % (m * h) % h) ((c - e * (m * h)) % h) := by
  have hs := div_lt_of_lt_mul' (mod_lt_of_lt_mul' hr)
  have hx : c - e * (m * h) < n * h := by omega
  have hq := div_lt_of_lt_mul' hx
  have hb := mod_lt_of_lt_mul' hx
  have ha := mod_lt_of_lt_mul' (mod_lt_of_lt_mul' hr)
  rw [bordAt_eq_bordL,
      dite_eq_left ⟨by omega, by omega⟩, fsum_lt hr, fsum_ge hc, tensSys,
    bordL_reixSys, submatrix_apply, Sum.map_inl, Sum.map_inr, stIdx_mk hr, ioIdx_mk hx,
    bordL_tensSysP_lr, sysAt, dite_eq_left (div_lt_of_lt_mul' hr), bordAt_eq_bordL,
    dite_eq_left ⟨by omega, by omega⟩, fsum_lt hs, finSumFinEquiv_symm_natAdd' hq, yAt,
    dite_eq_left ⟨div_lt_of_lt_mul' hr, ha, hb⟩]

/-- **The block of `C`**: `(C_f ⊗ I_h)_f`. -/
theorem bordAt_tens_rl {r c : ℕ} (hr : e * (m * h) ≤ r) (hr' : r < e *
    (m * h) + n * h) (hc : c < e * (m * h)) :
    bordAt F z (tensSys sys Y) l r c =
      if (r - e * (m * h)) % h = c % (m * h) % h then
        sysAt F z sys (c / (m * h)) l (m + (r - e * (m * h)) / h) (c % (m * h) / h) else 0 := by
  have hs := div_lt_of_lt_mul' (mod_lt_of_lt_mul' hc)
  have hx : r - e * (m * h) < n * h := by omega
  have hp := div_lt_of_lt_mul' hx
  rw [bordAt_eq_bordL,
      dite_eq_left ⟨by omega, by omega⟩, fsum_ge hr, fsum_lt hc, tensSys,
    bordL_reixSys, submatrix_apply, Sum.map_inr, Sum.map_inl, ioIdx_mk hx, stIdx_mk hc,
    bordL_tensSysP_rl]
  simp only [Fin.mk.injEq]
  split_ifs
  · rw [sysAt, dite_eq_left (div_lt_of_lt_mul' hc), bordAt_eq_bordL,
      dite_eq_left ⟨by omega, by omega⟩,
      finSumFinEquiv_symm_natAdd' hp, fsum_lt hs]
  · rfl

/-- **The last block** is `0`. -/
theorem bordAt_tens_rr {r c : ℕ} (hr : e * (m * h) ≤ r) (hc : e * (m * h) ≤ c) :
    bordAt F z (tensSys sys Y) l r c = 0 := by
  rw [bordAt_eq_bordL]
  split_ifs with hrc
  · rw [fsum_ge hr, fsum_ge hc, tensSys, bordL_reixSys, submatrix_apply, Sum.map_inr,
      Sum.map_inr, bordL_tensSysP_rr]
  · rfl

end Code

end FPNormRank

end Counting

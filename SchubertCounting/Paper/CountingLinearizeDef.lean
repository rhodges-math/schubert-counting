module

public import SchubertCounting.Paper.CountingIncMapDef
public import SchubertCounting.Paper.CountingIncidencePencil
public import SchubertCounting.Paper.CountingShearsUpper

/-! # The linearized incidence system `Lin(Σ)` (Construction 6.4)

Fix a unital associative algebra `𝔄`, ordered factorizations (6.1)
`L_F = ∏ᵢ (Id + xᵢ E_{aᵢbᵢ})` and `L_G = ∏ⱼ (Id + yⱼ E_{cⱼdⱼ})` (products in increasing order
of the indices), the positions `I_w` (the type `AllowedPos z`) and a family `I` of `M` anchor
positions. Rows and columns are numbered from `0`, and a factor is given by its position
`(aᵢ, bᵢ)`.

The system `Lin(Σ)` keeps a lower triangular array `r` of symbols, initially `r_ab = g_ab`. Each
update `r_ab ← f` introduces one unknown `H` and one equation `H = f`, and puts `H` into
position `(a, b)` of `r`. Step (i) performs `r_{aᵢk} ← r_{aᵢk} - xᵢ r_{bᵢk}` for `k ≤ bᵢ`, step
(ii) performs `r_{kdⱼ} ← r_{kdⱼ} + r_{kcⱼ} yⱼ` for `k ≥ cⱼ`, and step (iii) adds `r_ab = 0` for
every lower triangular position `(a, b) ∉ I_w`.

* `facProd`: an ordered product (6.1).
* `Upd`, `rowUpds`, `colUpds`, `upds`: the updates of steps (i) and (ii), in order.
* `hold U t p`: the symbol in position `p` of `r` after the first `t` updates.
* `Unk`, `Eqn`: the unknowns (the `g_ab`, then one for each update) and the equations (anchor
  equations, update equations, prescribed zeros) of `Lin(Σ)`, each in order of introduction.
* `lhs`, `lhsLin`, `rhs`: the left-hand sides of the forms (6.5) and the right-hand sides.
* `coeffs`: **the affine linear pencil `A` of `Lin(Σ)`**; its evaluation at `Z` is
  `Incidence.evalOverRing (algebraMap K 𝔅) (coeffs K I U) Z`, with
  `A(Z)_{ij} = (A₀)_{ij} 1 + Σₖ (Aₖ)_{ij} Zₖ`.
-/

@[expose] public section

namespace Counting.Linearize

open Matrix Incidence

noncomputable section

variable {n mF mG : ℕ}

/-- **An ordered product (6.1)** `∏ᵢ (Id + xᵢ E_{aᵢbᵢ})`, in increasing order of `i`, where
`F i = (aᵢ, bᵢ)`. -/
def facProd {R : Type*} [Ring R] {m : ℕ} (F : Fin m → Fin n × Fin n) (x : Fin m → R) :
    Matrix (Fin n) (Fin n) R :=
  (List.ofFn fun i => shear (F i).1 (F i).2 (x i)).prod

/-- An update of Construction 6.4: `r_tgt ← r_tgt - xᵢ r_src` for the letter `inl i`, and
`r_tgt ← r_tgt + r_src yⱼ` for the letter `inr j`. -/
structure Upd (n mF mG : ℕ) where
  /-- The position whose symbol is replaced. -/
  tgt : LowerPos n
  /-- The other position read by the update. -/
  src : LowerPos n
  /-- The factor of (6.1) performing the update. -/
  letter : Fin mF ⊕ Fin mG

/-- **Step (i)** for the factor `i`: the updates `r_{aᵢk} ← r_{aᵢk} - xᵢ r_{bᵢk}`, `k ≤ bᵢ`, in
increasing order of `k`. -/
def rowUpds (F : Fin mF → Fin n × Fin n) (i : Fin mF) : List (Upd n mF mG) :=
  (List.finRange n).filterMap fun k =>
    if h : (F i).2 < (F i).1 ∧ k ≤ (F i).2 then
      some ⟨LowerPos.mk (F i).1 k (h.2.trans h.1.le), LowerPos.mk (F i).2 k h.2, .inl i⟩
    else none

/-- **Step (ii)** for the factor `j`: the updates `r_{kdⱼ} ← r_{kdⱼ} + r_{kcⱼ} yⱼ`, `k ≥ cⱼ`, in
increasing order of `k`. -/
def colUpds (G : Fin mG → Fin n × Fin n) (j : Fin mG) : List (Upd n mF mG) :=
  (List.finRange n).filterMap fun k =>
    if h : (G j).2 < (G j).1 ∧ (G j).1 ≤ k then
      some ⟨LowerPos.mk k (G j).2 (h.1.le.trans h.2), LowerPos.mk k (G j).1 h.2, .inr j⟩
    else none

/-- **The updates of Construction 6.4**, in order: step (i) for `i = 1, …, m_F`, then step (ii)
for `j = 1, …, m_G`. -/
def upds (F : Fin mF → Fin n × Fin n) (G : Fin mG → Fin n × Fin n) : List (Upd n mF mG) :=
  (List.finRange mF).flatMap (rowUpds F) ++ (List.finRange mG).flatMap (colUpds G)

/-- The unknowns of `Lin(Σ)` for the updates `U`: the lower triangular entries `g_ab`, then one
unknown for each update, in order of introduction. -/
abbrev Unk (U : List (Upd n mF mG)) : Type := LowerPos n ⊕ Fin U.length

/-- **The symbol `hold U t p`** in position `p` of the array `r` after the first `t` updates. -/
def hold (U : List (Upd n mF mG)) : ℕ → LowerPos n → Unk U
  | 0, p => .inl p
  | t + 1, p => if h : t < U.length then (if (U[t]'h).tgt = p then .inr ⟨t, h⟩ else hold U t p)
      else hold U t p

/-- The lower triangular positions outside `I_w`, the prescribed zeros of step (iii). -/
def ZeroPos (z : Equiv.Perm (Fin n)) : Type :=
  {p : LowerPos n // ¬ z.symm p.row ≤ z.symm p.col}

/-- There are finitely many prescribed zeros. -/
instance (z : Equiv.Perm (Fin n)) : Fintype (ZeroPos z) :=
  inferInstanceAs (Fintype {p : LowerPos n // ¬ z.symm p.row ≤ z.symm p.col})

/-- Equality of prescribed zeros is decidable. -/
instance (z : Equiv.Perm (Fin n)) : DecidableEq (ZeroPos z) :=
  inferInstanceAs (DecidableEq {p : LowerPos n // ¬ z.symm p.row ≤ z.symm p.col})

/-- The equations of `Lin(Σ)`: the anchor equations, then one equation for each update, then the
prescribed zeros. -/
abbrev Eqn (z : Equiv.Perm (Fin n)) (U : List (Upd n mF mG)) : Type :=
  (AllowedPos z ⊕ Fin U.length) ⊕ ZeroPos z

variable {𝔄 : Type*} [Ring 𝔄]

/-- The term `xᵢ s` (letter `inl i`) or `-s yⱼ` (letter `inr j`) of an update equation (6.5). -/
def letterTerm (x : Fin mF → 𝔄) (y : Fin mG → 𝔄) : Fin mF ⊕ Fin mG → 𝔄 → 𝔄
  | .inl i, s => x i * s
  | .inr j, s => -(s * y j)

variable {z : Equiv.Perm (Fin n)}

/-- **The left-hand sides of the forms (6.5)** at values `v` of the unknowns: `g_a` for the
anchor equations, `H - r_ab + xᵢ s` and `H - r_ab - s yⱼ` for the update equations, and `r_ab`
for the prescribed zeros. -/
def lhs (x : Fin mF → 𝔄) (y : Fin mG → 𝔄) (I : AllowedPos z → LowerPos n)
    (U : List (Upd n mF mG)) (v : Unk U → 𝔄) : Eqn z U → 𝔄
  | .inl (.inl f) => v (.inl (I f))
  | .inl (.inr k) => v (.inr k) - v (hold U k (U[k.val]'k.2).tgt) +
      letterTerm x y (U[k.val]'k.2).letter (v (hold U k (U[k.val]'k.2).src))
  | .inr p => v (hold U U.length p.1)

/-- The right-hand sides of `Lin(Σ)`: `T_a` for the anchor equations and `0` otherwise. -/
def rhs (U : List (Upd n mF mG)) (T : AllowedPos z → 𝔄) : Eqn z U → 𝔄
  | .inl (.inl f) => T f
  | _ => 0

/-- `v` solves `Lin(Σ)` with anchor values `T`. -/
def IsSol (x : Fin mF → 𝔄) (y : Fin mG → 𝔄) (I : AllowedPos z → LowerPos n)
    (U : List (Upd n mF mG)) (T : AllowedPos z → 𝔄) (v : Unk U → 𝔄) : Prop :=
  lhs x y I U v = rhs U T

variable (K : Type*) [Field K] [Algebra K 𝔄]

/-- **The `K`-linear map `𝔄^t → 𝔄^t`** given by the left-hand sides of (6.5). -/
def lhsLin (x : Fin mF → 𝔄) (y : Fin mG → 𝔄) (I : AllowedPos z → LowerPos n)
    (U : List (Upd n mF mG)) : (Unk U → 𝔄) →ₗ[K] (Eqn z U → 𝔄) where
  toFun := lhs x y I U
  map_add' v w := by
    funext e
    rcases e with (f | k) | p
    · rfl
    · rcases h : (U[k.val]'k.2).letter with i | j <;>
        simp only [lhs, h, letterTerm, Pi.add_apply, mul_add, add_mul, neg_add] <;> abel
    · rfl
  map_smul' c v := by
    funext e
    rcases e with (f | k) | p
    · rfl
    · rcases h : (U[k.val]'k.2).letter with i | j <;>
        simp only [lhs, h, letterTerm, Pi.smul_apply, RingHom.id_apply, mul_smul_comm,
          smul_mul_assoc, smul_sub, smul_add, smul_neg]
    · rfl

/-- The sign of the variable in the column `s` of an update equation: `1` for `inl i`, `-1`
for `inr j`. -/
def letterSign (R : Type*) [Ring R] : Fin mF ⊕ Fin mG → R
  | .inl _ => 1
  | .inr _ => -1

/-- The entries of the pencil `A`: `l = none` for `A₀`, `l = some l` for the variable `Z_l`. -/
def coeffEntry (R : Type*) [Ring R] (I : AllowedPos z → LowerPos n) (U : List (Upd n mF mG)) :
    Option (Fin mF ⊕ Fin mG) → Eqn z U → Unk U → R
  | none, .inl (.inl f), u => if u = .inl (I f) then 1 else 0
  | none, .inl (.inr k), u => (if u = .inr k then 1 else 0) -
      (if u = hold U k (U[k.val]'k.2).tgt then 1 else 0)
  | none, .inr p, u => if u = hold U U.length p.1 then 1 else 0
  | some l, .inl (.inr k), u =>
      if (U[k.val]'k.2).letter = l ∧ u = hold U k (U[k.val]'k.2).src then letterSign R l else 0
  | some _, .inl (.inl _), _ => 0
  | some _, .inr _, _ => 0

/-- **The affine linear pencil `A` of `Lin(Σ)`**, with rows indexed by the equations and columns
by the unknowns, in `m = m_F + m_G` variables (`Z_i` for `inl i`, `Z_{m_F+j}` for `inr j`):
the rows of the anchor equations and prescribed zeros select `g_a` and `r_ab`, and the row of an
update equation has the entries `(1, -1, Z_i)` or `(1, -1, -Z_{m_F+j})` in the columns
`H, r_ab, s`. -/
def coeffs (R : Type*) [Ring R] (I : AllowedPos z → LowerPos n) (U : List (Upd n mF mG))
    (l : Option (Fin mF ⊕ Fin mG)) : Matrix (Eqn z U) (Unk U) R :=
  fun e u => coeffEntry R I U l e u

end

end Counting.Linearize

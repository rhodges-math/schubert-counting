module

public import SchubertCounting.Paper.CountingCompletionGenSysOps
public import SchubertCounting.Paper.CountingRankAlgPair
public import SchubertCounting.Paper.CountingRankOrdSeries

/-!
# Systems for the generators of the least pair

Each such column has a linear system of size polynomial in the structural sizes. An application
of `A_f` uses its acyclic system. For `K_{uv}` inject the right side in component `v`, solve with
`H(Y)` and project to component `u`. The system for `H(Y)` uses at most `h²` copies of each
incidence system together with the equations for the scalar linear combinations. Successive
applications use separate unknowns for the intermediate outputs.

* The entries of `B_f` are noncommutative polynomials (`NCPoly`); a monomial `c U_{i_1} ⋯ U_{i_t}`
  of `A_f = π^{b_f} B_f(π^{a_i}U_i)` is realized by a chain of `1 + 2t` unknowns, one
  multiplication by a letter at a time (`isRealized_monomial`); `ncSize` and `OptData.sysSize`
  count these unknowns. `A_f` is realized with `sysSizeOf f` unknowns (`isRealized_rawMat`).
* `H(Y) = ∑_f (A_f ⊗ I_h)(I_s ⊗ Y_f)` uses `h` copies of each `A_f`, the scalar combinations
  entering through the inputs (`isRealized_secondPencil_of`); `K_{uv}` adds the `sh` unknowns of
  the solution of `H(Y) z = y` (`isRealized_slice`).
* The generators of the iteration `R_0 = Σ O^s`, `V_l = ∑ K_{ij} R_l`,
  `R_{l+1} = R_0 + ∑_f A_f V_l`, computed with the identity as reduction (`OptData.rList id`), are
  realized with `1 + l Δ` unknowns after `l` steps, `Δ = genStep s h β` (`isRealized_rList`,
  `isRealized_vList`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Sizes

variable {k : Type*} [Field k] {r s : ℕ} {F : Type*} [Fintype F]

/-- The unknowns of the chains of a polynomial: `1 + 2|w|` for each monomial `w`. -/
def ncSize (p : NCPoly k r) : ℕ := ∑ w ∈ p.coeff.support, (1 + 2 * w.toList.length)

/-- The unknowns of the system of `A_f`. -/
def OptData.sysSizeOf (P : OptData k r s F) (f : F) : ℕ := ∑ i, ∑ j, ncSize (P.B f i j)

/-- **The structural size of the incidence systems**: `β = ∑_f` (unknowns of `A_f`). -/
def OptData.sysSize (P : OptData k r s F) : ℕ := ∑ f, P.sysSizeOf f

end Sizes

variable {K : Type*} [Field K] {r : ℕ} {a : Fin r → ℤ} {M : ℕ}

/-- A scalar as a `1 × 1` matrix. -/
def scal (x : Laur (SkewD K r)) : Matrix Unit Unit (Laur (SkewD K r)) := Matrix.of fun _ _ => x

/-- A column as an `n × 1` matrix. -/
def colM {n : Type*} (x : n → Laur (SkewD K r)) : Matrix n Unit (Laur (SkewD K r)) :=
  Matrix.of fun p _ => x p

/-- Products of `1 × 1` matrices. -/
theorem scal_mul (x y : Laur (SkewD K r)) : scal x * scal y = scal (x * y) := by
  refine Matrix.ext fun _ _ => ?_
  simp [scal, Matrix.mul_apply]

/-- Sums of `1 × 1` matrices. -/
theorem scal_sum {α : Type*} (t : Finset α) (x : α → Laur (SkewD K r)) :
    scal (∑ i ∈ t, x i) = ∑ i ∈ t, scal (x i) := by
  refine Matrix.ext fun _ _ => ?_
  simp [scal, Matrix.sum_apply]

variable (a) in
/-- A single entry is realized with one unknown. -/
theorem isRealized_scal {d : AffData K r} (hd : d.Bdd M) :
    IsRealized a M 1 (scal (AffData.evL a d)) := by
  have e : scal (AffData.evL a d) = (Matrix.of fun _ _ : Unit => d).map (AffData.evL a) := by
    rfl
  rw [e]
  simpa using isRealized_data a (Matrix.of fun _ _ : Unit => d) fun _ _ => hd

/-- **A chain of letters**: `x₀ U_{i_1} ⋯ U_{i_t}` (letters at costs `a`) with two more unknowns
for each letter. -/
theorem isRealized_monomial (l : List (Fin r)) {N₀ : ℕ} {x₀ : Laur (SkewD K r)}
    (h₀ : IsRealized a M N₀ (scal x₀)) :
    IsRealized a M (N₀ + 2 * l.length) (scal (x₀ * (l.map (letterL K r a)).prod)) := by
  induction l generalizing N₀ x₀ with
  | nil => simpa using h₀
  | cons i l ih =>
    have hi : IsRealized a M 1 (scal (letterL K r a i)) := by
      have := isRealized_scal a (M := M) (AffData.bdd_lt (1 : K) i)
      rwa [AffData.evL, AffData.ev_lt, map_one, one_mul] at this
    have h1 := hi.mul h₀
    rw [scal_mul, Fintype.card_unit] at h1
    have := ih h1
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact this.mono (by simp only [List.length_cons]; omega)

variable {k : Type} [Field k] {s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)
  [Algebra k K]

omit [Fintype F] in
/-- **An entry of `A_f`**: one chain for each monomial of `B_f`. -/
theorem isRealized_rawEntry {f : F} (hb : |P.b f| ≤ M) (i j : Fin s) :
    IsRealized P.a M (ncSize (P.B f i j)) (scal (P.rawMat K f i j)) := by
  have e : P.rawMat K f i j = ∑ w ∈ (P.B f i j).coeff.support,
      constL K r (algebraMap k K ((P.B f i j).coeff w)) * piPow (P.b f) *
        (w.toList.map (letterL K r P.a)).prod := by
    rw [OptData.rawMat, ncEval, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [RingHom.comp_apply, ← mul_assoc, piPow_comm]
  rw [e, scal_sum, ncSize]
  refine isRealized_sum P.a _ _ fun w _ => ?_
  have h0 := isRealized_scal P.a (AffData.bdd_pw (r := r) (algebraMap k K ((P.B f i j).coeff w)) hb)
  rw [AffData.evL, AffData.ev_pw] at h0
  exact isRealized_monomial _ h0

/-- A matrix unit times a scalar as a product with constant matrices. -/
theorem single_eq_const (i j : Fin s) (x : Laur (SkewD K r)) :
    Matrix.single i j x = (Matrix.of fun p (_ : Unit) => if p = i then (1 : K) else 0).map
      (constL K r) * scal x * (Matrix.of fun (_ : Unit) q => if q = j then (1 : K) else 0).map
        (constL K r) := by
  refine Matrix.ext fun p q => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, scal, Finset.univ_unique,
    Finset.sum_singleton, Matrix.single_apply]
  by_cases hp : p = i
  · subst hp
    by_cases hq : q = j
    · subst hq
      simp
    · simp [hq, Ne.symm hq]
  · by_cases hq : q = j
    · subst hq
      simp [hp, Ne.symm hp]
    · simp [hp, hq, Ne.symm hp, Ne.symm hq]

omit [Fintype F] in
/-- **`A_f` uses its system** (`sysSizeOf f` unknowns). -/
theorem isRealized_rawMat {f : F} (hb : |P.b f| ≤ M) :
    IsRealized P.a M (P.sysSizeOf f) (P.rawMat K f) := by
  rw [matrix_eq_sum_single (P.rawMat K f), OptData.sysSizeOf]
  refine isRealized_sum P.a _ _ fun i _ => isRealized_sum P.a _ _ fun j _ => ?_
  rw [single_eq_const]
  exact (isRealized_rawEntry P hb i j).const _ _

/-- `I_s ⊗ Y_f`. -/
def kronY {h : ℕ} (Y : Matrix (Fin h) (Fin h) K) : Matrix (Fin s × Fin h) (Fin s × Fin h) K :=
  fun p q => if p.1 = q.1 then Y p.2 q.2 else 0

/-- `H(Y) = ∑_f (A_f ⊗ I_h)(I_s ⊗ Y_f)`. -/
theorem secondPencil_eq_kron {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K) :
    P.secondPencil K Y = ∑ f, kronI h (P.rawMat K f) * (kronY (Y f)).map (constL K r) := by
  refine Matrix.ext fun p q => ?_
  simp only [OptData.secondPencil, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1
    (fun j _ hj => Finset.sum_eq_zero fun β _ => by simp [kronY, hj]) (by simp),
    Finset.sum_eq_single p.2 (fun β _ hβ => by simp [kronI, Ne.symm hβ]) (by simp)]
  simp [kronI, kronY]

/-- The system for H(Y) uses h copies of each given incidence system. -/
theorem isRealized_secondPencil_of {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K)
    {size : F → ℕ} (hB : ∀ f, IsRealized P.a M (size f) (P.rawMat K f)) :
    IsRealized P.a M (h * ∑ f, size f) (P.secondPencil K Y) := by
  rw [secondPencil_eq_kron, Finset.mul_sum]
  refine isRealized_sum P.a _ _ fun f _ => ?_
  have := ((hB f).kron h).const
    (1 : Matrix (Fin s × Fin h) (Fin s × Fin h) K) (kronY (Y f))
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul] at this
  exact this.mono (by rw [mul_comm])

end Counting

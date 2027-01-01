module

public import SchubertCounting.Paper.CountingLatticeSquareDet
public import SchubertCounting.Paper.CountingLabelSpace

/-!
# The square system of the two charts

The column system of the square system for `M(q)`: one column of `S` for each `j`, supported on
`I_j = {i ≥ j : (w₀w)⁻¹(i) ≤ (w₀w)⁻¹(j)}` (the allowed positions of column `j`; `z = w₀w`), and
the shears of `Y(y)⁻¹` processed in product order, the reverse of the chart order for `Y`.

* `invSteps σ word choices`: the recorded inverse shears `I - E_{cp}(q_t)` of
  `shearListInv σ word choices q`, in product order, as `(c, p, t)`;
  `shearListInv_eq_prod` writes the inverse chart as their product.
* `ColSystem.prodSteps`, `ColSystem.state_eq_mul`: the versions after `t` steps are the columns of
  `S` times the first `t` steps.
* `chartCols a' z`: the column system of the second chart; `chartY q`: the parameters `y_g`.
-/

@[expose] public section

namespace Counting

open Matrix Finset

variable {n : ℕ}

section Steps

variable {Q : Type*} [Ring Q]

/-- The recorded inverse shears of `shearListInv σ word choices`, in product order: the step
`(c, p, t)` is `I + E_{cp}(-q_t)`. -/
def invSteps : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool → List (Fin n × Fin n × ℕ)
  | _, [], _ => []
  | _, _ :: _, [] => []
  | σ, i :: word, true :: choices => invSteps (σ * adjSwap i) word choices
  | σ, i :: word, false :: choices =>
      (invSteps σ word choices).map (fun st => (st.1, st.2.1, st.2.2 + 1)) ++
        [(σ (letterRight i), σ (letterLeft i), 0)]

/-- **The inverse chart is the product of its recorded steps** in product order. -/
theorem shearListInv_eq_prod (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (q : ℕ → Q) :
    shearListInv σ word choices q =
      ((invSteps σ word choices).map fun st => shear st.1 st.2.1 (-q st.2.2)).prod := by
  induction word generalizing σ choices q with
  | nil => simp [shearListInv, invSteps]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearListInv, invSteps]
    | cons b choices =>
      cases b with
      | true => simp only [shearListInv, invSteps]; exact ih _ _ _
      | false =>
        rw [shearListInv, invSteps, ih, List.map_append, List.prod_append, List.map_map]
        simp [Function.comp_def]

/-- Every recorded step has distinct row and column. -/
theorem invSteps_ne (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1))) (choices : List Bool) :
    ∀ st ∈ invSteps σ word choices, st.1 ≠ st.2.1 := by
  induction word generalizing σ choices with
  | nil => simp [invSteps]
  | cons i word ih =>
    cases choices with
    | nil => simp [invSteps]
    | cons b choices =>
      cases b with
      | true => exact ih _ _
      | false =>
        intro st hst
        simp only [invSteps, List.mem_append, List.mem_map, List.mem_singleton] at hst
        rcases hst with ⟨st', h', rfl⟩ | rfl
        · exact ih σ choices st' h'
        · exact root_ne σ i

/-- The recorded steps use the parameters in decreasing order: step `g` of a list of length
`N` uses the parameter `N - 1 - g`. -/
theorem invSteps_idx (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1))) (choices : List Bool) :
    ∀ g (hg : g < (invSteps σ word choices).length),
      ((invSteps σ word choices)[g]).2.2 = (invSteps σ word choices).length - 1 - g := by
  induction word generalizing σ choices with
  | nil => simp [invSteps]
  | cons i word ih =>
    cases choices with
    | nil => simp [invSteps]
    | cons b choices =>
      cases b with
      | true => exact ih _ _
      | false =>
        intro g hg
        simp only [invSteps, List.length_append, List.length_map, List.length_singleton] at hg ⊢
        rw [List.getElem_append]
        split_ifs with h
        · rw [List.length_map] at h
          simp only [List.getElem_map]
          rw [ih σ choices g h]
          omega
        · rw [List.length_map] at h
          simp only [List.getElem_singleton]
          omega

end Steps

namespace ColSystem

variable {G : ℕ} (C : ColSystem n G)

section Ring

variable {Q : Type*} [Ring Q]

/-- The product of the first `t` steps, `I - E_{c p}(y_g)` acting on the right. -/
def prodSteps (y : Fin G → Q) : ℕ → Matrix (Fin n) (Fin n) Q
  | 0 => 1
  | t + 1 => if h : t < G then prodSteps y t * shear (C.c ⟨t, h⟩) (C.p ⟨t, h⟩) (-y ⟨t, h⟩)
      else prodSteps y t

/-- Right multiplication by a shear adds a multiple of column `i` to column `j`. -/
theorem mul_shear_apply (A : Matrix (Fin n) (Fin n) Q) (i j : Fin n) (x : Q) (r c : Fin n) :
    (A * shear i j x) r c = A r c + if c = j then A r i * x else 0 := by
  rw [shear, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  split_ifs with h
  · rw [h]; exact mul_single_apply_same (c := x) i j r A
  · exact mul_single_apply_of_ne (c := x) i j r c h A

end Ring

variable {R : Type*} [CommRing R]

/-- The initial coordinates as an `n × n` matrix `S` (zero outside the supports). -/
def initMat (s : C.InitIdx → R) : Matrix (Fin n) (Fin n) R := fun i j =>
  if h : i ∈ C.supp0 j then s ⟨(j, i), h⟩ else 0

/-- **The versions are the columns of `S` times the steps**: `state t j i = (S T_t)_{ij}`. -/
theorem state_eq_mul (y : Fin G → R) (s : C.InitIdx → R) (t : ℕ) (j i : Fin n) :
    C.state y s t j i = (C.initMat s * C.prodSteps y t) i j := by
  induction t generalizing j with
  | zero => simp [state, prodSteps, initMat]
  | succ t ih =>
    simp only [state, prodSteps]
    split_ifs with h1 h2
    · rw [← Matrix.mul_assoc, mul_shear_apply, ← ih, ← ih, ite_eq_left h2]
      ring
    · rw [← Matrix.mul_assoc, mul_shear_apply, ← ih, ite_eq_right h2, add_zero]
    · exact ih j

/-- The initial coordinates of a unit vector form a matrix unit. -/
theorem initMat_single (w : C.InitIdx) :
    C.initMat (Pi.single w (1 : R)) = Matrix.single w.1.2 w.1.1 1 := by
  classical
  ext i j
  simp only [initMat, Matrix.single_apply]
  split_ifs with h1 h2 h2
  · rw [Pi.single_apply, ite_eq_left (Subtype.ext (Prod.ext h2.2.symm h2.1.symm))]
  · rw [Pi.single_apply, ite_eq_right]
    intro h3
    exact h2 ⟨congrArg (fun w => w.1.2) h3.symm, congrArg (fun w => w.1.1) h3.symm⟩
  · exact absurd (h2.2 ▸ h2.1 ▸ w.2) h1
  · rfl

/-- The entries of a version from a unit vector. -/
theorem state_single (y : Fin G → R) (w : C.InitIdx) (t : ℕ) (j i : Fin n) :
    C.state y (Pi.single w 1) t j i = if i = w.1.2 then C.prodSteps y t w.1.1 j else 0 := by
  rw [state_eq_mul, initMat_single]
  split_ifs with h
  · rw [h, single_mul_apply_same, one_mul]
  · exact single_mul_apply_of_ne _ _ _ _ _ h _

/-- **`M_J`** of the column system: `X_{jr w, row w'} T_{col w', jc w}`. -/
theorem anchorSq_apply (X : Matrix (Fin n) (Fin n) R) (y : Fin G → R)
    (jr jc : C.InitIdx → Fin n) (w w' : C.InitIdx) :
    C.anchorSq X y jr jc w w' = X (jr w) w'.1.2 * C.prodSteps y G w'.1.1 (jc w) := by
  simp [anchorSq, state_single]

/-- **`M`** of the column system: `X_{er e, row w'} T_{col w', ec e}`. -/
theorem obsFull_apply {ι : Type*} (X : Matrix (Fin n) (Fin n) R) (y : Fin G → R)
    (er ec : ι → Fin n) (e : ι) (w' : C.InitIdx) :
    C.obsFull X y er ec e w' = X (er e) w'.1.2 * C.prodSteps y G w'.1.1 (ec e) := by
  simp [obsFull, state_single]

end ColSystem

/-- The recorded inverse shears of the second chart `Y` for `(a', z)`, in product order. -/
def chartSteps (a' z : Equiv.Perm (Fin n)) : List (Fin n × Fin n × ℕ) :=
  invSteps 1 (insertionWord a') (scanChoices a' z)

/-- **The column system of the square system** for the second chart `(a', z)`: supports
`I_j = {i ≥ j : z⁻¹(i) ≤ z⁻¹(j)}` and the shears of `Y⁻¹` in product order. -/
def chartCols (a' z : Equiv.Perm (Fin n)) : ColSystem n (chartSteps a' z).length where
  supp0 j := univ.filter fun i => j ≤ i ∧ z.symm i ≤ z.symm j
  p g := ((chartSteps a' z).get g).2.1
  c g := ((chartSteps a' z).get g).1
  p_ne g := (invSteps_ne _ _ _ _ (List.get_mem _ g)).symm

variable {R : Type*} [CommRing R]

/-- The parameters `y_g` of the steps: the entries of `y` in `q = (x, y)`. -/
def chartY (a a' z : Equiv.Perm (Fin n)) {d : ℕ} (q : Fin d → R) :
    Fin (chartSteps a' z).length → R := fun g =>
  yPart (paramCount a z) q ((chartSteps a' z).get g).2.2

/-- **The product of all steps is `Y⁻¹`**, for parameters `q` in any ring: step `g` uses the
parameter of its recorded shear. -/
theorem prodSteps_chart_gen {Q : Type*} [Ring Q] (a' z : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    (chartCols a' z).prodSteps (fun g => q ((chartSteps a' z).get g).2.2)
      (chartSteps a' z).length = shearXInv a' z q := by
  set l := chartSteps a' z
  set f : Fin n × Fin n × ℕ → Matrix (Fin n) (Fin n) Q := fun st => shear st.1 st.2.1 (-q st.2.2)
  have key : ∀ t ≤ l.length, (chartCols a' z).prodSteps (fun g => q (l.get g).2.2) t =
      ((l.map f).take t).prod := by
    intro t ht
    induction t with
    | zero => simp [ColSystem.prodSteps]
    | succ t ih =>
      have h1 : t < l.length := ht
      rw [ColSystem.prodSteps, dite_eq_left h1, ih (Nat.le_of_lt h1),
        List.prod_take_succ _ _ (by simpa using h1), List.getElem_map]
      rfl
  rw [key _ le_rfl, List.take_of_length_le (by simp), shearXInv, shearListInv_eq_prod]
  rfl

/-- **The product of all steps is `Y⁻¹`.** -/
theorem prodSteps_chart (a a' z : Equiv.Perm (Fin n)) {d : ℕ} (q : Fin d → R) :
    (chartCols a' z).prodSteps (chartY a a' z q) (chartSteps a' z).length =
      shearXInv a' z (yPart (paramCount a z) q) :=
  prodSteps_chart_gen a' z (yPart (paramCount a z) q)

end Counting

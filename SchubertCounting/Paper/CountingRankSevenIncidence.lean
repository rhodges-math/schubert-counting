module

public import SchubertCounting.Paper.CountingRankSevenMonomial
public import SchubertCounting.Paper.CountingRankSevenCert
public import SchubertCounting.Paper.CountingRankSevenWeights

/-!
# The monomial incidence matrix of the rank-seven triple

The roots of each chart of Remark 5.26 form a forest, so the parameters are ratios of vertex
potentials: `x_k = t^{F_r - F_c}` for the recorded shear `(r, c, k)` of the first chart and
`y_k = t^{G_r - G_c}` for the second. Here `F, G : Fin 7 → ℤ^{11}`. With `V_{ij} = F_i - G_j`
every entry of `Inc(q)` at `q = s^W` is an integer times `s^{(V_p - V_f) W}`
(`seven_paramMatrix`).
-/

@[expose] public section

namespace Counting.RankSeven

open SeriesFields IterPuiseux

/-- Read an integer table. -/
def intTab (T : List (List ℤ)) (i j : ℕ) : ℤ := (T.getD i []).getD j 0

/-- Read a rational table. -/
def ratTab (T : List (List ℚ)) (i j : ℕ) : ℚ := (T.getD i []).getD j 0

/-- The shorthand for the number `ℓ(w) = 11` of parameters. -/
abbrev sevenD : ℕ := numParams sevenA sevenB sevenZ

/-- The table of the potentials `F : Fin 7 → ℤ^{11}` of the first chart, one row per vertex. -/
def potF : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0],
   [1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0]]

/-- The table of the potentials `G : Fin 7 → ℤ^{11}` of the second chart, one row per vertex. -/
def potG : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]]

/-- The potentials of the first chart: `F_r - F_c` is the unit vector of the parameter of the
recorded shear `(r, c)`. -/
def sevenF (i : Fin 7) (k : Fin sevenD) : ℤ := intTab potF i.val k.val

/-- The potentials of the second chart, with the parameters `y` after the six parameters `x`. -/
def sevenG (j : Fin 7) (k : Fin sevenD) : ℤ := intTab potG j.val k.val

/-- The exponent row `V_{ij} = F_i - G_j` of a position. -/
def sevenExp (e : LowerPos 7) : Fin sevenD → ℤ := sevenF e.row - sevenG e.col

/-- The table of the integer matrix `X(1)` in the formula for `Inc(1)`. -/
def unitXTab : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0],
   [0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0, 1]]

/-- The table of the integer matrix `Y(1)⁻¹` in the formula for `Inc(1)`. -/
def unitYTab : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0],
   [-1, 0, -1, 1, 0, 0, 0], [0, 0, 1, -1, 1, 0, 0], [1, 0, 1, -1, 0, 1, 0],
   [1, 0, 1, -1, 0, 0, 1]]

/-- The integral matrix `Inc(1)`: `M_{e,f} = X(1)_{e.row, f.row} Y(1)⁻¹_{f.col, e.col}`. -/
def sevenM (e : LowerPos 7) (f : AllowedPos sevenZ) : ℤ :=
  intTab unitXTab e.row.val f.1.row.val * intTab unitYTab f.1.col.val e.col.val

private theorem unitX_seven :
    unitX sevenA sevenZ ℤ = Matrix.of fun i j => intTab unitXTab i.val j.val := by
  rw [unitX, prod_shear_eq_foldr, seven_left_steps]
  decide +kernel

private theorem unitYInv_seven :
    unitYInv sevenB sevenZ ℤ = Matrix.of fun i j => intTab unitYTab i.val j.val := by
  rw [unitYInv, prod_shear_eq_foldr, seven_right_steps]
  decide +kernel

private theorem rowVal_unit {b d : ℕ} (W : Fin d → Fin b → ℚ) (j : ℕ) (hj : j < d) :
    rowVal W (fun k => if k.val = j then 1 else 0) = W ⟨j, hj⟩ := by
  rw [rowVal, Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro k _ hk
    have hk' : k.val ≠ j := fun h => hk (Fin.ext h)
    simp [hk']
  · simp

private theorem rowVal_sub {b d : ℕ} (W : Fin d → Fin b → ℚ) (α β : Fin d → ℤ) :
    rowVal W (α - β) = rowVal W α - rowVal W β := by
  simp only [rowVal, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

private theorem step_mul {b d : ℕ} (W : Fin d → Fin b → ℚ) (P : Fin 7 → Fin d → ℤ)
    (r c : Fin 7) (j : ℕ) (hj : j < d)
    (hP : ∀ k : Fin d, P r k = P c k + if k.val = j then 1 else 0)
    (x : IterPuiseux b) (hx : x = monomial b (W ⟨j, hj⟩)) :
    x * monomial b (rowVal W (P c)) = monomial b (rowVal W (P r)) := by
  have hr : P r = P c + fun k => if k.val = j then 1 else 0 := funext hP
  rw [hx, ← monomial_add, hr, rowVal_add, rowVal_unit W j hj, add_comm]

private theorem left_steps_data : ∀ s ∈ chartSteps sevenA sevenZ,
    (s.2.2 < sevenD ∧ s.2.2 < paramCount sevenA sevenZ) ∧
      ∀ k : Fin sevenD, sevenF s.1 k = sevenF s.2.1 k + if k.val = s.2.2 then 1 else 0 := by
  rw [seven_left_steps]
  decide +kernel

private theorem right_steps_data : ∀ s ∈ chartSteps sevenB sevenZ,
    paramCount sevenA sevenZ + s.2.2 < sevenD ∧ ∀ k : Fin sevenD,
      sevenG s.1 k =
        sevenG s.2.1 k + if k.val = paramCount sevenA sevenZ + s.2.2 then 1 else 0 := by
  rw [seven_right_steps]
  decide +kernel

/-- **The monomial form of `Inc(q)`** for the rank-seven triple at `q = s^W`. -/
theorem seven_paramMatrix {b : ℕ} (W : Fin sevenD → Fin b → ℚ) (e : LowerPos 7)
    (f : AllowedPos sevenZ) :
    paramMatrix sevenA sevenB sevenZ (fun i => monomial b (W i)) e f =
      monomial b (rowVal W (sevenExp e)) * (sevenM e f : IterPuiseux b) *
        monomial b (-rowVal W (sevenExp f.1)) := by
  let μ (i : Fin 7) := monomial b (rowVal W (sevenF i))
  let μ' (i : Fin 7) := monomial b (rowVal W (sevenG i))
  have hx : ∀ s ∈ chartSteps sevenA sevenZ,
      xPart (paramCount sevenA sevenZ) (fun i => monomial b (W i)) s.2.2 * μ s.2.1 = μ s.1 := by
    intro s hs
    obtain ⟨hj, hP⟩ := left_steps_data s hs
    exact step_mul W sevenF s.1 s.2.1 s.2.2 hj.1 hP _ (by simp only [xPart, hj, and_self,
      ↓reduceDIte])
  have hy : ∀ s ∈ chartSteps sevenB sevenZ,
      yPart (paramCount sevenA sevenZ) (fun i => monomial b (W i)) s.2.2 * μ' s.2.1 = μ' s.1 := by
    intro s hs
    obtain ⟨hj, hP⟩ := right_steps_data s hs
    exact step_mul W sevenG s.1 s.2.1 _ hj hP _ (by simp only [yPart, hj, ↓reduceDIte])
  rw [paramMatrix_eq_conj sevenA sevenB sevenZ _ μ μ' (fun i => monomial_ne_zero b _)
    (fun i => monomial_ne_zero b _) hx hy e f, unitX_map, unitYInv_map, unitX_seven,
    unitYInv_seven]
  simp only [Matrix.map_apply, Matrix.of_apply, sevenExp, sevenM, rowVal_sub, μ, μ', Int.cast_mul]
  simp only [sub_eq_add_neg, neg_add, neg_neg, monomial_add, monomial_neg]
  ring

end Counting.RankSeven

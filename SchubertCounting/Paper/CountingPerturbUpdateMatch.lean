module

public import SchubertCounting.Paper.CountingPerturbUpdateForest
public import SchubertCounting.Paper.CountingPerturbUpdate

/-!
# Matchings of update squares at independent values

Each parameter occurs in at most one position. In the bipartite graph of equations and
variables the constant positions form a forest. Successive values of a row coordinate, joined
by their update equations, give a path, and each final equation is a leaf if it is nonzero. At a
center with independent parameter values the matchings have distinct costs. An observation just
attaches a path in the constant graph, so the conclusions about matchings hold for the enlarged
square as well.

For the scalar update square `U.square q` over a valued field:
* `updConst`, `updPar`: the constant positions (entries `±1`) and the parameter positions
  (entry `-q_t`, only in update equation `t`);
* `updKey`: the leaf order (inputs; then each update equation just before its updated variable;
  then the final equations; then each observation equation just before its variable);
* `leafOrder_upd`, `paramPattern_upd`: the hypotheses of `CountingPerturbUpdateForest`;
* `isUniqueLeast_upd`, `cofUnique_upd`: **at independent parameter values the square, if
  nonsingular, has a unique least matching, and so has every cofactor with a matching** — the
  hypotheses of the block matching rule.
-/

@[expose] public section

namespace Counting

open Finset Equiv LinearOrderedAddCommGroupWithTop

namespace UpdSystem

variable {n m ℓ k : ℕ} (U : UpdSystem n m ℓ k)

/-- The constant positions: entries `1` and `-1`. -/
def updConst (x y : UIdx m ℓ k) : Prop := U.entry x y = .one ∨ U.entry x y = .neg

/-- The parameter at a position, if any. -/
noncomputable def updPar (x y : UIdx m ℓ k) : Option (Fin m) :=
  match U.entry x y with
  | .par t => some t
  | _ => none

/-- The leaf order: inputs, then for each step its update equation and updated variable, then the
final equations, then for each observation its equation and variable. -/
def updKey : UIdx m ℓ k ⊕ UIdx m ℓ k → ℕ
  | .inr (.inr (.inl j)) => j
  | .inl (.inl t) => ℓ + 2 * t
  | .inr (.inl t) => ℓ + 2 * t + 1
  | .inl (.inr (.inl i)) => ℓ + 2 * m + i
  | .inl (.inr (.inr o)) => 2 * ℓ + 2 * m + 2 * o
  | .inr (.inr (.inr o)) => 2 * ℓ + 2 * m + 2 * o + 1

/-- The constant positions in the update equation of step `t`: its new variable and the previous
holder of the target row. -/
theorem updConst_inl {t : Fin m} {y : UIdx m ℓ k} (h : U.updConst (.inl t) y) :
    y = .inl t ∨ U.ver t (U.tgt t) = some y := by
  by_cases h1 : y = .inl t
  · exact Or.inl h1
  · by_cases h2 : U.ver t (U.tgt t) = some y
    · exact Or.inr h2
    · exfalso
      simp only [updConst, entry, h1, h2, ↓reduceIte] at h
      split_ifs at h <;> simp at h

/-- The constant position in the row of a final equation is the final holder of its pivot row. -/
theorem updConst_piv {i : Fin ℓ} {y : UIdx m ℓ k} (h : U.updConst (.inr (.inl i)) y) :
    U.ver m (U.piv i) = some y := by
  by_contra h1
  simp [updConst, entry, h1] at h

/-- The constant positions in an observation equation: its variable and the final holder of the
observed row. -/
theorem updConst_obs {o : Fin k} {y : UIdx m ℓ k} (h : U.updConst (.inr (.inr o)) y) :
    y = .inr (.inr o) ∨ U.ver m (U.obs o) = some y := by
  by_cases h1 : y = .inr (.inr o)
  · exact Or.inl h1
  · by_cases h2 : U.ver m (U.obs o) = some y
    · exact Or.inr h2
    · exfalso
      simp [updConst, entry, h1, h2] at h

/-- **The constant positions form a forest**, with leaves given by `updKey`. -/
theorem leafOrder_upd : LeafOrder U.updConst (updKey (m := m) (ℓ := ℓ) (k := k)) where
  inj := by
    rintro (x | x) (y | y) e <;> rcases x with t | i | o <;> rcases y with t' | i' | o' <;>
      simp only [updKey] at e <;>
      first
      | (exfalso; omega)
      | (have : (t : ℕ) = t' := by omega
         rw [Fin.ext this])
      | (have : (i : ℕ) = i' := by omega
         rw [Fin.ext this])
      | (have : (o : ℕ) = o' := by omega
         rw [Fin.ext this])
  row := by
    intro r c c' h h' hk hk'
    rcases r with t | i | o
    · rcases U.updConst_inl h with rfl | h1
      · simp only [updKey] at hk; omega
      rcases U.updConst_inl h' with rfl | h2
      · simp only [updKey] at hk'; omega
      exact Option.some_injective _ (h1.symm.trans h2)
    · exact Option.some_injective _ ((U.updConst_piv h).symm.trans (U.updConst_piv h'))
    · rcases U.updConst_obs h with rfl | h1
      · simp only [updKey] at hk; omega
      rcases U.updConst_obs h' with rfl | h2
      · simp only [updKey] at hk'; omega
      exact Option.some_injective _ (h1.symm.trans h2)
  col := by
    -- the rows of smaller key with a constant entry in a column
    have key : ∀ (c r : UIdx m ℓ k), U.updConst r c →
        updKey (m := m) (ℓ := ℓ) (k := k) (.inl r) < updKey (.inr c) →
          (∃ t, c = .inl t ∧ r = .inl t) ∨ ∃ o, c = .inr (.inr o) ∧ r = .inr (.inr o) := by
      intro c r h hk
      rcases r with t | i | o
      · rcases U.updConst_inl h with rfl | h1
        · exact Or.inl ⟨t, rfl, rfl⟩
        · rcases U.ver_spec t _ c h1 with ⟨s, rfl, hs, -⟩ | ⟨j, rfl, -⟩
          · simp only [updKey] at hk; omega
          · simp only [updKey] at hk; omega
      · have h1 := U.updConst_piv h
        rcases U.ver_spec m _ c h1 with ⟨s, rfl, hs, -⟩ | ⟨j, rfl, -⟩
        · simp only [updKey] at hk; omega
        · simp only [updKey] at hk; omega
      · rcases U.updConst_obs h with rfl | h1
        · exact Or.inr ⟨o, rfl, rfl⟩
        · rcases U.ver_spec m _ c h1 with ⟨s, rfl, hs, -⟩ | ⟨j, rfl, -⟩
          · simp only [updKey] at hk; omega
          · simp only [updKey] at hk; omega
    intro c r r' h h' hk hk'
    rcases key c r h hk with ⟨t, rfl, rfl⟩ | ⟨o, rfl, rfl⟩ <;>
      rcases key _ r' h' hk' with ⟨t', e, rfl⟩ | ⟨o', e, rfl⟩ <;> cases e <;> rfl

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀}

/-- **The parameter pattern of the scalar update square**: entries `±1` at constant positions,
`-q_t` at the single position of `q_t`. -/
theorem paramPattern_upd (q : Fin m → K) :
    ParamPattern v (U.square q) U.updConst U.updPar fun t => v (q t) where
  const x y hne hpar := by
    simp only [updPar] at hpar
    simp only [square] at hne ⊢
    rcases he : U.entry x y with _ | _ | _ | t
    · rw [he] at hne; exact absurd rfl hne
    · exact ⟨Or.inl he, AddValuation.map_one v⟩
    · exact ⟨Or.inr he, by simp [UEntry.eval, AddValuation.map_neg]⟩
    · rw [he] at hpar; cases hpar
  param x y t hpar := by
    simp only [updPar] at hpar
    simp only [square]
    rcases he : U.entry x y with _ | _ | _ | t' <;> rw [he] at hpar
    · cases hpar
    · cases hpar
    · cases hpar
    · cases hpar
      simp [UEntry.eval, AddValuation.map_neg]
  inj x y x' y' t hp hp' := by
    -- a parameter position lies in the update equation of its step
    have loc : ∀ x y t, U.updPar x y = some t → x = .inl t ∧ U.ver t (U.src t) = some y := by
      intro x y t hp
      simp only [updPar] at hp
      rcases x with s | i | o
      · simp only [entry] at hp
        split_ifs at hp with h1 h2 h3
        cases hp
        exact ⟨rfl, h3⟩
      · simp only [entry] at hp
        split_ifs at hp
      · simp only [entry] at hp
        split_ifs at hp
    obtain ⟨rfl, h1⟩ := loc x y t hp
    obtain ⟨rfl, h2⟩ := loc x' y' t hp'
    exact ⟨rfl, Option.some_injective _ (h1.symm.trans h2)⟩

/-- A nonsingular square has a matching of finite cost. -/
theorem exists_matchCost_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K}
    (hM : M.det ≠ 0) : ∃ σ : Perm ι, matchCost v M σ ≠ ⊤ := by
  by_contra hall
  push Not at hall
  refine hM ?_
  rw [Matrix.det_apply]
  refine sum_eq_zero fun σ _ => ?_
  obtain ⟨c, hc⟩ : ∃ c, M (σ c) c = 0 := by
    by_contra hz
    push Not at hz
    refine absurd (hall σ) ?_
    refine sum_induction _ (· ≠ ⊤) (fun a b ha hb => add_ne_top.2 ⟨ha, hb⟩) zero_ne_top
      fun c _ => fun h => hz c ((AddValuation.top_iff v).1 h)
  rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ c) hc, smul_zero]

/-- **At independent parameter values a nonsingular update square has a unique least cost
matching.** -/
theorem isUniqueLeast_upd {q : Fin m → K} (hw : IndepVals fun t => v (q t))
    (hdet : (U.square q).det ≠ 0) : ∃ σ₀, IsUniqueLeast v (U.square q) σ₀ :=
  isUniqueLeast_par U.leafOrder_upd (U.paramPattern_upd q) hw (exists_matchCost_ne_top hdet)

/-- **At independent parameter values every cofactor of the update square with a matching has a
unique least cost matching.** -/
theorem cofUnique_upd {q : Fin m → K} (hw : IndepVals fun t => v (q t)) (i j : UIdx m ℓ k) :
    CofUnique v (U.square q) i j :=
  cofUnique_par U.leafOrder_upd (U.paramPattern_upd q) hw i j

end UpdSystem

end Counting

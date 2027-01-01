module

public import SchubertCounting.Paper.CountingPrimeDescLayer
public import SchubertCounting.Paper.CountingPrimeData
public import SchubertCounting.Paper.CountingPrimeLeadingFP

/-!
# Acyclic descriptions of the entries of the data at one prime

The entries of `H` and of `E` are entries of the product of shears `X(q)` (with factors
`I + E_{i+1,i}(q_j)` at the omitted letters) or constants; the product has an acyclic description
with `O(ℓ(a) n)` vertices.

* `Counting.shearSteps`: the shears of `X(q)` at `x_i = U_i` as labelled layers;
  `Counting.shearX_xLetter_eq`: `X(U) = ∏ L_t` (`Counting.AcycDesc.layerMat`).
* `Counting.shearDesc`: the layered description of an entry of `X(U)`
  (`Counting.val_shearDesc`).
* `Counting.primeDescB`, `Counting.primeDescObs`: descriptions of the entries of the blocks
  `B_f` of `primeData` and of the polynomial rows `primeObs` of `E_0`
  (`Counting.val_primeDescB`, `Counting.val_primeDescObs`).
-/

@[expose] public section

namespace Counting

open Matrix AcycDesc

variable {p : ℕ} [Fact p.Prime]

/-- The label of the parameter `t`: the letter `U_t` if `t < r`, else the constant `1`. -/
def parLab (r t : ℕ) : ℕ ⊕ Fin r := if h : t < r then .inr ⟨t, h⟩ else .inl 1

/-- The shears of `shearList σ word choices` as labelled layers, the parameters numbered from
`t`. -/
def shearSteps {n : ℕ} (r : ℕ) : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool → ℕ →
    List (ℕ × ℕ × (ℕ ⊕ Fin r))
  | _, [], _, _ => []
  | _, _ :: _, [], _ => []
  | σ, i :: word, true :: choices, t => shearSteps r (σ * adjSwap i) word choices t
  | σ, i :: word, false :: choices, t =>
      ((σ (letterRight i)).val, (σ (letterLeft i)).val, parLab r t) ::
        shearSteps r σ word choices (t + 1)

/-- The description with one edge labelled by the constant `c`. -/
def constDesc (r c : ℕ) : AcycDesc p r := ⟨2, [(0, 1, .inl c)]⟩

/-- The description with no path. -/
def zeroDesc (r : ℕ) : AcycDesc p r := ⟨2, []⟩

/-- The constant description has the constant as its value. -/
theorem val_constDesc (r c : ℕ) :
    (constDesc (p := p) r c).val = MonoidAlgebra.single 1 (c : ZMod p) := by
  simp [constDesc, val, walk, labVal]

/-- The description with no path has value zero. -/
theorem val_zeroDesc (r : ℕ) : (zeroDesc (p := p) r).val = 0 := by
  simp [zeroDesc, val, walk]

variable {n : ℕ} (a z : Equiv.Perm (Fin n))

/-- The label of parameter `t` has value the letter `x_t`. -/
theorem labVal_parLab (t : ℕ) :
    labVal (p := p) (parLab (paramCount a z) t) = xLetter a z (ZMod p) t := by
  unfold parLab xLetter
  split_ifs <;> simp [labVal, MonoidAlgebra.one_def]

/-- The layer matrix of a labelled entry is the corresponding shear. -/
theorem layerMat_shear (x y : Fin n) (l : ℕ ⊕ Fin (paramCount a z)) :
    layerMat (p := p) n (x.val, y.val, l) = shear x y (labVal l) := by
  refine Matrix.ext fun b c => ?_
  simp only [layerMat, of_apply, shear, Matrix.add_apply, Matrix.one_apply, single_apply,
      Fin.val_inj]
  congr 1
  by_cases h1 : b = x
  · subst h1
    by_cases h2 : c = y
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

/-- The labelled entries of the shear steps have row and column below `n`. -/
theorem shearSteps_lt : ∀ (σ : Equiv.Perm (Fin n)) word choices t,
    ∀ e ∈ shearSteps (paramCount a z) σ word choices t, e.1 < n ∧ e.2.1 < n
  | _, [], _, _ => by simp [shearSteps]
  | _, _ :: _, [], _ => by simp [shearSteps]
  | σ, i :: word, true :: choices, t => by
    rw [shearSteps]; exact shearSteps_lt _ word choices t
  | σ, i :: word, false :: choices, t => by
    rw [shearSteps]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Fin.isLt _, Fin.isLt _⟩
    · exact shearSteps_lt σ word choices (t + 1) e he

/-- The product of the shears at the letters is the product of the layer matrices. -/
theorem shearList_xLetter : ∀ (σ : Equiv.Perm (Fin n)) word choices t,
    shearList σ word choices (fun j => xLetter a z (ZMod p) (j + t)) =
      ((shearSteps (paramCount a z) σ word choices t).map (layerMat n)).prod
  | _, [], _, _ => by simp [shearList, shearSteps]
  | _, _ :: _, [], _ => by simp [shearList, shearSteps]
  | σ, i :: word, true :: choices, t => by
    rw [shearList, shearSteps]; exact shearList_xLetter (σ * adjSwap i) word choices t
  | σ, i :: word, false :: choices, t => by
    rw [shearList, shearSteps, List.map_cons, List.prod_cons, layerMat_shear, labVal_parLab,
      zero_add, ← shearList_xLetter σ word choices (t + 1)]
    congr 2
    funext j
    rw [add_assoc, add_comm 1 t]

/-- **`X(U)` is the product of the layers of `shearSteps`.** -/
theorem shearX_xLetter_eq :
    shearX a z (xLetter a z (ZMod p)) =
      ((shearSteps (paramCount a z) 1 (insertionWord a) (scanChoices a z) 0).map
        (layerMat n)).prod := by
  rw [shearX, ← shearList_xLetter]
  rfl

/-- The layered description of the entry `(x, y)` of `X(U)`. -/
def shearDesc (x y : Fin n) : AcycDesc p (paramCount a z) :=
  layDesc n (shearSteps (paramCount a z) 1 (insertionWord a) (scanChoices a z) 0) x y

/-- The layered description of an entry of `X(U)` has that entry as its value. -/
theorem val_shearDesc (x y : Fin n) :
    (shearDesc (p := p) a z x y).val = shearX a z (xLetter a z (ZMod p)) x y := by
  rw [shearDesc, val_layDesc _ (shearSteps_lt a z _ _ _ _), shearX_xLetter_eq]

variable {a' : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))

/-- The constant entries of `H`: the update rows at `y = 1`. -/
def sqConst (w : (chartCols a' z).NewIdx) (v : PrimeVar a' z) : ZMod p :=
  if (chartCols a' z).rowOf v = w.1.2 then
    (if (chartCols a' z).verOf v = .inr w.1.1 then 1 else 0) -
      (if (chartCols a' z).verOf v = (chartCols a' z).hold w.1.1 ((chartCols a' z).p w.1.1)
        then 1 else 0) +
      (if (chartCols a' z).verOf v = (chartCols a' z).hold w.1.1 ((chartCols a' z).c w.1.1)
        then 1 else 0)
  else 0

/-- The description of an entry of `H`: an entry of `X(U)` on the anchor rows, a constant on
the update rows. -/
noncomputable def sqDesc : PrimeVar a' z → PrimeVar a' z → AcycDesc p (paramCount a z)
  | .inl w, v => if (chartCols a' z).verOf v = (chartCols a' z).hold (chartSteps a' z).length
      (anchorRows z L (allowedEquiv a' z w)).col then
        shearDesc a z (anchorRows z L (allowedEquiv a' z w)).row ((chartCols a' z).rowOf v)
      else zeroDesc _
  | .inr w, v => constDesc _ (sqConst (p := p) z w v).val

/-- The description of an entry of the square has that entry as its value. -/
theorem val_sqDesc (u v : PrimeVar a' z) :
    (sqDesc (p := p) a z L u v).val = primeSqPoly a a' z L (ZMod p) u v := by
  cases u with
  | inl w =>
    simp only [sqDesc, primeSqPoly, ColSystem.sq]
    split_ifs
    · exact val_shearDesc a z _ _
    · exact val_zeroDesc _
  | inr w =>
    rw [sqDesc, val_constDesc, ZMod.natCast_zmod_val]
    have hs : ∀ x : ZMod p, MonoidAlgebra.single (1 : FreeMonoid (Fin (paramCount a z))) x =
        MonoidAlgebra.singleOneRingHom x := fun _ => rfl
    rw [hs]
    simp only [sqConst, primeSqPoly, ColSystem.sq, apply_ite MonoidAlgebra.singleOneRingHom,
      map_add, map_sub, map_one, map_zero]

/-- **The descriptions of the entries of the blocks `B_f`** of `primeData`. -/
noncomputable def primeDescB {s m : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
    (f : Fin m) (i j : Fin s) : AcycDesc p (paramCount a z) :=
  if (chartCols a' z).rowBlk (eS.symm i) = (eF.symm f).1 ∧
      (chartCols a' z).verOf (eS.symm j) = (eF.symm f).2 then
    sqDesc a z L (eS.symm i) (eS.symm j)
  else zeroDesc _

/-- **The descriptions of the polynomial rows of `E_0`.** -/
def primeDescObs {s t : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eO : LowerPos n ≃ Fin t) (i : Fin t)
    (j : Fin s) : AcycDesc p (paramCount a z) :=
  if (chartCols a' z).verOf (eS.symm j) = (chartCols a' z).hold (chartSteps a' z).length
      (eO.symm i).col then
    shearDesc a z (eO.symm i).row ((chartCols a' z).rowOf (eS.symm j))
  else zeroDesc _

variable {s m t : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
  (eO : LowerPos n ≃ Fin t)

/-- **The data given by the descriptions is the data at one prime.** -/
theorem descData_primeDescB (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ) (gs : ℤ) :
    descData (primeDescB (p := p) a z L eS eF) (primeData L (ZMod p) eS eF κ τ gs).a
      (primeData L (ZMod p) eS eF κ τ gs).b (primeData L (ZMod p) eS eF κ τ gs).g =
      primeData L (ZMod p) eS eF κ τ gs := by
  unfold descData
  congr 1
  funext f
  refine Matrix.ext fun i j => ?_
  show (primeDescB a z L eS eF f i j).val =
    (chartCols a' z).incBlock (primeSqPoly a a' z L (ZMod p)) (eF.symm f) (eS.symm i) (eS.symm j)
  rw [primeDescB, ColSystem.incBlock]
  split_ifs
  · exact val_sqDesc a z L _ _
  · exact val_zeroDesc _

/-- **The polynomial rows given by the descriptions are those of the data at one prime.** -/
theorem descObs_primeDescObs :
    descObs (primeDescObs (p := p) a z eS eO) = primeObs (ZMod p) eS eO := by
  refine Matrix.ext fun i j => ?_
  show (primeDescObs a z eS eO i j).val = primeObsPoly a a' z (ZMod p) (eO.symm i) (eS.symm j)
  rw [primeDescObs, primeObsPoly, ColSystem.obs]
  split_ifs
  · exact val_shearDesc a z _ _
  · exact val_zeroDesc _

end Counting

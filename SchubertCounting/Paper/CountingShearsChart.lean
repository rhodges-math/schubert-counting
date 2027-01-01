module

public import SchubertCounting.Paper.CountingShearsUpper
public import SchubertCounting.Paper.CountingWordsShears

/-!
# The shear charts `X(q)` and the open Richardson varieties `R_{a,z}`

Matrix form of the charts and of the first step in recovering the shear parameters, over any ring
of blocks `Q`.
The flag `F_z` is `P_z E•`, represented by `permBlock z`. A flag is represented by an invertible
matrix `g`, up to `g ↦ g b` with `b ∈ B⁺`.

* `InLowerOrbit z g`: `g = X P_z b` with `X` lower unitriangular and `b ∈ B⁺`, i.e. the flag
  `g E•` lies in `B⁻ F_z`.
* `InRichardson a z g`: `g ∈ B⁺ P_a B⁺` and `InLowerOrbit z g`; this is `R_{a,z} = B⁺ F_a ∩ B⁻ F_z`
  at the level of representatives.
* `shearX a z q`: the product `X(q)` of the shears of §2.4 for the insertion word of `a`, scanned
  backwards from `z`; the `j`th omission (from `0`) carries `q j`. The paper's `Y` and `Z` are
  `shearX a' z` and `shearX a v`.
* `chartMatrix a z q`: the factor product. `chartMatrix_eq` shows it equals `X(q) P_z`, and
  `inRichardson_chartMatrix` gives the lower and upper orbit conditions for every block size.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The flag `g E•` lies in the lower orbit `B⁻ F_z`: `g = X P_z b` with `X` lower
unitriangular and `b ∈ B⁺`. -/
def InLowerOrbit (z : Equiv.Perm (Fin n)) (g : Matrix (Fin n) (Fin n) Q) : Prop :=
  ∃ X b : Matrix (Fin n) (Fin n) Q, IsLowerUni X ∧ InUpperBorel b ∧ g = X * permBlock z * b

/-- **The open Richardson variety** `R_{a,z} = B⁺ F_a ∩ B⁻ F_z` (2.10), on representatives:
`g E•` lies in both orbits. -/
def InRichardson (a z : Equiv.Perm (Fin n)) (g : Matrix (Fin n) (Fin n) Q) : Prop :=
  InUpperOrbit a g ∧ InLowerOrbit z g

/-- The choices of the backwards scan of the insertion word of `a` from `z`. -/
def scanChoices (a z : Equiv.Perm (Fin n)) : List Bool := (backwardScan (insertionWord a) z).2

/-- The number of shear parameters: the omissions of the scan, `ℓ(a) - ℓ(z)` for `z ≤ a`
(`paramCount_eq`). -/
def paramCount (a z : Equiv.Perm (Fin n)) : ℕ := (scanChoices a z).count false

/-- **The shear product `X(q)` of §2.4** for the pair `(a, z)`: the product, in order, of the
shears `I + E_{cp}(q_j)` recorded by the forward reading of the insertion word of `a` with the
scan from `z`. The paper's `Y(y)` and `Z(ζ)` are `shearX a' z y` and `shearX a v ζ`. -/
def shearX (a z : Equiv.Perm (Fin n)) (q : ℕ → Q) : Matrix (Fin n) (Fin n) Q :=
  shearList 1 (insertionWord a) (scanChoices a z) q

/-- **The factor product** for the pair `(a, z)`: `P_{s_i}` at the selected letters and
`I + E_{i+1,i}(q_j)` at the omitted ones of the insertion word of `a`. -/
def chartMatrix (a z : Equiv.Perm (Fin n)) (q : ℕ → Q) : Matrix (Fin n) (Fin n) Q :=
  factorProd (insertionWord a) (scanChoices a z) q

/-- A finite parameter list extended by `1`, so that it can be read by `shearX`. -/
def extendParams {d : ℕ} (x : Fin d → Q) : ℕ → Q := fun j => if h : j < d then x ⟨j, h⟩ else 1

/-- The extended parameters are invertible when the given ones are. -/
theorem isUnit_extendParams {d : ℕ} {x : Fin d → Q} (hx : ∀ j, IsUnit (x j)) (j : ℕ) :
    IsUnit (extendParams x j) := by
  unfold extendParams
  split_ifs
  · exact hx _
  · exact isUnit_one

/-- For `z ≤ a` there are `ℓ(a) - ℓ(z)` parameters. -/
theorem paramCount_eq {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    paramCount a z = (permutationCoxeterSystem n).length a -
      (permutationCoxeterSystem n).length z :=
  (insertion_shears a z hz).2.2.2.2.1

/-- The shear product depends only on the parameters of the omissions. -/
theorem shearList_congr (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) {q q' : ℕ → Q} (h : ∀ j, j < choices.count false → q j = q' j) :
    shearList σ word choices q = shearList σ word choices q' := by
  induction word generalizing σ choices q q' with
  | nil => simp [shearList]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearList]
    | cons c choices =>
      cases c with
      | true => exact ih _ _ fun j hj => h j (by simpa using hj)
      | false =>
        simp only [shearList]
        rw [h 0 (by simp), ih _ _ fun j hj => h (j + 1) (by simp; omega)]

/-- `X(q)` depends only on its first `paramCount a z` parameters. -/
theorem shearX_congr (a z : Equiv.Perm (Fin n)) {q q' : ℕ → Q}
    (h : ∀ j, j < paramCount a z → q j = q' j) : shearX a z q = shearX a z q' :=
  shearList_congr _ _ _ h

/-- **`X(q)` is lower unitriangular** for `z ≤ a`. -/
theorem isLowerUni_shearX {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (q : ℕ → Q) :
    IsLowerUni (shearX a z q) := by
  have h := isLowerUni_shearList_scan (Q := Q) (insertionWord a) z q
  rwa [(insertion_shears a z hz).1] at h

/-- **The factor product is `X P_z`**: moving all exchanges to the right conjugates each shear
of the factor product to the recorded root. -/
theorem chartMatrix_eq {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (q : ℕ → Q) :
    chartMatrix a z q = shearX a z q * permBlock z := by
  have h := scan_permBlock_mul_factorProd (Q := Q) (insertionWord a) z q
  rw [(insertion_shears a z hz).1, permBlock_one, Matrix.one_mul] at h
  exact h

/-- The scan makes one choice per letter. -/
theorem length_scanChoices (a z : Equiv.Perm (Fin n)) :
    (scanChoices a z).length = (insertionWord a).length :=
  length_backwardScan _ _

/-- **The lower orbit condition**: the flag of the factor product lies in `B⁻ F_z`. -/
theorem inLowerOrbit_chartMatrix {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (q : ℕ → Q) :
    InLowerOrbit z (chartMatrix a z q) :=
  ⟨shearX a z q, 1, isLowerUni_shearX hz q, inUpperBorel_one, by
    rw [chartMatrix_eq hz, Matrix.mul_one]⟩

/-- **The upper orbit condition**: for invertible parameters, the flag of the factor product lies in
`B⁺ F_a`, for every ring of blocks. -/
theorem inUpperOrbit_chartMatrix (a z : Equiv.Perm (Fin n)) {q : ℕ → Q}
    (hq : ∀ j, IsUnit (q j)) : InUpperOrbit a (chartMatrix a z q) := by
  have h := inUpperOrbit_factorProd (insertionWord a) (scanChoices a z)
    (length_scanChoices a z) q hq (leftAscents_of_isReduced (isReduced_insertionWord a))
  rwa [wordPerm_insertionWord] at h

/-- **The chart lands in `R_{a,z}`**: for `z ≤ a` and invertible parameters, `X(q) F_z`
lies in `B⁺ F_a ∩ B⁻ F_z`, for every block size. -/
theorem inRichardson_chartMatrix {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {q : ℕ → Q} (hq : ∀ j, IsUnit (q j)) :
    InRichardson a z (chartMatrix a z q) :=
  ⟨inUpperOrbit_chartMatrix a z hq, inLowerOrbit_chartMatrix hz q⟩

end Counting

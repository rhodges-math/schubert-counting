module

public import SchubertCounting.Paper.CountingDeodharOpenPoints
public import SchubertCounting.Paper.CountingValuedChartUnique

/-! # Polynomial numerator and denominator lists for any word chart -/

@[expose] public section

namespace Counting

open Matrix

noncomputable section

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
local notation "Mat" => Matrix (Fin n) (Fin n)

/-- Strip a selected permutation factor from an ordinary upper-cell representative. -/
def deodharStripSelected (i : Fin (n - 1)) (A : Mat R) : Mat R :=
  permBlock (adjSwap i) * A * permBlock (adjSwap i)

/-- Strip an omitted lower shear, clearing the denominator of its coefficient. -/
def deodharStripOmitted (i : Fin (n - 1)) (A : Mat R) : Mat R :=
  let L := letterLeft i
  let T := letterRight i
  (A L T • A - single T L (A T T) * A) * permBlock (adjSwap i)

/-- The successive observation pairs for chosen omissions. A pair `(u,v)` gives the
parameter `v/u` where both entries are units. The matrices can be read with no division. -/
def deodharWordReadPairs : List (Fin (n - 1)) → List Bool → Mat R → List (R × R)
  | [], _, _ => []
  | _ :: _, [], _ => []
  | i :: word, true :: choices, A => deodharWordReadPairs word choices (deodharStripSelected i A)
  | i :: word, false :: choices, A =>
    (A (letterLeft i) (letterRight i), A (letterRight i) (letterRight i)) ::
      deodharWordReadPairs word choices (deodharStripOmitted i A)

/-- The coordinates in the readback list are indexed exactly by omitted positions in order. -/
theorem length_deodharWordReadPairs {word : List (Fin (n - 1))} {choices : List Bool} (A : Mat R)
    (h : choices.length = word.length) :
        (deodharWordReadPairs word choices A).length = choices.count false := by
  induction word generalizing choices A with
  | nil =>
    have h0 : choices = [] := List.length_eq_zero_iff.mp h
    simp [h0, deodharWordReadPairs]
  | cons i word ih =>
    cases choices with
    | nil => simp at h
    | cons c choices =>
      have ht : choices.length = word.length := by simpa using h
      cases c <;> simp [deodharWordReadPairs, ih _ ht]

/-- The two strip operations commute with coefficient algebra maps. -/
theorem deodharStripSelected_map (f : R →+* S) (i : Fin (n - 1)) (A : Mat R) :
    (deodharStripSelected i A).map f = deodharStripSelected i (A.map f) := by
  simp only [deodharStripSelected, Matrix.map_mul, permBlock_map_hom]

/-- Stripping an omitted letter commutes with ring homomorphisms. -/
theorem deodharStripOmitted_map (f : R →+* S) (i : Fin (n - 1)) (A : Mat R) :
    (deodharStripOmitted i A).map f = deodharStripOmitted i (A.map f) := by
  simp only [deodharStripOmitted, Matrix.map_mul, Matrix.map_sub _ (map_sub f),
    Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_single, permBlock_map_hom]
  rfl

/-- The read pairs commute with ring homomorphisms. -/
theorem deodharWordReadPairs_map (f : R →+* S) (word : List (Fin (n - 1))) (ch : List Bool)
    (A : Mat R) :
    (deodharWordReadPairs word ch A).map (Prod.map f f) =
      deodharWordReadPairs word ch (A.map f) := by
  induction word generalizing ch A with
  | nil => rfl
  | cons i word ih =>
    cases ch with
    | nil => rfl
    | cons c ch =>
      cases c with
      | false => simp only [deodharWordReadPairs, List.map_cons, ih, deodharStripOmitted_map]; rfl
      | true => simp only [deodharWordReadPairs, ih, deodharStripSelected_map]

/-- A regular function whose unit locus is simultaneous readability of every pair. -/
def deodharWordReadValue (word : List (Fin (n - 1))) (ch : List Bool) (A : Mat R) : R :=
  ((deodharWordReadPairs word ch A).map fun uv => uv.1 * uv.2).prod

/-- The readback value commutes with ring homomorphisms. -/
theorem deodharWordReadValue_map (f : R →+* S) (word : List (Fin (n - 1))) (ch : List Bool)
    (A : Mat R) :
    f (deodharWordReadValue word ch A) = deodharWordReadValue word ch (A.map f) := by
  rw [deodharWordReadValue, deodharWordReadValue, ← deodharWordReadPairs_map f, map_list_prod,
    List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => map_mul f p.1 p.2

/-- The readback value is a unit exactly when both entries of every read pair are units. -/
theorem isUnit_deodharWordReadValue_iff (word : List (Fin (n - 1))) (ch : List Bool) (A : Mat R) :
    IsUnit (deodharWordReadValue word ch A) ↔
      ∀ p ∈ deodharWordReadPairs word ch A, IsUnit p.1 ∧ IsUnit p.2 := by
  unfold deodharWordReadValue
  generalize deodharWordReadPairs word ch A = L
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, IsUnit.mul_iff, IsUnit.mul_iff, ih]
    constructor
    · rintro ⟨hp, hL⟩ q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hL q hq
    · exact fun h => ⟨h _ (List.mem_cons_self ..), fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

end

end Counting

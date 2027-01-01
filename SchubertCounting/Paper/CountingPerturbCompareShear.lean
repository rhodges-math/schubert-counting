module

public import SchubertCounting.Paper.CountingPerturbUpdatePert
public import SchubertCounting.Paper.CountingShearsChart

/-! # The product of shears of a chart as an update system

Each prefix solve is implemented in the product of shears of the chart, as an update square. The
shear product `X(q)` of a chart is the product, in order, of the shears
`I + E_{c_j p_j}(q_j)` at the positions `chartPairs a z` (`shearX_eq_shearProd`). Applied to an
input from right to left, step `t` of the update square is the shear `m - 1 - t`
(`UpdSystem.ofPairs`, `prodTo_ofPairs`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The positions `(c, p)` of the shears `I + E_{cp}` recorded by the forward reading of a word
with choices, starting from the list `σ` (as in `shearList`). -/
def shearPairs : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool → List (Fin n × Fin n)
  | _, [], _ => []
  | _, _ :: _, [] => []
  | σ, i :: word, true :: choices => shearPairs (σ * adjSwap i) word choices
  | σ, i :: word, false :: choices =>
      (σ (letterRight i), σ (letterLeft i)) :: shearPairs σ word choices

/-- The product, in order, of the shears `I + E_{c_j p_j}(q_j)` at a list of positions. -/
def shearProd (L : List (Fin n × Fin n)) (q : ℕ → Q) : Matrix (Fin n) (Fin n) Q :=
  (List.ofFn fun j : Fin L.length => shear L[j].1 L[j].2 (q j)).prod

/-- The product of shears along a list starting with `p` splits off the shear on `p`. -/
theorem shearProd_cons (p : Fin n × Fin n) (L : List (Fin n × Fin n)) (q : ℕ → Q) :
    shearProd (p :: L) q = shear p.1 p.2 (q 0) * shearProd L fun j => q (j + 1) := by
  simp [shearProd, List.ofFn_succ]

/-- `shearList` is the product of the shears at `shearPairs`. -/
theorem shearList_eq_shearProd (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (q : ℕ → Q) :
    shearList σ word choices q = shearProd (shearPairs σ word choices) q := by
  induction word generalizing σ choices q with
  | nil => simp [shearList, shearPairs, shearProd]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearList, shearPairs, shearProd]
    | cons c choices =>
      cases c with
      | true => simp only [shearList, shearPairs]; exact ih _ _ _
      | false => simp only [shearList, shearPairs]; rw [shearProd_cons, ih]

/-- The two positions of each shear are distinct. -/
theorem shearPairs_ne (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) : ∀ p ∈ shearPairs σ word choices, p.1 ≠ p.2 := by
  induction word generalizing σ choices with
  | nil => simp [shearPairs]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearPairs]
    | cons c choices =>
      cases c with
      | true => simp only [shearPairs]; exact ih _ _
      | false =>
        simp only [shearPairs, List.mem_cons]
        rintro p (rfl | hp)
        · exact fun e => letterLeft_ne_letterRight i (σ.injective e).symm
        · exact ih _ _ p hp

/-- There is one shear for each omission. -/
theorem length_shearPairs (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (h : choices.length = word.length) :
    (shearPairs σ word choices).length = choices.count false := by
  induction word generalizing σ choices with
  | nil => cases choices <;> simp_all [shearPairs]
  | cons i word ih =>
    cases choices with
    | nil => simp at h
    | cons c choices =>
      simp only [List.length_cons, add_left_inj] at h
      cases c with
      | true => simp only [shearPairs, List.count_cons]; rw [ih _ _ h]; simp
      | false => simp only [shearPairs, List.count_cons, List.length_cons]; rw [ih _ _ h]; simp

/-- **The positions of the shears of the chart for `(a, z)`.** -/
def chartPairs (a z : Equiv.Perm (Fin n)) : List (Fin n × Fin n) :=
  shearPairs 1 (insertionWord a) (scanChoices a z)

/-- **`X(q)` is the product of the shears at `chartPairs`.** -/
theorem shearX_eq_shearProd (a z : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    shearX a z q = shearProd (chartPairs a z) q :=
  shearList_eq_shearProd _ _ _ _

/-- There are `paramCount a z` shears. -/
theorem length_chartPairs (a z : Equiv.Perm (Fin n)) :
    (chartPairs a z).length = paramCount a z :=
  length_shearPairs _ _ _ (length_scanChoices a z)

namespace UpdSystem

/-- **The update system of a product of shears**: step `t` (in order of application) is the
shear `m - 1 - t` of the list. -/
def ofPairs (L : List (Fin n × Fin n)) (hL : ∀ p ∈ L, p.1 ≠ p.2) {ℓ k : ℕ}
    (place : Fin ℓ → Fin n) (hp : Function.Injective place) (piv : Fin ℓ → Fin n)
    (obs : Fin k → Fin n) : UpdSystem n L.length ℓ k where
  tgt t := (L[L.length - 1 - t.val]'(by omega)).1
  src t := (L[L.length - 1 - t.val]'(by omega)).2
  tgt_ne t := hL _ (List.getElem_mem _)
  place := place
  place_inj := hp
  piv := piv
  obs := obs

/-- **The update square computes the product of shears**: with the parameters in order of
application, `prodTo` after all steps is the product of the shears in order. -/
theorem prodTo_ofPairs (L : List (Fin n × Fin n)) (hL : ∀ p ∈ L, p.1 ≠ p.2) {ℓ k : ℕ}
    (place : Fin ℓ → Fin n) (hp : Function.Injective place) (piv : Fin ℓ → Fin n)
    (obs : Fin k → Fin n) (q : ℕ → Q) :
    (ofPairs L hL place hp piv obs).prodTo (fun t => q (L.length - 1 - t)) L.length =
      shearProd L q := by
  have key : ∀ t (ht : t ≤ L.length),
      (ofPairs L hL place hp piv obs).prodTo (fun t => q (L.length - 1 - t)) t =
        (List.ofFn fun j : Fin t => shear (L[L.length - t + j]'(by omega)).1
          (L[L.length - t + j]'(by omega)).2 (q (L.length - t + j))).prod := by
    intro t
    induction t with
    | zero => intro; simp [prodTo]
    | succ t ih =>
      intro ht
      rw [prodTo, dite_eq_left (by omega), ih (by omega), List.ofFn_succ, List.prod_cons]
      congr 1
      · have e : L.length - 1 - t = L.length - (t + 1) := by omega
        simp only [ofPairs, Fin.val_zero, add_zero, e]
      · congr 1
        refine List.ofFn_inj.2 (funext fun j => ?_)
        have e : L.length - (t + 1) + (j.succ : ℕ) = L.length - t + j := by simp; omega
        simp only [e]
  rw [key _ le_rfl, shearProd]
  simp

end UpdSystem

end Counting

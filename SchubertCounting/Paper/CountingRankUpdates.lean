module

public import SchubertCounting.Paper.CountingRankChart
public import SchubertCounting.Paper.CountingIncidenceState
public import SchubertCounting.Paper.CountingRecoverIndex

/-!
# The appendix update equations and the two choices of terms

A register records the most recent variable at each lower position. Only changes
whose source register is already present introduce an equation or a new variable.
-/

@[expose] public section

namespace Counting.RankExample

open Counting.VecVer (posIdx_val prk)

/-- A chronological equation with its new and source variables and optional old variable. -/
structure ExampleUpdate where
  /-- The new destination variable. -/
  new : ℕ
  /-- The variable previously in the destination, if one exists. -/
  old : Option ℕ
  /-- The supplying variable. -/
  source : ℕ
  /-- The zero-based letter in the combined parameter list. -/
  letter : ℕ

/-- The row-order index `i(i+1)/2 + j` of the lower position `(i, j)`. -/
def positionNumber (i j : Fin 14) : ℕ := i.val * (i.val + 1) / 2 + j.val

/-- The register state: the latest variable at each lower position, the next fresh variable, and
the equations so far, most recent first. -/
structure ExampleRegister where
  /-- The latest variable at each lower position, if any. -/
  latest : Array (Option ℕ)
  /-- The next fresh variable. -/
  next : ℕ
  /-- The equations so far, most recent first. -/
  reverseUpdates : List ExampleUpdate

/-- The array of `105` register slots in which each listed position holds its listed variable and
the other slots are empty. -/
def sourceSlots (L : List ((Fin 14 × Fin 14) × ℕ)) : Array (Option ℕ) :=
  L.foldl (fun state ((i, j), k) => state.set! (positionNumber i j) (some k))
    (Array.replicate 105 none)

/-- The initial register: the source variables at their positions, numbered in order, and no
equations. -/
def initialRegister : ExampleRegister :=
  ⟨sourceSlots exampleSources.zipIdx, exampleSources.length, []⟩

/-- Record one change: if the source position holds a variable, a fresh variable at the target
satisfies the update equation with the old target variable and the source; otherwise the state
is unchanged. -/
def recordChange (state : ExampleRegister) (change : Incidence.Change 14) :
    ExampleRegister :=
  let source := positionNumber change.source.row change.source.col
  let target := positionNumber change.target.row change.target.col
  match state.latest[source]?.join with
  | none => state
  | some src =>
    let letter := change.parameter.elim id (16 + ·)
    let update := ⟨state.next, state.latest[target]?.join, src, letter⟩
    ⟨state.latest.set! target (some state.next), state.next + 1, update :: state.reverseUpdates⟩

/-- The register after all changes of the example schedule. -/
def finalRegister : ExampleRegister := exampleSchedule.foldl recordChange initialRegister

/-- The generated equations, ordered by update time. -/
def exampleUpdates : List ExampleUpdate := finalRegister.reverseUpdates.reverse

/-- Final variables at the lower triangular positions, in increasing position order. -/
def exampleOutputs : List ℕ := finalRegister.latest.toList.filterMap id

/-- The exact counts of variables, equations, binomials and outputs. -/
theorem example_update_counts :
    finalRegister.next = 412 ∧ exampleUpdates.length = 367 ∧
      (exampleUpdates.filter (fun update => update.old.isNone)).length = 60 ∧
      exampleOutputs.length = 105 := by
  decide +kernel

/-- The 307 omitted-term digits of the first appendix path. -/
def exampleDigits : List ℕ :=
  ["2200222200", "0222002122", "1112112211", "2221121221", "2221222222", "2221100022",
   "2222002222", "2001222222", "1221000100", "0022210002", "1000000000", "0000000000",
   "2210000200", "0002000002", "0000022222", "2100222222", "2212221000", "0220000022",
   "0000022000", "0022200000", "2220000022", "2000002222", "0000022220", "0000222200",
   "0002222200", "0002222200", "0002222200", "0002222220", "0000222222", "0000022222",
   "2200000"].flatMap fun s => s.toList.map fun c => c.toNat - '0'.toNat

/-- The second digits change the five indicated entries of the first path. -/
def secondDigits : List ℕ :=
  exampleDigits.zipIdx.map fun (d, i) =>
    match i + 1 with
    | 18 => 2
    | 26 => 0
    | 69 | 70 | 71 => 1
    | _ => d

/-- An equation term is a signed variable with either a unit or a single letter coefficient. -/
structure ExampleTerm where
  /-- The variable appearing in the term. -/
  vertex : ℕ
  /-- The letter multiplying the variable, when present. -/
  letter : Option ℕ
  /-- Whether the term has negative coefficient. -/
  negative : Bool

/-- The new, old and source terms of the elementary update in that order. -/
def ExampleUpdate.terms (update : ExampleUpdate) : List ExampleTerm :=
  ⟨update.new, none, true⟩ ::
    (update.old.toList.map fun old => ⟨old, none, false⟩) ++
      [⟨update.source, some update.letter, decide (16 ≤ update.letter)⟩]

/-- A pair of retained terms and the omitted term of a trinomial, if any. -/
structure ExampleChoice where
  /-- The first retained term in equation order. -/
  first : ExampleTerm
  /-- The second retained term in equation order. -/
  second : ExampleTerm
  /-- A trinomial's omitted term. -/
  omitted : Option ExampleTerm

/-- Decode the choices, reading one digit at each trinomial and no digit at each binomial. -/
def decodeChoices : List ExampleUpdate → List ℕ → Option (List ExampleChoice)
  | [], [] => some []
  | [], _ :: _ => none
  | update :: updates, digits =>
    match update.terms, digits with
    | [a, b], _ => (decodeChoices updates digits).map (⟨a, b, none⟩ :: ·)
    | [a, b, c], 0 :: ds => (decodeChoices updates ds).map (⟨b, c, some a⟩ :: ·)
    | [a, b, c], 1 :: ds => (decodeChoices updates ds).map (⟨a, c, some b⟩ :: ·)
    | [a, b, c], 2 :: ds => (decodeChoices updates ds).map (⟨a, b, some c⟩ :: ·)
    | _, _ => none

/-- Each digit list decodes into the 367 retained pairs and omits exactly 307 terms. -/
theorem example_path_counts :
    ([exampleDigits, secondDigits].all fun digits =>
      match decodeChoices exampleUpdates digits with
      | none => false
      | some path => decide (path.length = 367 ∧
          (path.filter (·.omitted.isSome)).length = 307)) = true := by
  decide +kernel


section Readback

variable {R : Type*} [Ring R]

private def positionOffset (i : ℕ) : ℕ := i * (i + 1) / 2

private theorem positionOffset_succ (i : ℕ) :
    positionOffset (i + 1) = positionOffset i + (i + 1) := by
  unfold positionOffset
  rw [show (i + 1) * (i + 1 + 1) = i * (i + 1) + (i + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by decide)]

private theorem positionOffset_monotone : Monotone positionOffset :=
  monotone_nat_of_le_succ fun i => by rw [positionOffset_succ]; omega

private theorem positionNumber_bound (e : LowerPos 14) :
    positionNumber e.row e.col < 105 := by
  change positionOffset e.row.val + e.col.val < 105
  have h : positionOffset (e.row.val + 1) ≤ positionOffset 14 :=
    positionOffset_monotone (Nat.succ_le_of_lt e.row.isLt)
  have hc := e.col_le_row
  rw [positionOffset_succ] at h
  change e.col.val ≤ e.row.val at hc
  change positionOffset e.row.val + (e.row.val + 1) ≤ 105 at h
  omega

private theorem positionNumber_injective : Function.Injective
    (fun e : LowerPos 14 => positionNumber e.row e.col) := by
  have hlt (e f : LowerPos 14) (h : e.row < f.row) :
      positionNumber e.row e.col < positionNumber f.row f.col := by
    change positionOffset e.row.val + e.col.val < positionOffset f.row.val + f.col.val
    have hc := e.col_le_row
    change e.col.val ≤ e.row.val at hc
    have hfo := positionOffset_monotone (Nat.succ_le_of_lt (Fin.lt_def.mp h))
    rw [positionOffset_succ] at hfo
    omega
  intro e f he
  rcases lt_trichotomy e.row f.row with hr | hr | hr
  · exact False.elim ((hlt e f hr).ne he)
  · apply LowerPos.ext hr
    have : positionOffset e.row.val + e.col.val = positionOffset f.row.val + f.col.val := he
    rw [hr] at this
    exact Fin.ext (Nat.add_left_cancel this)
  · exact False.elim ((hlt f e hr).ne he.symm)

/-- A numerical update uses the row parameter or the negative column parameter. -/
def ExampleUpdate.coefficientAt (u : ExampleUpdate) (x y : ℕ → R) : R :=
  if u.letter < 16 then x u.letter else -y (u.letter - 16)

/-- The equation associated to a fresh destination variable. -/
def ExampleUpdate.Holds (u : ExampleUpdate) (x y : ℕ → R) (v : ℕ → R) : Prop :=
  v u.new = (u.old.map v).getD 0 + u.coefficientAt x y * v u.source

/-- The value under `v` of the latest variable at a lower position, or zero if there is none. -/
def registerRead (v : ℕ → R) (S : ExampleRegister) (e : LowerPos 14) : R :=
  ((S.latest[positionNumber e.row e.col]?.join).map v).getD 0

private theorem recordChange_size (S : ExampleRegister) (c : Incidence.Change 14) :
    (recordChange S c).latest.size = S.latest.size := by
  cases h : S.latest[positionNumber c.source.row c.source.col]?.join <;>
    simp [recordChange, h]

private theorem recordChange_updates (S : ExampleRegister) (c : Incidence.Change 14) :
    ∀ u ∈ S.reverseUpdates, u ∈ (recordChange S c).reverseUpdates := by
  intro u hu
  cases h : S.latest[positionNumber c.source.row c.source.col]?.join with
  | none => simpa only [recordChange, h] using hu
  | some src =>
    simp only [recordChange, h]
    exact List.mem_cons_of_mem _ hu

private theorem recordChanges_updates (L : List (Incidence.Change 14)) (S : ExampleRegister) :
    ∀ u ∈ S.reverseUpdates, u ∈ (L.foldl recordChange S).reverseUpdates := by
  induction L generalizing S with
  | nil => exact fun _ hu => hu
  | cons c L ih =>
    exact fun u hu => ih (recordChange S c) u (recordChange_updates S c u hu)

private theorem recordChange_read (S : ExampleRegister) (c : Incidence.Change 14)
    (hSize : S.latest.size = 105) (x y : ℕ → R) (v : ℕ → R)
    (hBound : c.parameter.elim (· < 16) (fun _ => True))
    (hEq : ∀ u ∈ (recordChange S c).reverseUpdates, u.Holds x y v) :
    registerRead v (recordChange S c) = c.act x y (registerRead v S) := by
  cases hSource : S.latest[positionNumber c.source.row c.source.col]?.join with
  | none =>
    have hReg : recordChange S c = S := by simp only [recordChange, hSource]
    have hRead : registerRead v S c.source = 0 := by
      simp only [registerRead, hSource, Option.map_none, Option.getD_none]
    rw [hReg]
    funext e
    simp [Incidence.Change.act, hRead]
  | some src =>
    let t := positionNumber c.target.row c.target.col
    let u : ExampleUpdate := ⟨S.next, S.latest[t]?.join, src, c.parameter.elim id (16 + ·)⟩
    let T : ExampleRegister := ⟨S.latest.set! t (some S.next), S.next + 1, u :: S.reverseUpdates⟩
    have hReg : recordChange S c = T := by simp only [recordChange, hSource, T, t, u]
    have hReadSource : registerRead v S c.source = v src := by
      simp only [registerRead, hSource, Option.map_some, Option.getD_some]
    have hCoeff : u.coefficientAt x y = c.coefficient x y := by
      cases h : c.parameter with
      | inl j =>
        have hj : j < 16 := by simpa only [h, Sum.elim_inl] using hBound
        simp only [u, ExampleUpdate.coefficientAt, Incidence.Change.coefficient, h, Sum.elim_inl,
          id_eq, ite_eq_left hj]
      | inr j =>
        have hj : ¬ 16 + j < 16 := by omega
        simp only [u, ExampleUpdate.coefficientAt, Incidence.Change.coefficient, h, Sum.elim_inr,
          ite_eq_right hj, Nat.add_sub_cancel_left]
    have hu := hEq u (by rw [hReg]; exact List.mem_cons_self)
    have ht : t < S.latest.size := hSize ▸ positionNumber_bound c.target
    funext e
    by_cases he : e = c.target
    · subst e
      have hReadT : registerRead v T c.target = v S.next := by
        simp only [registerRead, T, Array.set!_eq_setIfInBounds, t,
          Array.getElem?_setIfInBounds_self_of_lt ht, Option.join_some, Option.map_some,
          Option.getD_some]
      rw [hReg, hReadT, Incidence.Change.act, ite_eq_left rfl, hReadSource]
      change v S.next = (S.latest[t]?.join.map v).getD 0 + u.coefficientAt x y * v src at hu
      rw [hCoeff] at hu
      exact hu
    · have hne : t ≠ positionNumber e.row e.col := fun h => he ((positionNumber_injective h).symm)
      simp only [hReg, registerRead, T, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_ne hne,
        Incidence.Change.act, ite_eq_right he, add_zero]

private theorem recordChanges_read (L : List (Incidence.Change 14)) (S : ExampleRegister)
    (hSize : S.latest.size = 105) (x y : ℕ → R) (v : ℕ → R)
    (hBound : ∀ c ∈ L, c.parameter.elim (· < 16) (fun _ => True))
    (hEq : ∀ u ∈ (L.foldl recordChange S).reverseUpdates, u.Holds x y v) :
    registerRead v (L.foldl recordChange S) = Incidence.applyChanges L x y (registerRead v S) := by
  induction L generalizing S with
  | nil => rfl
  | cons c L ih =>
    let T := recordChange S c
    have hTail := ih T ((recordChange_size S c).trans hSize)
      (fun d hd => hBound d (List.mem_cons_of_mem c hd)) hEq
    have hFirst := recordChange_read S c hSize x y v (hBound c List.mem_cons_self)
      (fun u hu => hEq u (recordChanges_updates L T u hu))
    change registerRead v (L.foldl recordChange T) =
      Incidence.applyChanges L x y (c.act x y (registerRead v S))
    rw [hTail, hFirst]

private theorem exampleSchedule_inputBounds :
    ∀ c ∈ exampleSchedule, c.parameter.elim (· < 16) (fun _ => True) := by
  have hCheck : exampleSchedule.all (fun c => c.parameter.elim (fun j => decide (j < 16))
      (fun _ => true)) = true := by decide +kernel
  intro c hc
  have h := (List.all_eq_true.mp hCheck) c hc
  cases he : c.parameter with
  | inl j => simpa only [he, Sum.elim_inl, decide_eq_true_eq] using h
  | inr j => trivial

/-- Read the unmodified source entries from a record assignment. -/
def exampleSourceRead (v : ℕ → R) : LowerPos 14 → R := registerRead v initialRegister

/-- Read the final incidence entries from a record assignment. -/
def exampleFinalRead (v : ℕ → R) : LowerPos 14 → R := registerRead v finalRegister

/-- Solving every recorded equation makes each final register equal to the
value of its interleaved elementary update computation. -/
theorem exampleUpdates_readback (x y : ℕ → R) (v : ℕ → R)
    (hEq : ∀ u ∈ exampleUpdates, u.Holds x y v) :
    exampleFinalRead v = Incidence.applyChanges exampleSchedule x y (exampleSourceRead v) := by
  exact recordChanges_read exampleSchedule initialRegister (by decide +kernel) x y v
    exampleSchedule_inputBounds (fun u hu => hEq u (List.mem_reverse.mpr hu))


private theorem exampleOutput_options :
    finalRegister.latest.toList = exampleOutputs.map some := by
  decide +kernel

/-- The row-major number used by the Appendix register agrees with the coded
lower-position ordering of the chart. -/
theorem examplePositionNumber_eq (e : LowerPos 14) :
    positionNumber e.row e.col = (posIdx 14 e).val := by
  rw [posIdx_val]
  have h : ∀ i j : Fin 14, j ≤ i → positionNumber i j = prk 14 (i.val * 14 + j.val) := by
    decide +kernel
  exact h e.row e.col e.col_le_row

/-- The listed final variable at a lower position reads the recovered register. -/
theorem exampleFinalRead_eq (v : ℕ → R) (e : LowerPos 14) :
    exampleFinalRead v e = v (exampleOutputs[(posIdx 14 e).val]'(by
      rw [example_update_counts.2.2.2]
      exact (posIdx 14 e).isLt)) := by
  have hget := congrArg (fun L : List (Option ℕ) => L[(posIdx 14 e).val]?) exampleOutput_options
  have hi : (posIdx 14 e).val < exampleOutputs.length := by
    rw [example_update_counts.2.2.2]
    exact (posIdx 14 e).isLt
  change finalRegister.latest.toList[(posIdx 14 e).val]? =
    (exampleOutputs.map some)[(posIdx 14 e).val]? at hget
  rw [Array.getElem?_toList, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some] at hget
  simp only [exampleFinalRead, registerRead, examplePositionNumber_eq, hget, Option.join_some,
    Option.map_some, Option.getD_some]



/-- The initial register contains no variable outside the entries allowed by
the common fixed flag. -/
theorem exampleSourceRead_eq_zero (v : ℕ → R) (e : LowerPos 14)
    (he : ¬ exampleZ.symm e.row ≤ exampleZ.symm e.col) :
    exampleSourceRead v e = 0 := by
  let i := positionNumber e.row e.col
  have hSource (p : (Fin 14 × Fin 14) × ℕ) (hp : p ∈ exampleSources.zipIdx) :
      positionNumber p.1.1 p.1.2 ≠ i := by
    have hm := (List.mem_filter.mp (List.fst_mem_of_mem_zipIdx hp)).1
    have ht := (List.mem_filter.mp (List.fst_mem_of_mem_zipIdx hp)).2
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hr
    by_cases hl : c ≤ r
    · simp only [hl, ite_true, Option.some.injEq] at hc
      rw [← hc]
      intro hw
      have hPos : (⟨(r, c), hl⟩ : LowerPos 14) = e := positionNumber_injective hw
      apply he
      have ha : exampleZ.symm r ≤ exampleZ.symm c := by
        simpa only [← hc, decide_eq_true_eq] using ht
      have hRow : r = e.row := congrArg (fun p : LowerPos 14 => p.row) hPos
      have hCol : c = e.col := congrArg (fun p : LowerPos 14 => p.col) hPos
      rwa [hRow, hCol] at ha
    · simp only [hl, ite_false] at hc
      cases hc
  have hFold (l : List ((Fin 14 × Fin 14) × ℕ))
      (hl : ∀ p ∈ l, positionNumber p.1.1 p.1.2 ≠ i) (S : Array (Option ℕ)) :
      (l.foldl (fun a ((r, c), k) => a.set! (positionNumber r c) (some k)) S)[i]? = S[i]? := by
    induction l generalizing S with
    | nil => rfl
    | cons p l ih =>
      simp only [List.foldl_cons]
      rw [ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)),
        Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (hl p List.mem_cons_self)]
  have hEntry : (sourceSlots exampleSources.zipIdx)[i]? =
      (Array.replicate 105 (none : Option ℕ))[i]? :=
    hFold exampleSources.zipIdx hSource (Array.replicate 105 none)
  have hEmpty : (Array.replicate 105 (none : Option ℕ))[i]? = some none := by
    rw [Array.getElem?_replicate, ite_eq_left (show i < 105 from positionNumber_bound e)]
  have hRead : (sourceSlots exampleSources.zipIdx)[positionNumber e.row e.col]? = some none :=
    hEntry.trans hEmpty
  simp only [exampleSourceRead, registerRead, initialRegister, hRead, Option.join_some,
    Option.map_none, Option.getD_none]


end Readback

end Counting.RankExample

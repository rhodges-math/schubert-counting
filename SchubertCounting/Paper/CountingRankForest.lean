module

public import SchubertCounting.Paper.CountingRankUpdates
public import SchubertCounting.Paper.CountingRankWalkData

/-!
# Propagation along the two rank-fourteen graphs

A traversal adds only new vertices. At a root it initializes the exponent to zero,
and when it follows a retained pair it propagates the existing root and adds the
difference of the two letter exponents.
-/

@[expose] public section

namespace Counting.RankExample

/-- Prepend the increment `+1` at the letter `plus` and `-1` at the letter `minus`, when present,
to an exponent increment list. -/
def adjust (plus minus : Option ℕ) (row : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  (plus.toList.map (fun i => (i, 1))) ++ (minus.toList.map (fun i => (i, -1))) ++ row

/-- An assignment of a root and an exponent row to a variable of the update system. -/
structure ExampleProfile where
  /-- The position, in the lower triangle, of the root output. -/
  root : ℕ
  /-- A list of exponent increments along the chosen path. -/
  increments : List (ℕ × ℤ)
  deriving DecidableEq

/-- The indicated column of the propagated exponent row. -/
def ExampleProfile.exponent (profile : ExampleProfile) (column : ℕ) : ℤ :=
  (profile.increments.filterMap fun (i, k) => if i = column then some k else none).sum

/-- Propagate a root and add the two directed letter increments along a retained edge. -/
def ExampleProfile.extend (p : ExampleProfile) (plus minus : Option ℕ) : ExampleProfile :=
  ⟨p.root, adjust plus minus p.increments⟩

/-- Propagate the entry at the vertex of `a` to the vertex of `b` through `step` with the two
letters; this fails unless the first vertex is filled and the second is empty. -/
def propagateWalk {α : Type} (step : Option ℕ → Option ℕ → α → α)
    (table : Array (Option α)) (a b : ExampleTerm) : Option (Array (Option α)) := do
  let parent ← table[a.vertex]?.join
  if (table[b.vertex]?.join).isSome then none else
    some (table.set! b.vertex (some (step a.letter b.letter parent)))

/-- One traversal step: a code below `105` places the root of that output at its vertex, and a
larger code propagates along a retained pair in the direction given by its parity. -/
def recordWalkWith {α : Type} (root : ℕ → α)
    (step : Option ℕ → Option ℕ → α → α) (outputs : Array ℕ) (path : Array ExampleChoice)
    (table : Array (Option α)) (code : ℕ) : Option (Array (Option α)) :=
  if code < 105 then
    (outputs[code]?).bind fun vertex =>
      if (table[vertex]?.join).isSome then none else
        some (table.set! vertex (some (root code)))
  else
    (path[(code - 105) / 2]?).bind fun pair =>
      let (a, b) := if (code - 105) % 2 = 0 then (pair.first, pair.second)
        else (pair.second, pair.first)
      propagateWalk step table a b

/-- The traversal step on profiles: a root starts with no increments and each retained edge adds
its two letter increments. -/
def recordWalk (outputs : Array ℕ) (path : Array ExampleChoice)
    (table : Array (Option ExampleProfile)) (code : ℕ) : Option (Array (Option ExampleProfile)) :=
  recordWalkWith (fun i => ⟨i, []⟩) (fun plus minus p => p.extend plus minus)
    outputs path table code

/-- Read the proposed traversal using the retained pairs themselves. -/
def walkProfiles (digits walk : List ℕ) : Option (Array (Option ExampleProfile)) :=
  (decodeChoices exampleUpdates digits).bind fun path =>
    walk.foldlM (recordWalk exampleOutputs.toArray path.toArray) (Array.replicate 412 none)

/-- The chosen term digits for either of the two paths. -/
def pathDigits (second : Bool) : List ℕ := if second then secondDigits else exampleDigits

/-- The proposed traversal for either of the two paths. -/
def pathWalk (second : Bool) : List ℕ := if second then secondWalk else firstWalk

/-- The computed root and exponent assignments, if the traversal succeeds. -/
def pathProfiles (second : Bool) : Option (Array (Option ExampleProfile)) :=
  walkProfiles (pathDigits second) (pathWalk second)

/-- Select the propagated profiles at the nonroot outputs in lexicographic order. -/
def nonrootProfiles (profiles : Array (Option ExampleProfile)) : List ExampleProfile :=
  exampleOutputs.zipIdx.filterMap fun (v, i) => do
    let profile ← profiles[v]?.join
    if profile.root = i then none else some profile

/-- The weight matrix takes exponent rows from the nonroot outputs. -/
def exampleExponentMatrix (second : Bool) : Matrix (Fin 60) (Fin 60) ℤ :=
  let rows := (nonrootProfiles ((pathProfiles second).getD #[])).toArray
  fun i j => (rows[i.val]?.map (·.exponent j.val)).getD 0

/-- All vertices are reached and every output root is at or before its output. -/
def walkChecks (second : Bool) : Bool :=
  match pathProfiles second with
  | none => false
  | some profiles =>
    decide (profiles.toList.countP (·.isSome) = 412 ∧ (nonrootProfiles profiles).length = 60) &&
      exampleOutputs.zipIdx.all (fun (v, i) =>
        match profiles[v]?.join with
        | none => false
        | some profile => decide (profile.root ≤ i))

private theorem lookup_mapped_join {α β : Type} (f : α → β)
    (table : Array (Option α)) (v : ℕ) :
    ((table.map (Option.map f))[v]?).join = (table[v]?.join).map f := by
  rw [Array.getElem?_map]
  cases table[v]? <;> rfl

private theorem propagateWalk_map {α β : Type} (f : α → β)
    (step : Option ℕ → Option ℕ → α → α) (step' : Option ℕ → Option ℕ → β → β)
    (hStep : ∀ plus minus a, f (step plus minus a) = step' plus minus (f a))
    (table : Array (Option α)) (a b : ExampleTerm) :
    (propagateWalk step table a b).map (Array.map (Option.map f)) =
      propagateWalk step' (table.map (Option.map f)) a b := by
  unfold propagateWalk
  simp only [lookup_mapped_join]
  cases hParent : table[a.vertex]?.join with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.isSome_map]
    by_cases h : (table[b.vertex]?.join).isSome
    · simp [h]
    · simp [h, hStep]

private theorem recordWalkWith_map {α β : Type} (f : α → β)
    (root : ℕ → α) (root' : ℕ → β)
    (step : Option ℕ → Option ℕ → α → α) (step' : Option ℕ → Option ℕ → β → β)
    (hRoot : ∀ i, f (root i) = root' i)
    (hStep : ∀ plus minus a, f (step plus minus a) = step' plus minus (f a))
    (outputs : Array ℕ) (path : Array ExampleChoice) (table : Array (Option α)) (code : ℕ) :
    (recordWalkWith root step outputs path table code).map (Array.map (Option.map f)) =
      recordWalkWith root' step' outputs path (table.map (Option.map f)) code := by
  unfold recordWalkWith
  by_cases h : code < 105
  · simp only [ite_eq_left h]
    cases hRootOutput : outputs[code]? with
    | none => rfl
    | some v =>
      simp only [Option.bind_some, lookup_mapped_join, Option.isSome_map]
      by_cases hSeen : (table[v]?.join).isSome
      · simp [hSeen]
      · simp [hSeen, hRoot]
  · simp only [ite_eq_right h]
    cases hChoice : path[(code - 105) / 2]? with
    | none => rfl
    | some choice =>
      simp only [Option.bind_some]
      by_cases hDir : (code - 105) % 2 = 0
      · simpa only [ite_eq_left hDir] using
          propagateWalk_map f step step' hStep table choice.first choice.second
      · simpa only [ite_eq_right hDir] using
          propagateWalk_map f step step' hStep table choice.second choice.first

private theorem foldWalkWith_map {α β : Type} (f : α → β)
    (root : ℕ → α) (root' : ℕ → β)
    (step : Option ℕ → Option ℕ → α → α) (step' : Option ℕ → Option ℕ → β → β)
    (hRoot : ∀ i, f (root i) = root' i)
    (hStep : ∀ plus minus a, f (step plus minus a) = step' plus minus (f a))
    (outputs : Array ℕ) (path : Array ExampleChoice)
    (walk : List ℕ) (table : Array (Option α)) :
    (walk.foldlM (recordWalkWith root step outputs path) table).map (Array.map (Option.map f)) =
      walk.foldlM (recordWalkWith root' step' outputs path) (table.map (Option.map f)) := by
  induction walk generalizing table with
  | nil => rfl
  | cons code walk ih =>
    simp only [List.foldlM_cons]
    rw [← recordWalkWith_map f root root' step step' hRoot hStep]
    cases hw : recordWalkWith root step outputs path table code with
    | none => rfl
    | some t => exact ih t

/-- Replay the traversal using only the data needed at each vertex. -/
def pathProfilesWith {β : Type} (second : Bool) (root : ℕ → β)
    (step : Option ℕ → Option ℕ → β → β) : Option (Array (Option β)) :=
  (decodeChoices exampleUpdates (pathDigits second)).bind fun path =>
    (pathWalk second).foldlM (recordWalkWith root step exampleOutputs.toArray path.toArray)
      (Array.replicate 412 none)

/-- A projection that commutes with initializing and extending profiles
can be computed directly in the traversal. -/
theorem pathProfilesWith_eq_map {β : Type} (second : Bool) (root : ℕ → β)
    (step : Option ℕ → Option ℕ → β → β) (f : ExampleProfile → β)
    (hRoot : ∀ i, f ⟨i, []⟩ = root i)
    (hStep : ∀ plus minus p, f (p.extend plus minus) = step plus minus (f p)) :
    pathProfilesWith second root step = (pathProfiles second).map (Array.map (Option.map f)) := by
  unfold pathProfilesWith pathProfiles walkProfiles
  cases h : decodeChoices exampleUpdates (pathDigits second) with
  | none => rfl
  | some path =>
    simp only [Option.bind_some]
    unfold recordWalk
    simpa only [Array.map_replicate, Option.map_none] using
      (foldWalkWith_map f (fun i => ⟨i, []⟩) root (fun plus minus p => p.extend plus minus)
        step hRoot hStep exampleOutputs.toArray path.toArray (pathWalk second)
        (Array.replicate 412 none)).symm

/-- The root index and the test that the propagated increment list is empty. -/
def ExampleProfile.metadata (p : ExampleProfile) : ℕ × Bool := (p.root, p.increments.isEmpty)

/-- The edge step on metadata: keep the root, and keep the empty flag only when neither letter is
present. -/
def extendMetadata (plus minus : Option ℕ) (p : ℕ × Bool) : ℕ × Bool :=
  (p.1, plus.isNone && minus.isNone && p.2)

/-- Replay just the root and the initially empty increment list flag for each vertex. -/
def pathProfileMetadata (second : Bool) : Option (Array (Option (ℕ × Bool))) :=
  pathProfilesWith second (fun i => (i, true)) extendMetadata

/-- The compact computed table is the metadata projection of the traversed profiles. -/
theorem pathProfileMetadata_eq (second : Bool) :
    pathProfileMetadata second =
      (pathProfiles second).map (Array.map (Option.map ExampleProfile.metadata)) := by
  refine pathProfilesWith_eq_map second _ _ ExampleProfile.metadata (fun _ => rfl) ?_
  intro plus minus p
  cases plus <;> cases minus <;> rfl

/-- The traversal step that records only root numbers, with the retained pairs given as pairs of
vertices. -/
def recordWalkRoots (outputs : Array ℕ) (pairs : Array (ℕ × ℕ))
    (table : Array (Option ℕ)) (code : ℕ) : Option (Array (Option ℕ)) :=
  if code < 105 then
    (outputs[code]?).bind fun v =>
      if (table[v]?.join).isSome then none else some (table.set! v (some code))
  else
    (pairs[(code - 105) / 2]?).bind fun vertices =>
      let (a, b) := if (code - 105) % 2 = 0 then vertices else (vertices.2, vertices.1)
      (table[a]?.join).bind fun oldRoot =>
        if (table[b]?.join).isSome then none else some (table.set! b (some oldRoot))

/-- A root-only traversal uses just the output positions and retained vertex pairs. -/
def walkRootsWithPairs (outputs : Array ℕ) (pairs : Array (ℕ × ℕ)) (walk : List ℕ) :
    Option (Array (Option ℕ)) :=
  walk.foldlM (recordWalkRoots outputs pairs) (Array.replicate 412 none)

private theorem recordRoots_eq (outputs : Array ℕ) (path : Array ExampleChoice) :
    recordWalkWith id (fun _ _ (root : ℕ) => root) outputs path =
      recordWalkRoots outputs (path.map fun c => (c.first.vertex, c.second.vertex)) := by
  funext table code
  unfold recordWalkWith recordWalkRoots
  by_cases h : code < 105
  · simp only [ite_eq_left h, id_eq]
  · simp only [ite_eq_right h, Array.getElem?_map]
    cases hc : path[(code - 105) / 2]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.bind_some, propagateWalk]
      by_cases hDir : (code - 105) % 2 = 0 <;> simp only [hDir, ↓reduceIte] <;> rfl

/-- Forgetting the letters of every retained edge preserves the root-only replay. -/
theorem pathProfilesWith_roots_eq_pairs (second : Bool) (path : List ExampleChoice)
    (hPath : decodeChoices exampleUpdates (pathDigits second) = some path) :
    pathProfilesWith second id (fun _ _ (root : ℕ) => root) =
      walkRootsWithPairs exampleOutputs.toArray
        (path.toArray.map fun c => (c.first.vertex, c.second.vertex)) (pathWalk second) := by
  rw [pathProfilesWith, hPath, Option.bind_some, recordRoots_eq, walkRootsWithPairs]

/-- The local equation for a cached root assignment or a directed retained edge. -/
def WalkCacheRule {α : Type} (root : ℕ → α) (step : Option ℕ → Option ℕ → α → α)
    (outputs : Array ℕ) (path : Array ExampleChoice) (cache : Array (Option α)) (code : ℕ) : Prop :=
  if code < 105 then
    ∀ v, outputs[code]? = some v → cache[v]?.join = some (root code)
  else
    ∀ choice, path[(code - 105) / 2]? = some choice →
      let (a, b) := if (code - 105) % 2 = 0 then (choice.first, choice.second)
        else (choice.second, choice.first)
      ∀ p, cache[a.vertex]?.join = some p →
        cache[b.vertex]?.join = some (step a.letter b.letter p)

/-- A cache respects all decoded assignments in the selected traversal. -/
def PathCacheChecks {α : Type} (second : Bool) (root : ℕ → α)
    (step : Option ℕ → Option ℕ → α → α) (cache : Array (Option α)) : Prop :=
  ∀ code ∈ pathWalk second, WalkCacheRule root step exampleOutputs.toArray
    ((decodeChoices exampleUpdates (pathDigits second)).getD []).toArray cache code

private def CacheCovers {α : Type} (cache state : Array (Option α)) : Prop :=
  ∀ (i : ℕ) (value : α), state[i]?.join = some value → cache[i]?.join = some value

private theorem cacheCovers_set {α : Type} {cache state : Array (Option α)} {i : ℕ} {a : α}
    (h : CacheCovers cache state) (ha : cache[i]?.join = some a) :
    CacheCovers cache (state.set! i (some a)) := by
  intro j b hb
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb
  by_cases hij : i = j
  · subst j
    by_cases hIn : i < state.size
    · have hab : a = b := by simpa [hIn] using hb
      exact hab ▸ ha
    · simp [hIn] at hb
  · exact h j b (by simpa only [ite_eq_right hij] using hb)

private theorem propagateWalk_cached {α : Type} {step : Option ℕ → Option ℕ → α → α}
    {a b : ExampleTerm} {cache state next : Array (Option α)}
    (hc : CacheCovers cache state)
    (hr : ∀ p, cache[a.vertex]?.join = some p →
      cache[b.vertex]?.join = some (step a.letter b.letter p))
    (h : propagateWalk step state a b = some next) :
    CacheCovers cache next ∧ next.size = state.size := by
  unfold propagateWalk at h
  cases hp : state[a.vertex]?.join with
  | none =>
    rw [hp] at h
    cases h
  | some p =>
    rw [hp] at h
    change (if (state[b.vertex]?.join).isSome then none
      else some (state.set! b.vertex (some (step a.letter b.letter p)))) = some next at h
    by_cases hv : (state[b.vertex]?.join).isSome
    · simp [hv] at h
    · have hSet : state.set! b.vertex (some (step a.letter b.letter p)) = next := by
        simpa [hv] using h
      rw [← hSet]
      exact ⟨cacheCovers_set hc (hr p (hc _ _ hp)), by simp⟩

private theorem recordWalkWith_cached {α : Type} {root : ℕ → α}
    {step : Option ℕ → Option ℕ → α → α} {outputs : Array ℕ} {path : Array ExampleChoice}
    {cache state next : Array (Option α)} {code : ℕ}
    (hc : CacheCovers cache state) (hr : WalkCacheRule root step outputs path cache code)
    (h : recordWalkWith root step outputs path state code = some next) :
    CacheCovers cache next ∧ next.size = state.size := by
  unfold recordWalkWith at h
  unfold WalkCacheRule at hr
  by_cases ht : code < 105
  · rw [ite_eq_left ht] at h hr
    cases hv : outputs[code]? with
    | none =>
      rw [hv, Option.bind_none] at h
      cases h
    | some v =>
      rw [hv, Option.bind_some] at h
      by_cases hIn : (state[v]?.join).isSome
      · simp [hIn] at h
      · have hSet : state.set! v (some (root code)) = next := by simpa [hIn] using h
        have hRoot : cache[v]?.join = some (root code) := hr v hv
        rw [← hSet]
        exact ⟨cacheCovers_set hc hRoot, by simp⟩
  · rw [ite_eq_right ht] at h hr
    cases hChoice : path[(code - 105) / 2]? with
    | none =>
      rw [hChoice, Option.bind_none] at h
      cases h
    | some choice =>
      rw [hChoice, Option.bind_some] at h
      have hRule := hr choice hChoice
      by_cases hDir : (code - 105) % 2 = 0
      · simp only [ite_eq_left hDir] at h
        simp only [ite_eq_left hDir] at hRule
        exact propagateWalk_cached hc hRule h
      · simp only [ite_eq_right hDir] at h
        simp only [ite_eq_right hDir] at hRule
        exact propagateWalk_cached hc hRule h

private theorem foldWalkWith_cached {α : Type} {root : ℕ → α}
    {step : Option ℕ → Option ℕ → α → α} {outputs : Array ℕ} {path : Array ExampleChoice}
    {cache : Array (Option α)} (walk : List ℕ) {state next : Array (Option α)}
    (hc : CacheCovers cache state)
    (hr : ∀ code ∈ walk, WalkCacheRule root step outputs path cache code)
    (h : walk.foldlM (recordWalkWith root step outputs path) state = some next) :
    CacheCovers cache next ∧ next.size = state.size := by
  induction walk generalizing state with
  | nil =>
    cases h
    exact ⟨hc, rfl⟩
  | cons code walk ih =>
    rw [List.foldlM_cons] at h
    change (recordWalkWith root step outputs path state code).bind
      (fun t => walk.foldlM (recordWalkWith root step outputs path) t) = some next at h
    cases hCode : recordWalkWith root step outputs path state code with
    | none =>
      rw [hCode, Option.bind_none] at h
      cases h
    | some t =>
      rw [hCode, Option.bind_some] at h
      have ht := recordWalkWith_cached hc (hr code List.mem_cons_self) hCode
      obtain ⟨hFit, hSize⟩ := ih ht.1 (fun j hj => hr j (List.mem_cons_of_mem _ hj)) h
      exact ⟨hFit, hSize.trans ht.2⟩

/-- A successful replay agrees with every checked cached value it visits,
and preserves the register dimension. -/
theorem pathProfilesWith_cache_agrees {α : Type} (second : Bool)
    (root : ℕ → α) (step : Option ℕ → Option ℕ → α → α) {cache actual : Array (Option α)}
    (hChecks : PathCacheChecks second root step cache)
    (hRun : pathProfilesWith second root step = some actual) :
    (∀ (i : ℕ) (value : α), actual[i]?.join = some value → cache[i]?.join = some value) ∧
      actual.size = 412 := by
  unfold pathProfilesWith at hRun
  cases hPath : decodeChoices exampleUpdates (pathDigits second) with
  | none => rw [hPath] at hRun; cases hRun
  | some path =>
    have hRules : ∀ code ∈ pathWalk second,
        WalkCacheRule root step exampleOutputs.toArray path.toArray cache code := by
      simpa only [PathCacheChecks, hPath, Option.getD_some] using hChecks
    have hInit : CacheCovers cache (Array.replicate 412 (none : Option α)) := by
      intro i value h
      rw [Array.getElem?_replicate] at h
      split at h <;> cases h
    rw [hPath, Option.bind_some] at hRun
    simpa only [CacheCovers, Array.size_replicate] using foldWalkWith_cached _ hInit hRules hRun

end Counting.RankExample

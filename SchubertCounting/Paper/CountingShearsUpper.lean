module

public import SchubertCounting.Paper.CountingShears

/-!
# The upper orbit condition for the factor product

`B⁺` is the group of block upper triangular matrices with invertible diagonal blocks
(`InUpperBorel`), over any ring of blocks `Q`. A matrix `g` lies in the upper orbit of `a` when
`g ∈ B⁺ P_a B⁺` (`InUpperOrbit`): its flag `g E•` lies in `B⁺ F_a`.

The usual proof appends one factor at a time and shows that the two consecutive pivots
exchange. Here the factors are added on the left, which is the same computation read from the
other side: an omitted factor lies in `B⁺ P_{s_i} B⁺` (`shear_eq_upper_swap_upper`, the block
identity `[[1,0],[q,1]] = [[1,q⁻¹],[0,1]] [[0,1],[1,0]] [[q,1],[0,-q⁻¹]]` of the reading report
for invertible `q`), and `P_{s_i} B⁺ P_τ ⊆ B⁺ P_{s_i τ} B⁺` when `s_i τ > τ`
(`permBlock_mul_upper_mul_permBlock`). Hence, for a reduced word with product `a` and invertible
parameters, the factor product lies in `B⁺ P_a B⁺` for every choice of selections and every block
size (`inUpperOrbit_factorProd`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- `b` is block upper triangular. -/
def IsUpper (b : Matrix (Fin n) (Fin n) Q) : Prop := ∀ r c : Fin n, c < r → b r c = 0

/-- `b` lies in `B⁺`: it is block upper triangular with invertible diagonal blocks. -/
def InUpperBorel (b : Matrix (Fin n) (Fin n) Q) : Prop := IsUpper b ∧ ∀ k : Fin n, IsUnit (b k k)

/-- `g ∈ B⁺ P_a B⁺`: the flag `g E•` lies in the upper orbit `B⁺ F_a`. -/
def InUpperOrbit (a : Equiv.Perm (Fin n)) (g : Matrix (Fin n) (Fin n) Q) : Prop :=
  ∃ b₁ b₂ : Matrix (Fin n) (Fin n) Q, InUpperBorel b₁ ∧ InUpperBorel b₂ ∧
    g = b₁ * permBlock a * b₂

/-- The identity lies in `B⁺`. -/
theorem inUpperBorel_one : InUpperBorel (1 : Matrix (Fin n) (Fin n) Q) :=
  ⟨fun _ _ h => Matrix.one_apply_ne h.ne', fun k => by rw [Matrix.one_apply_eq]; exact isUnit_one⟩

/-- `B⁺` is closed under products. -/
theorem InUpperBorel.mul {b c : Matrix (Fin n) (Fin n) Q} (hb : InUpperBorel b)
    (hc : InUpperBorel c) : InUpperBorel (b * c) := by
  refine ⟨fun r k hkr => ?_, fun k => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases lt_or_ge m r with h | h
    · rw [hb.1 r m h, zero_mul]
    · rw [hc.1 m k (lt_of_lt_of_le hkr h), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · exact (hb.2 k).mul (hc.2 k)
    · intro m _ hm
      rcases lt_or_gt_of_ne hm with h | h
      · rw [hb.1 k m h, zero_mul]
      · rw [hc.1 m k h, mul_zero]
    · simp

/-- A shear above the diagonal lies in `B⁺`. -/
theorem inUpperBorel_shear {i j : Fin n} (h : i < j) (M : Q) : InUpperBorel (shear i j M) := by
  refine ⟨fun r c hcr => ?_, fun k => ?_⟩
  · rw [shear, Matrix.add_apply, Matrix.one_apply_ne hcr.ne', single_apply, ite_eq_right,
      add_zero]
    rintro ⟨rfl, rfl⟩
    exact absurd (h.trans hcr) (lt_irrefl _)
  · rw [shear, Matrix.add_apply, Matrix.one_apply_eq, single_apply, ite_eq_right, add_zero]
    · exact isUnit_one
    rintro ⟨rfl, rfl⟩
    exact lt_irrefl _ h

/-- `E_{ij}(a) E_{ij}(b) = 0` off the diagonal. -/
theorem single_mul_single_off {i j : Fin n} (h : i ≠ j) (a b : Q) :
    single i j a * single i j b = 0 := by
  exact single_mul_single_of_ne (h := h.symm) ..

/-- Shears at the same off-diagonal position add their entries. -/
theorem shear_mul_shear {i j : Fin n} (h : i ≠ j) (a b : Q) :
    shear i j a * shear i j b = shear i j (a + b) := by
  simp only [shear, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_off h, add_zero, single_add]
  abel

/-- The shear with entry `0` is the identity. -/
theorem shear_zero (i j : Fin n) : shear i j (0 : Q) = 1 := by
  rw [shear, single_zero, add_zero]

/-- `(I + E_{ij}(M)) P_σ = P_σ (I + E_{σ⁻¹(i),σ⁻¹(j)}(M))`. -/
theorem shear_mul_permBlock (σ : Equiv.Perm (Fin n)) (i j : Fin n) (M : Q) :
    shear i j M * permBlock σ = permBlock σ * shear (σ.symm i) (σ.symm j) M := by
  rw [permBlock_mul_shear, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `P_{s_i}² = I`. -/
theorem permBlock_adjSwap_mul_self (i : Fin (n - 1)) :
    (permBlock (adjSwap i) * permBlock (adjSwap i) : Matrix (Fin n) (Fin n) Q) = 1 := by
  rw [permBlock_mul, adjSwap, Equiv.swap_mul_self, permBlock_one]

/-- The positions `i, i + 1` differ. -/
theorem letterLeft_ne_letterRight (i : Fin (n - 1)) : letterLeft i ≠ letterRight i := by
  intro h
  have := congrArg Fin.val h
  simp [letterLeft, letterRight] at this

/-- `s_i` preserves the order of two positions unless they are `i + 1 > i`. -/
theorem adjSwap_lt_or (i : Fin (n - 1)) {r c : Fin n} (h : c < r) :
    adjSwap i c < adjSwap i r ∨ (adjSwap i r = letterLeft i ∧ adjSwap i c = letterRight i) := by
  simp only [adjSwap, Equiv.swap_apply_def, letterLeft, letterRight, Fin.lt_def, Fin.ext_iff]
    at h ⊢
  split_ifs <;> simp_all <;> omega

/-- `P_σ M P_τ` has entries `M (σ⁻¹ r) (τ c)`. -/
theorem permBlock_mul_mul_permBlock_apply (σ τ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) Q) (r c : Fin n) :
    (permBlock σ * M * permBlock τ : Matrix (Fin n) (Fin n) Q) r c = M (σ.symm r) (τ c) := by
  rw [mul_permBlock_apply, permBlock_mul_apply]

/-- Conjugating by `P_{s_i}` keeps `B⁺` when the entry at `(i, i + 1)` vanishes. -/
theorem inUpperBorel_conj_adjSwap (i : Fin (n - 1)) {b : Matrix (Fin n) (Fin n) Q}
    (hb : InUpperBorel b) (hz : b (letterLeft i) (letterRight i) = 0) :
    InUpperBorel (permBlock (adjSwap i) * b * permBlock (adjSwap i)) := by
  have hsymm : (adjSwap i).symm = adjSwap i := Equiv.symm_swap _ _
  refine ⟨fun r c hcr => ?_, fun k => ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply, hsymm]
    rcases adjSwap_lt_or i hcr with h | ⟨h₁, h₂⟩
    · exact hb.1 _ _ h
    · rw [h₁, h₂, hz]
  · rw [permBlock_mul_mul_permBlock_apply, hsymm]
    exact hb.2 _

/-- **Exchanging a pivot pair.** If `s_i τ > τ`, i.e. `τ⁻¹(i) < τ⁻¹(i + 1)`, then
`P_{s_i} B⁺ P_τ ⊆ B⁺ P_{s_i τ} B⁺`. -/
theorem permBlock_mul_upper_mul_permBlock (i : Fin (n - 1)) (τ : Equiv.Perm (Fin n))
    (hτ : τ.symm (letterLeft i) < τ.symm (letterRight i)) {b : Matrix (Fin n) (Fin n) Q}
    (hb : InUpperBorel b) :
    ∃ b' b'' : Matrix (Fin n) (Fin n) Q, InUpperBorel b' ∧ InUpperBorel b'' ∧
      permBlock (adjSwap i) * b * permBlock τ = b' * permBlock (adjSwap i * τ) * b'' := by
  have hLR : letterLeft i ≠ letterRight i := letterLeft_ne_letterRight i
  have hLRlt : letterLeft i < letterRight i := by simp [letterLeft, letterRight, Fin.lt_def]
  set L := letterLeft i
  set R := letterRight i
  set t : Q := ↑(hb.2 L).unit⁻¹ * b L R
  set bt := b * shear L R (-t) with hbt_def
  have hbt : b = bt * shear L R t := by
    rw [hbt_def, Matrix.mul_assoc, shear_mul_shear hLR, neg_add_cancel, shear_zero,
      Matrix.mul_one]
  have happ : ∀ r c, bt r c = b r c + (b * single L R (-t)) r c := by
    intro r c
    rw [hbt_def, shear, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  have hbtB : InUpperBorel bt := by
    refine ⟨fun r c hcr => ?_, fun k => ?_⟩
    · rw [happ, hb.1 r c hcr, zero_add]
      by_cases hc : c = R
      · rw [hc, mul_single_apply_same, hb.1 r L (hLRlt.trans (hc ▸ hcr)), zero_mul]
      · exact mul_single_apply_of_ne (hbj := hc) ..
    · rw [happ]
      by_cases hk : k = R
      · rw [hk, mul_single_apply_same, hb.1 R L hLRlt, zero_mul, add_zero]
        exact hb.2 R
      · rw [mul_single_apply_of_ne (hbj := hk), add_zero]
        exact hb.2 k
  have hz : bt L R = 0 := by
    rw [happ, mul_single_apply_same, mul_neg, ← mul_assoc, IsUnit.mul_val_inv, one_mul,
      add_neg_cancel]
  refine ⟨permBlock (adjSwap i) * bt * permBlock (adjSwap i), shear (τ.symm L) (τ.symm R) t,
    inUpperBorel_conj_adjSwap i hbtB hz, inUpperBorel_shear hτ t, ?_⟩
  rw [hbt, ← permBlock_mul (adjSwap i) τ]
  simp only [Matrix.mul_assoc]
  rw [shear_mul_permBlock, ← Matrix.mul_assoc (permBlock (adjSwap i)) (permBlock (adjSwap i)),
    permBlock_adjSwap_mul_self, Matrix.one_mul]

/-- The matrix `P_{s_i} (I - E_{i,i+1}(q⁻¹)) (I + E_{i+1,i}(q))`, the block `[[q,1],[0,-q⁻¹]]`
at the positions `i, i + 1`, lies in `B⁺`. -/
theorem inUpperBorel_swap_shears (i : Fin (n - 1)) {q : Q} (hq : IsUnit q) :
    InUpperBorel (permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) (-(↑hq.unit⁻¹ : Q)) *
      shear (letterRight i) (letterLeft i) q) := by
  have hLR : letterLeft i ≠ letterRight i := letterLeft_ne_letterRight i
  have hLRlt : letterLeft i < letterRight i := by simp [letterLeft, letterRight, Fin.lt_def]
  set L := letterLeft i
  set R := letterRight i
  set u : Q := ↑hq.unit⁻¹
  have hN : shear L R (-u) * shear R L q =
      1 + single L R (-u) + single R L q + single L L (-1) := by
    rw [shear, shear, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, single_mul_single_same, neg_mul, IsUnit.val_inv_mul]
    abel
  have hsymm : (adjSwap i).symm = adjSwap i := Equiv.symm_swap _ _
  have hsL : adjSwap i L = R := Equiv.swap_apply_left _ _
  have hsR : adjSwap i R = L := Equiv.swap_apply_right _ _
  have hsk : ∀ k, k ≠ L → k ≠ R → adjSwap i k = k := fun k h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have happ : ∀ r c, (permBlock (adjSwap i) * shear L R (-u) * shear R L q :
      Matrix (Fin n) (Fin n) Q) r c =
      (if adjSwap i r = c then 1 else 0) + (if L = adjSwap i r ∧ R = c then -u else 0) +
        (if R = adjSwap i r ∧ L = c then q else 0) +
          (if L = adjSwap i r ∧ L = c then -1 else 0) := by
    intro r c
    rw [Matrix.mul_assoc, permBlock_mul_apply, hN, hsymm]
    simp only [Matrix.add_apply, Matrix.one_apply, single_apply]
  refine ⟨fun r c hcr => ?_, fun k => ?_⟩
  · rw [happ]
    by_cases hrL : r = L
    · subst hrL
      have hc1 : c ≠ L := hcr.ne
      have hc2 : c ≠ R := (hcr.trans hLRlt).ne
      simp [hsL, hc1.symm, hc2.symm, hLR]
    by_cases hrR : r = R
    · subst hrR
      have hc2 : c ≠ R := hcr.ne
      by_cases hcL : c = L
      · subst hcL
        simp [hsR, hLR.symm]
      · simp [hsR, Ne.symm hcL, Ne.symm hc2, hLR.symm]
    · rw [hsk r hrL hrR]
      simp [hcr.ne', Ne.symm hrL, Ne.symm hrR]
  · rw [happ]
    by_cases hkL : k = L
    · subst hkL
      simpa [hsL, hLR, hLR.symm] using hq
    by_cases hkR : k = R
    · subst hkR
      simp [hsR, hLR, hLR.symm, u]
    · rw [hsk k hkL hkR]
      simp [Ne.symm hkL, Ne.symm hkR]

/-- **An omitted factor lies in `B⁺ P_{s_i} B⁺`**: for invertible `q`,
`I + E_{i+1,i}(q) = (I + E_{i,i+1}(q⁻¹)) P_{s_i} D` with `D ∈ B⁺`. -/
theorem shear_eq_upper_swap_upper (i : Fin (n - 1)) {q : Q} (hq : IsUnit q) :
    ∃ b' D : Matrix (Fin n) (Fin n) Q, InUpperBorel b' ∧ InUpperBorel D ∧
      shear (letterRight i) (letterLeft i) q = b' * permBlock (adjSwap i) * D := by
  have hLR : letterLeft i ≠ letterRight i := letterLeft_ne_letterRight i
  have hLRlt : letterLeft i < letterRight i := by simp [letterLeft, letterRight, Fin.lt_def]
  refine ⟨shear (letterLeft i) (letterRight i) (↑hq.unit⁻¹ : Q), _, inUpperBorel_shear hLRlt _,
    inUpperBorel_swap_shears i hq, ?_⟩
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (shear _ _ _) (permBlock _) (permBlock _), permBlock_adjSwap_mul_self,
    Matrix.mul_one, shear_mul_shear hLR, add_neg_cancel, shear_zero, Matrix.one_mul]

/-- The left ascent condition along a word: at each letter `s_i`, the product `τ` of the letters
after it satisfies `τ⁻¹(i) < τ⁻¹(i + 1)`, i.e. `s_i τ > τ`. -/
def LeftAscents : List (Fin (n - 1)) → Prop
  | [] => True
  | i :: word => (wordPerm word).symm (letterLeft i) < (wordPerm word).symm (letterRight i) ∧
      LeftAscents word

/-- **The upper orbit condition.** Along a word with the left ascent condition, with
one choice per letter and invertible parameters, the factor product lies in `B⁺ P_a B⁺`, where
`a` is the product of the word. This holds for every ring of blocks. -/
theorem inUpperOrbit_factorProd (word : List (Fin (n - 1))) (choices : List Bool)
    (hlen : choices.length = word.length) (q : ℕ → Q) (hq : ∀ j, IsUnit (q j))
    (hasc : LeftAscents word) : InUpperOrbit (wordPerm word) (factorProd word choices q) := by
  induction word generalizing choices q with
  | nil =>
    exact ⟨1, 1, inUpperBorel_one, inUpperBorel_one, by
      simp [factorProd, wordPerm, permBlock_one]⟩
  | cons i word ih =>
    obtain ⟨hτ, hasc⟩ := hasc
    cases choices with
    | nil => simp at hlen
    | cons c choices =>
      have hlen' : choices.length = word.length := by simpa using hlen
      have hw : wordPerm (i :: word) = adjSwap i * wordPerm word := by
        rw [← List.singleton_append, wordPerm_append, wordPerm_singleton]
      cases c with
      | true =>
        obtain ⟨b₁, b₂, hb₁, hb₂, he⟩ := ih choices hlen' q hq hasc
        obtain ⟨b', b'', hb', hb'', he'⟩ :=
          permBlock_mul_upper_mul_permBlock (Q := Q) i (wordPerm word) hτ hb₁
        refine ⟨b', b'' * b₂, hb', hb''.mul hb₂, ?_⟩
        simp only [factorProd]
        rw [he, hw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he',
          Matrix.mul_assoc _ b'']
      | false =>
        obtain ⟨b₁, b₂, hb₁, hb₂, he⟩ := ih choices hlen' (fun j => q (j + 1)) (fun j => hq _) hasc
        obtain ⟨u, D, hu, hD, hs⟩ := shear_eq_upper_swap_upper (Q := Q) i (hq 0)
        obtain ⟨b', b'', hb', hb'', he'⟩ :=
          permBlock_mul_upper_mul_permBlock (Q := Q) i (wordPerm word) hτ (hD.mul hb₁)
        refine ⟨u * b', b'' * b₂, hu.mul hb', hb''.mul hb₂, ?_⟩
        simp only [factorProd]
        rw [he, hs, hw]
        calc u * permBlock (adjSwap i) * D * (b₁ * permBlock (wordPerm word) * b₂)
            = u * (permBlock (adjSwap i) * (D * b₁) * permBlock (wordPerm word)) * b₂ := by
              simp only [Matrix.mul_assoc]
          _ = u * b' * permBlock (adjSwap i * wordPerm word) * (b'' * b₂) := by
              rw [he']
              simp only [Matrix.mul_assoc]

/-- A reduced word satisfies the left ascent condition. -/
theorem leftAscents_of_isReduced {word : List (Fin (n - 1))}
    (hred : (BruhatIntervals.TypeA.permutationCoxeterSystem n).IsReduced word) :
    LeftAscents word := by
  induction word with
  | nil => trivial
  | cons i word ih =>
    set cs := BruhatIntervals.TypeA.permutationCoxeterSystem n
    have hdrop : cs.IsReduced word := by simpa using hred.drop 1
    refine ⟨?_, ih hdrop⟩
    have hnot : ¬ cs.IsLeftDescent (cs.wordProd word) i := by
      intro h
      have h1 : cs.length (cs.simple i * cs.wordProd word) = word.length + 1 := by
        have := hred.eq
        rw [cs.wordProd_cons] at this
        simpa using this
      have h2 := cs.length_wordProd_le word
      unfold CoxeterSystem.IsLeftDescent at h
      omega
    rw [← cs.isRightDescent_inv_iff, isRightDescent_iff_letters, wordProd_eq_wordPerm,
      not_lt] at hnot
    refine lt_of_le_of_ne hnot fun heq => letterLeft_ne_letterRight i ?_
    exact (wordPerm word)⁻¹.injective heq

end Counting

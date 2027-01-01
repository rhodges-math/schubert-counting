module

public import SchubertCounting.Paper.CountingChartsStabilizerCore

/-!
# The suffix at a selected exchange

At a letter `s_i` selected by the backwards scan, let `F` be the product of the factors of
Construction 2.22 strictly to its right (`suffixFactor`). The suffix subexpression is positive
(`scan_drop_positive`), so the orbit calculation for these factors gives `F = X₁ P_{z₁}` with `X₁`
lower unitriangular and `F ∈ B⁺ P_{a₁} B⁺`, where `a₁` and `z₁` are the products of the letters to
the right of `s_i` and of the selected ones among them. With the rank criterion at threshold `i`
(`exists_prefix_suffix_countAbove_eq`), the matrix core gives **the stabilizer of the suffix**
(`stabilizer_shear`): `I + E_{i,i+1}(M)` fixes the flag of `F`, for every block `M` and every choice
of invertible parameters, over every stably finite ring of blocks.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The factor `s_i` or `1` of a letter with its choice. -/
def stepPerm (f : Fin (n - 1) × Bool) : Equiv.Perm (Fin n) := if f.2 then adjSwap f.1 else 1

/-- Positivity along the recursion: at every omitted letter `s_i`, the running product of the
selected letters, started at `σ`, has its letters in positions `i, i + 1` increasing. -/
def OmitAscents : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool → Prop
  | _, [], _ => True
  | _, _ :: _, [] => True
  | σ, i :: word, true :: choices => OmitAscents (σ * adjSwap i) word choices
  | σ, i :: word, false :: choices =>
      σ (letterLeft i) < σ (letterRight i) ∧ OmitAscents σ word choices

/-- Under the positivity condition, the recorded shears are lower unitriangular. -/
theorem isLowerUni_shearList (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (h : OmitAscents σ word choices) (q : ℕ → Q) :
    IsLowerUni (shearList σ word choices q) := by
  induction word generalizing σ choices q with
  | nil => simpa [shearList] using isLowerUni_one
  | cons i word ih =>
    cases choices with
    | nil => simpa [shearList] using isLowerUni_one
    | cons c choices =>
      cases c with
      | true => exact ih _ _ h q
      | false => exact (isLowerUni_shear h.1 _).mul (ih _ _ h.2 _)

/-- The product of the selected letters is the product of the steps. -/
theorem selPerm_eq_prod (word : List (Fin (n - 1))) (choices : List Bool) :
    selPerm word choices = ((word.zip choices).map stepPerm).prod := by
  induction word generalizing choices with
  | nil => simp [selPerm]
  | cons i word ih =>
    cases choices with
    | nil => simp [selPerm]
    | cons c choices => cases c <;> simp [selPerm, stepPerm, ih]

/-- Ascents of every running prefix product give the positivity condition. -/
theorem omitAscents_of_prefix (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool)
    (h : ∀ (j : ℕ) (hj : j < word.length),
      (σ * (((word.zip choices).map stepPerm).take j).prod) (letterLeft word[j]) <
        (σ * (((word.zip choices).map stepPerm).take j).prod) (letterRight word[j])) :
    OmitAscents σ word choices := by
  induction word generalizing σ choices with
  | nil => trivial
  | cons i word ih =>
    cases choices with
    | nil => trivial
    | cons c choices =>
      have htail : ∀ (j : ℕ) (hj : j < word.length),
          (σ * stepPerm (i, c) * (((word.zip choices).map stepPerm).take j).prod)
              (letterLeft word[j]) <
            (σ * stepPerm (i, c) * (((word.zip choices).map stepPerm).take j).prod)
              (letterRight word[j]) := by
        intro j hj
        have := h (j + 1) (by simp; omega)
        simpa [mul_assoc] using this
      cases c with
      | true => exact ih _ _ (by simpa [stepPerm] using htail)
      | false =>
        refine ⟨h 0 (by simp), ih _ _ (by simpa [stepPerm] using htail)⟩

/-- The factors of a subexpression of a word in `S_n` are its steps. -/
theorem factors_eq_map_stepPerm {word : List (Fin (n - 1))} (e : Subexpression word) :
    e.factors (permutationCoxeterSystem n) = (word.zip e.choices).map stepPerm := by
  unfold Subexpression.factors
  exact List.map_congr_left fun f _ => by simp [stepPerm, simple_eq_adjSwap]

/-- The product of the factors of Construction 2.22 of a concatenation: the second factor reads the
parameters after those of the omissions of the first. -/
theorem factorProd_append (u v : List (Fin (n - 1))) (cu cv : List Bool)
    (hlen : cu.length = u.length) (q : ℕ → Q) :
    factorProd (u ++ v) (cu ++ cv) q =
      factorProd u cu q * factorProd v cv fun j => q (j + cu.count false) := by
  induction u generalizing cu q with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    subst hlen
    simp [factorProd]
  | cons i u ih =>
    cases cu with
    | nil => simp at hlen
    | cons c cu =>
      have hlen' : cu.length = u.length := by simpa using hlen
      cases c with
      | true =>
        simp only [List.cons_append, factorProd, ih cu hlen', Matrix.mul_assoc]
        simp
      | false =>
        have hc : (false :: cu).count false = cu.count false + 1 := by simp
        simp only [List.cons_append, factorProd, ih cu hlen', Matrix.mul_assoc, hc,
          ← Nat.add_assoc]

/-- the product of the factors of Construction 2.22 strictly to the right of position `k`, with
their parameters. -/
def suffixFactor (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) (k : ℕ) (q : ℕ → Q) :
    Matrix (Fin n) (Fin n) Q :=
  factorProd (word.drop (k + 1)) ((backwardScan word z).2.drop (k + 1))
    fun j => q (j + ((backwardScan word z).2.take (k + 1)).count false)

/-- **The stabilizer of the suffix.** For a reduced word, `z` below its product and a letter `s_i`
selected by the backwards scan from `z`, let `F` be the product of the factors of Construction 2.22
strictly to its right. Then `I + E_{i,i+1}(M)` fixes the flag of `F` for every block `M` and every
choice of invertible parameters: `(I + E_{i,i+1}(M)) F = F b` with `b ∈ B⁺`. This holds over every
stably finite ring of blocks, in particular over `Mat_h(R)` for every commutative ring `R`. -/
theorem stabilizer_shear [IsStablyFiniteRing Q] {word : List (Fin (n - 1))}
    {z : Equiv.Perm (Fin n)} (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (k : Fin word.length) (hk : isSelected word z k = true) {q : ℕ → Q}
    (hq : ∀ j, IsUnit (q j)) (M : Q) :
    ∃ b : Matrix (Fin n) (Fin n) Q, InUpperBorel b ∧
      shear (letterLeft word[k.val]) (letterRight word[k.val]) M * suffixFactor word z k.val q =
        suffixFactor word z k.val q * b := by
  set cs := permutationCoxeterSystem n
  set w₁ := word.drop (k.val + 1)
  set e := (scanSubexpr word z).drop (k.val + 1)
  set q₁ : ℕ → Q := fun j => q (j + ((backwardScan word z).2.take (k.val + 1)).count false)
  have hF : suffixFactor word z k.val q = factorProd w₁ e.choices q₁ := rfl
  have hasc := (positive_distinguished_iff cs e).mp (scan_drop_positive hred hz (k.val + 1))
  have homit : OmitAscents 1 w₁ e.choices := by
    refine omitAscents_of_prefix 1 w₁ e.choices fun j hj => ?_
    have h := hasc ⟨j, hj⟩
    rw [isRightDescent_iff_letters, not_lt, Subexpression.prefixProd,
      factors_eq_map_stepPerm] at h
    rw [one_mul]
    exact lt_of_le_of_ne h fun heq => letterLeft_ne_letterRight _ (Equiv.injective _ heq)
  have hsel : selPerm w₁ e.choices = suffixSelected word z k.val := by
    rw [suffixSelected, Subexpression.prefixProd_length, factors_eq_map_stepPerm,
      selPerm_eq_prod]
  have hlow := permBlock_mul_factorProd (Q := Q) 1 w₁ e.choices q₁
  rw [permBlock_one, Matrix.one_mul, one_mul, hsel] at hlow
  obtain ⟨b₁, b₂, hb₁, hb₂, hup⟩ := inUpperOrbit_factorProd w₁ e.choices e.length_choices q₁
    (fun j => hq _) (leftAscents_of_isReduced (hred.drop _))
  have ha₁ : wordPerm w₁ = suffixPerm word k.val := by rw [suffixPerm, wordProd_eq_wordPerm]
  rw [ha₁] at hup
  obtain ⟨p, hp₁, hp₂, hcount⟩ := exists_prefix_suffix_countAbove_eq hred hz k hk
  rw [hF]
  exact shear_mul_eq_mul_upper word[k.val] (isLowerUni_shearList 1 w₁ e.choices homit q₁) hlow
    hb₁.1 hb₂.1 hup p hp₁ hp₂ hcount M

/-- **The stabilizer of the suffix for the insertion word** of `a` and `z ≤ a`. -/
theorem insertion_stabilizer_shear [IsStablyFiniteRing Q] {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (k : Fin (insertionWord a).length)
    (hk : isSelected (insertionWord a) z k = true) {q : ℕ → Q} (hq : ∀ j, IsUnit (q j))
    (M : Q) :
    ∃ b : Matrix (Fin n) (Fin n) Q, InUpperBorel b ∧
      shear (letterLeft (insertionWord a)[k.val]) (letterRight (insertionWord a)[k.val]) M *
          suffixFactor (insertionWord a) z k.val q =
        suffixFactor (insertionWord a) z k.val q * b :=
  stabilizer_shear (isReduced_insertionWord a) (bruhatLE_wordProd_insertionWord hz) k hk hq M

end Counting

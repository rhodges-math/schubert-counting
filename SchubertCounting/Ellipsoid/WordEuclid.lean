module

public import SchubertCounting.Ellipsoid.EuclidSelect
public import SchubertCounting.Ellipsoid.WordStep

/-!
# Euclid's algorithm with word semantics

`Ellipsoid.selRunW W` is the selection of convergents `Ellipsoid.selRun` with the floor
division, the comparisons and the absolute values replaced by their word programs of width `W`.
Along the run from `(X, Y)` with `|X|, Y, H ≤ 2^E`, the remainders stay at most `2^E` and the
continuants at most `2^{(E + 1)k}` after `k` steps (`Ellipsoid.SelInv`); so for
`W ≥ 2(E + 1)N + E + 4` the word run of `N` steps is the integer run (`Ellipsoid.selRunW_eq`).

## Main definitions

* `Ellipsoid.absW`, `Ellipsoid.euNextW`, `Ellipsoid.selNextW`, `Ellipsoid.selRunW`.

## Main results

* `Ellipsoid.selRunW_eq`.
-/

@[expose] public section

namespace Ellipsoid

open LinearProgramming

/-- The absolute value of a word. -/
def absW (W : ℕ) (a : ℤ) : ℤ := if negW W a then -a else a

/-- The absolute value of a fitting word. -/
theorem absW_eq {W : ℕ} {a : ℤ} (h : Fits W a) : absW W a = |a| := by
  unfold absW
  by_cases ha : a < 0
  · simp only [negW_iff h, ha, ↓reduceIte, abs_of_neg ha]
  · simp only [negW_iff h, ha, ↓reduceIte, abs_of_nonneg (not_lt.mp ha)]

/-- One Euclidean step on words. -/
def euNextW (W : ℕ) (s : EuState) : EuState :=
  if negW W (-s.b) then
    ⟨s.b, s.a - s.b * fdivW W s.a s.b, s.p * fdivW W s.a s.b + s.p', s.p,
      s.q * fdivW W s.a s.b + s.q', s.q⟩
  else s

/-- One step of the selection on words. -/
def selNextW (W : ℕ) (X Y H : ℤ) (i : ℕ) (s : SelState) : SelState :=
  if ¬ negW W (H - (euNextW W s.eu).q) ∧ (i = 0 ∨
      negW W (absW W (X * (euNextW W s.eu).q - (euNextW W s.eu).p * Y) * s.bq -
        absW W (X * s.bq - s.bp * Y) * (euNextW W s.eu).q)) then
    ⟨euNextW W s.eu, (euNextW W s.eu).p, (euNextW W s.eu).q⟩
  else ⟨euNextW W s.eu, s.bp, s.bq⟩

/-- The selection on words after `N` steps. -/
def selRunW (W : ℕ) (X Y H : ℤ) (N : ℕ) : SelState :=
  loopN (selNextW W X Y H) N ⟨⟨X, Y, 1, 0, 0, 1⟩, 0, 0⟩

/-- The size invariant after `k` steps. -/
def SelInv (E k : ℕ) (s : SelState) : Prop :=
  |s.eu.a| ≤ 2 ^ E ∧ 0 ≤ s.eu.b ∧ s.eu.b ≤ 2 ^ E ∧ |s.eu.p| ≤ 2 ^ ((E + 1) * k) ∧
    |s.eu.p'| ≤ 2 ^ ((E + 1) * k) ∧ |s.eu.q| ≤ 2 ^ ((E + 1) * k) ∧
    |s.eu.q'| ≤ 2 ^ ((E + 1) * k) ∧ |s.bp| ≤ 2 ^ ((E + 1) * k) ∧ |s.bq| ≤ 2 ^ ((E + 1) * k)

/-- The Euclidean step on words is the integer step for small states. -/
theorem euNextW_eq {W E : ℕ} (hW : E + 2 ≤ W) {s : EuState} (ha : |s.a| ≤ 2 ^ E)
    (hb0 : 0 ≤ s.b) (hb : s.b ≤ 2 ^ E) : euNextW W s = euNext s := by
  have hfb : Fits W s.b := fits_of_pw (by rwa [abs_of_nonneg hb0]) hW
  have hneg : negW W (-s.b) ↔ 0 < s.b := by
    rw [negW_iff (by rwa [Fits, abs_neg]), neg_neg_iff_pos]
  unfold euNextW euNext
  by_cases hpos : 0 < s.b
  · rw [fdivW_eq (fits_of_pw ha hW) hfb hpos]
    simp only [hneg, hpos, ↓reduceIte, Int.emod_def]
  · simp only [hneg, hpos, ↓reduceIte]

/-- The bound for a continuant update. -/
theorem pw_step {u v w : ℤ} {E t : ℕ} (hu : |u| ≤ 2 ^ t) (hv : |v| ≤ 2 ^ E) (hw : |w| ≤ 2 ^ t) :
    |u * v + w| ≤ 2 ^ ((E + 1) + t) := by
  have h1 := pw_mul hu hv
  have h2 : |w| ≤ 2 ^ (t + E) := pw_mono hw (by omega)
  refine (abs_add_le _ _).trans ?_
  rw [show (E + 1) + t = (t + E) + 1 by omega, pow_succ]
  linarith

/-- One Euclidean step keeps the size invariant. -/
theorem euNext_inv {E k : ℕ} {s : SelState} (h : SelInv E k s) (bp bq : ℤ)
    (hbp : |bp| ≤ 2 ^ ((E + 1) * (k + 1))) (hbq : |bq| ≤ 2 ^ ((E + 1) * (k + 1))) :
    SelInv E (k + 1) ⟨euNext s.eu, bp, bq⟩ := by
  obtain ⟨ha, hb0, hb, hp, hp', hq, hq', -, -⟩ := h
  have hmono : ∀ x : ℤ, |x| ≤ 2 ^ ((E + 1) * k) → |x| ≤ 2 ^ ((E + 1) * (k + 1)) :=
    fun x hx => pw_mono hx (by nlinarith)
  have hk : (E + 1) * (k + 1) = (E + 1) + (E + 1) * k := by ring
  unfold euNext
  by_cases hpos : 0 < s.eu.b
  · simp only [hpos, ↓reduceIte]
    have hdiv : |s.eu.a / s.eu.b| ≤ 2 ^ E := (Int.abs_ediv_le_abs _ _).trans ha
    refine ⟨by rwa [abs_of_nonneg hb0], Int.emod_nonneg _ hpos.ne',
      ((Int.emod_lt_of_pos _ hpos).le).trans hb, ?_, hmono _ hp, ?_, hmono _ hq, hbp, hbq⟩
    · rw [hk]; exact pw_step hp hdiv hp'
    · rw [hk]; exact pw_step hq hdiv hq'
  · simp only [hpos, ↓reduceIte]
    exact ⟨ha, hb0, hb, hmono _ hp, hmono _ hp', hmono _ hq, hmono _ hq', hbp, hbq⟩

/-- One step of the selection on words is the integer step, and keeps the invariant. -/
theorem selNextW_eq {W E N k : ℕ} (hW : 2 * ((E + 1) * N) + E + 4 ≤ W) (hk : k < N)
    {X Y H : ℤ} (hX : |X| ≤ 2 ^ E) (hY : |Y| ≤ 2 ^ E) (hH : |H| ≤ 2 ^ E) {s : SelState}
    (hs : SelInv E k s) :
    selNextW W X Y H k s = selNext X Y H k s ∧ SelInv E (k + 1) (selNext X Y H k s) := by
  set T := (E + 1) * N
  have hET : E + 1 ≤ T := by simp only [T]; nlinarith
  have hkT : (E + 1) * (k + 1) ≤ T := by simp only [T]; nlinarith
  have heu : euNextW W s.eu = euNext s.eu :=
    euNextW_eq (by omega) hs.1 hs.2.1 hs.2.2.1
  set e := euNext s.eu with hedef
  obtain ⟨-, -, -, hep, -, heq, -, -, -⟩ := euNext_inv hs 0 0 (by simp) (by simp)
  have hep' : |e.p| ≤ 2 ^ T := pw_mono hep hkT
  have heq' : |e.q| ≤ 2 ^ T := pw_mono heq hkT
  have hbp : |s.bp| ≤ 2 ^ T := pw_mono hs.2.2.2.2.2.2.2.1 (by nlinarith)
  have hbq : |s.bq| ≤ 2 ^ T := pw_mono hs.2.2.2.2.2.2.2.2 (by nlinarith)
  have hu1 : |X * e.q - e.p * Y| ≤ 2 ^ (E + T + 1) := pw_sub (pw_mul hX heq')
    (by rw [show E + T = T + E by ring]; exact pw_mul hep' hY)
  have hu2 : |X * s.bq - s.bp * Y| ≤ 2 ^ (E + T + 1) := pw_sub (pw_mul hX hbq)
    (by rw [show E + T = T + E by ring]; exact pw_mul hbp hY)
  have habs1 := absW_eq (W := W) (fits_of_pw hu1 (by omega))
  have habs2 := absW_eq (W := W) (fits_of_pw hu2 (by omega))
  have hcmp1 : negW W (H - e.q) ↔ ¬ e.q ≤ H := by
    rw [negW_iff (fits_of_pw (pw_sub (pw_mono hH (by omega)) heq') (by omega)), sub_neg,
      not_le]
  have hcmp2 : negW W (|X * e.q - e.p * Y| * s.bq - |X * s.bq - s.bp * Y| * e.q) ↔
      |X * e.q - e.p * Y| * s.bq < |X * s.bq - s.bp * Y| * e.q := by
    have h1 : |(|X * e.q - e.p * Y| * s.bq)| ≤ 2 ^ (E + T + 1 + T) :=
      pw_mul (by rwa [abs_abs]) hbq
    have h2 : |(|X * s.bq - s.bp * Y| * e.q)| ≤ 2 ^ (E + T + 1 + T) :=
      pw_mul (by rwa [abs_abs]) heq'
    rw [negW_iff (fits_of_pw (pw_sub h1 h2) (by omega)), sub_neg]
  have hsel : selNextW W X Y H k s = selNext X Y H k s := by
    unfold selNextW selNext
    rw [heu, ← hedef, habs1, habs2]
    simp only [hcmp1, hcmp2, not_not]
  refine ⟨hsel, ?_⟩
  unfold selNext
  rw [← hedef]
  split_ifs
  · exact euNext_inv hs e.p e.q hep heq
  · exact euNext_inv hs s.bp s.bq (pw_mono hs.2.2.2.2.2.2.2.1 (by nlinarith))
      (pw_mono hs.2.2.2.2.2.2.2.2 (by nlinarith))

/-- Along the selection, the word run is the integer run and keeps the size invariant. -/
theorem selLoop_inv {W E N : ℕ} (hW : 2 * ((E + 1) * N) + E + 4 ≤ W) {X Y H : ℤ}
    (hX : |X| ≤ 2 ^ E) (hY0 : 0 ≤ Y) (hY : Y ≤ 2 ^ E) (hH : |H| ≤ 2 ^ E) :
    ∀ k ≤ N, loopN (selNextW W X Y H) k ⟨⟨X, Y, 1, 0, 0, 1⟩, 0, 0⟩ =
      loopN (selNext X Y H) k ⟨⟨X, Y, 1, 0, 0, 1⟩, 0, 0⟩ ∧
      SelInv E k (loopN (selNext X Y H) k ⟨⟨X, Y, 1, 0, 0, 1⟩, 0, 0⟩) := by
  have hY' : |Y| ≤ 2 ^ E := by rwa [abs_of_nonneg hY0]
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, hX, hY0, hY, ?_⟩
    simp
  | succ k ih =>
    intro hk
    obtain ⟨heq, hinv⟩ := ih (by omega)
    obtain ⟨h1, h2⟩ := selNextW_eq hW (by omega) hX hY' hH hinv
    rw [loopN_succ, loopN_succ, heq, h1]
    exact ⟨rfl, h2⟩

/-- **The selection on words is the integer selection** for `|X|, Y, H ≤ 2^E` and
`W ≥ 2(E + 1)N + E + 4`. -/
theorem selRunW_eq {W E N : ℕ} (hW : 2 * ((E + 1) * N) + E + 4 ≤ W) {X Y H : ℤ}
    (hX : |X| ≤ 2 ^ E) (hY0 : 0 ≤ Y) (hY : Y ≤ 2 ^ E) (hH : |H| ≤ 2 ^ E) :
    selRunW W X Y H N = selRun X Y H N :=
  (selLoop_inv hW hX hY0 hY hH N le_rfl).1

end Ellipsoid

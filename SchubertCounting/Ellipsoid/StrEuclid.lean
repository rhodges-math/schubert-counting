module

public import SchubertCounting.Ellipsoid.WordEuclid
public import SchubertCounting.Ellipsoid.VecLoop

/-!
# The selection of convergents on strings

The state of the selection (`Ellipsoid.SelState`) is stored as `8` words (`Ellipsoid.selEnc`).
One string round rebuilds the `8` entries of `Ellipsoid.selNextW` from the stored ones
(`Ellipsoid.selEntry`); each entry is a polynomial-time word whatever the stored string
(`Ellipsoid.WordFn.selEntry`). The string loop of `N` rounds stores the integer selection
`Ellipsoid.selRun` when `|X|, Y, H ≤ 2^E` and `W ≥ 2(E + 1)N + E + 4`
(`Ellipsoid.selStr_eq`).

## Main definitions

* `Ellipsoid.selEnc`, `Ellipsoid.selEntry`, `Ellipsoid.selStr`.

## Main results

* `Ellipsoid.WordFn.selEntry`, `Ellipsoid.selStr_mem_FP`, `Ellipsoid.selStr_eq`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming

/-- The stored vector of a selection state. -/
def selEnc (s : SelState) (t : ℕ) : ℤ :=
  if t = 0 then s.eu.a else if t = 1 then s.eu.b else if t = 2 then s.eu.p else
  if t = 3 then s.eu.p' else if t = 4 then s.eu.q else if t = 5 then s.eu.q' else
  if t = 6 then s.bp else s.bq

/-- The selection state of a stored vector. -/
def selDec (v : ℕ → ℤ) : SelState := ⟨⟨v 0, v 1, v 2, v 3, v 4, v 5⟩, v 6, v 7⟩

/-- Decoding a stored selection state. -/
theorem selDec_selEnc (s : SelState) : selDec (selEnc s) = s := by
  obtain ⟨⟨a, b, p, p', q, q'⟩, bp, bq⟩ := s
  simp [selDec, selEnc]

/-- Entry `t` of the next stored selection state. -/
def selEntry (W : ℕ) (X Y H : ℤ) (i : ℕ) (v : ℕ → ℤ) (t : ℕ) : ℤ :=
  selEnc (selNextW W X Y H i (selDec v)) t

/-- The initial selection state for `X/Y`. -/
def selInit (X Y : ℤ) : SelState := ⟨⟨X, Y, 1, 0, 0, 1⟩, 0, 0⟩

/-- The string loop of `N` rounds of the selection. -/
def selStr (W : ℕ) (X Y H : ℤ) (N : ℕ) : List Bool :=
  loopN (fun i x => vecStr W (selEntry W X Y H i (rdW W x)) 8) N (vecStr W (selEnc (selInit X Y)) 8)

/-- The next selection state depends only on the stored entries. -/
theorem selEntry_congr (W : ℕ) (X Y H : ℤ) (i : ℕ) (v v' : ℕ → ℤ) (h : ∀ t < 8, v t = v' t) :
    ∀ t < 8, selEntry W X Y H i v t = selEntry W X Y H i v' t := by
  intro t _
  have : selDec v = selDec v' := by
    simp only [selDec, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  rw [selEntry, selEntry, this]

/-! ### Polynomial time -/

section FP

variable {W : List Bool → ℕ} {X Y H : List Bool → ℤ} {I T : List Bool → ℕ}
  {S : List Bool → List Bool}

/-- Stored selection states of polynomial-time words. -/
theorem WordFn.selEnc_ite {a b p p' q q' bp bq : List Bool → ℤ} (ha : WordFn W a) (hb : WordFn W b)
    (hp : WordFn W p) (hp' : WordFn W p') (hq : WordFn W q) (hq' : WordFn W q')
    (hbp : WordFn W bp) (hbq : WordFn W bq) (hT : UnaryFn T) :
    WordFn W fun z => selEnc ⟨⟨a z, b z, p z, p' z, q z, q' z⟩, bp z, bq z⟩ (T z) := by
  have e : ∀ n : ℕ, FPPred fun z => T z = n := fun n => FPPred.eq hT (UnaryFn.const n)
  exact WordFn.ite (e 0) ha (WordFn.ite (e 1) hb (WordFn.ite (e 2) hp (WordFn.ite (e 3) hp'
    (WordFn.ite (e 4) hq (WordFn.ite (e 5) hq' (WordFn.ite (e 6) hbp hbq))))))

/-- The Euclidean step on words, field by field. -/
theorem euNextW_eq_ite (W : ℕ) (s : EuState) : euNextW W s =
    ⟨if negW W (-s.b) then s.b else s.a,
      if negW W (-s.b) then s.a - s.b * fdivW W s.a s.b else s.b,
      if negW W (-s.b) then s.p * fdivW W s.a s.b + s.p' else s.p,
      if negW W (-s.b) then s.p else s.p',
      if negW W (-s.b) then s.q * fdivW W s.a s.b + s.q' else s.q,
      if negW W (-s.b) then s.q else s.q'⟩ := by
  unfold euNextW; split_ifs <;> rfl

/-- The selection step on words, field by field. -/
theorem selNextW_eq_ite (W : ℕ) (X Y H : ℤ) (i : ℕ) (s : SelState) :
    selNextW W X Y H i s = ⟨euNextW W s.eu,
      if ¬ negW W (H - (euNextW W s.eu).q) ∧ (i = 0 ∨
        negW W (absW W (X * (euNextW W s.eu).q - (euNextW W s.eu).p * Y) * s.bq -
          absW W (X * s.bq - s.bp * Y) * (euNextW W s.eu).q)) then (euNextW W s.eu).p else s.bp,
      if ¬ negW W (H - (euNextW W s.eu).q) ∧ (i = 0 ∨
        negW W (absW W (X * (euNextW W s.eu).q - (euNextW W s.eu).p * Y) * s.bq -
          absW W (X * s.bq - s.bp * Y) * (euNextW W s.eu).q)) then (euNextW W s.eu).q
      else s.bq⟩ := by
  unfold selNextW; split_ifs <;> rfl

/-- The absolute value of words is polynomial-time. -/
theorem WordFn.absW {v : List Bool → ℤ} (hv : WordFn W v) : WordFn W fun z => absW (W z) (v z) :=
  WordFn.ite (FPPred.negW hv) hv.neg hv

/-- **Every entry of the next stored selection state is a polynomial-time word.** -/
theorem WordFn.selEntry (hX : WordFn W X) (hY : WordFn W Y) (hH : WordFn W H) (hI : UnaryFn I)
    (hT : UnaryFn T) (hS : S ∈ FP) :
    WordFn W fun z =>
      Ellipsoid.selEntry (W z) (X z) (Y z) (H z) (I z) (Ellipsoid.rdW (W z) (S z)) (T z) := by
  have hW := hX.width
  have r : ∀ n : ℕ, WordFn W fun z => Ellipsoid.rdW (W z) (S z) n := fun n =>
    Ellipsoid.WordFn.rdW hW hS (UnaryFn.const n)
  have hpos : FPPred fun z => negW (W z) (-Ellipsoid.rdW (W z) (S z) 1) :=
    Ellipsoid.FPPred.negW (r 1).neg
  have hqd := Ellipsoid.WordFn.fdivW (r 0) (r 1)
  have ea := WordFn.ite hpos (r 1) (r 0)
  have eb := WordFn.ite hpos ((r 0).sub ((r 1).mul hqd)) (r 1)
  have ep := WordFn.ite hpos (((r 2).mul hqd).add (r 3)) (r 2)
  have ep' := WordFn.ite hpos (r 2) (r 3)
  have eq := WordFn.ite hpos (((r 4).mul hqd).add (r 5)) (r 4)
  have eq' := WordFn.ite hpos (r 4) (r 5)
  have hkeep := (FPPred.negW (hH.sub eq)).not.and ((FPPred.eq hI (UnaryFn.const 0)).or
    (FPPred.negW ((Ellipsoid.WordFn.absW ((hX.mul eq).sub (ep.mul hY))).mul (r 7) |>.sub
      ((Ellipsoid.WordFn.absW ((hX.mul (r 7)).sub ((r 6).mul hY))).mul eq))))
  refine (WordFn.selEnc_ite ea eb ep ep' eq eq' (WordFn.ite hkeep ep (r 6))
    (WordFn.ite hkeep eq (r 7)) hT).of_eq fun z => ?_
  rw [Ellipsoid.selEntry, selNextW_eq_ite, euNextW_eq_ite]
  rfl

/-- The string selection is polynomial-time. -/
theorem selStr_mem_FP (hX : WordFn W X) (hY : WordFn W Y) (hH : WordFn W H) {N : List Bool → ℕ}
    (hN : UnaryFn N) : (fun z => selStr (W z) (X z) (Y z) (H z) (N z)) ∈ FP := by
  have hW := hX.width
  have hinit : (fun z => vecStr (W z) (selEnc (selInit (X z) (Y z))) 8) ∈ FP := by
    refine vecStr_mem_FP (UnaryFn.const 8) ?_
    have hZ := pairFst_mem_FP
    have hW' := hW.comp hZ
    exact WordFn.selEnc_ite (hX.comp hZ) (hY.comp hZ) (WordFn.const hW' 1) (WordFn.const hW' 0)
      (WordFn.const hW' 0) (WordFn.const hW' 1) (WordFn.const hW' 0) (WordFn.const hW' 0)
      UnaryFn.idx
  exact vecLoop_mem_FP
    (G := fun z i x => Ellipsoid.selEntry (W z) (X z) (Y z) (H z) i (rdW (W z) x))
    hW (UnaryFn.const 8) hN hinit (fun _ => length_vecStr _ _ _)
    fun hZ hX' hI' hT' =>
      Ellipsoid.WordFn.selEntry (hX.comp hZ) (hY.comp hZ) (hH.comp hZ) hI' hT' hX'

end FP

/-! ### What the string loop computes -/

/-- The stored entries of a bounded selection state fit their words. -/
theorem fits_selEnc {W E k : ℕ} (hW : 2 * ((E + 1) * k) + E + 4 ≤ W) {s : SelState}
    (hs : SelInv E k s) : ∀ t, Fits W (selEnc s t) := by
  obtain ⟨ha, hb0, hb, hp, hp', hq, hq', hbp, hbq⟩ := hs
  have hb' : |s.eu.b| ≤ 2 ^ E := by rwa [abs_of_nonneg hb0]
  have f1 : ∀ x : ℤ, |x| ≤ 2 ^ E → Fits W x := fun x hx => fits_of_pw hx (by omega)
  have f2 : ∀ x : ℤ, |x| ≤ 2 ^ ((E + 1) * k) → Fits W x := fun x hx => fits_of_pw hx (by omega)
  intro t
  unfold selEnc
  split_ifs
  exacts [f1 _ ha, f1 _ hb', f2 _ hp, f2 _ hp', f2 _ hq, f2 _ hq', f2 _ hbp, f2 _ hbq]

/-- **The string selection stores the integer selection.** -/
theorem selStr_eq {W E N : ℕ} (hW : 2 * ((E + 1) * N) + E + 4 ≤ W) {X Y H : ℤ}
    (hX : |X| ≤ 2 ^ E) (hY0 : 0 ≤ Y) (hY : Y ≤ 2 ^ E) (hH : |H| ≤ 2 ^ E) :
    selStr W X Y H N = vecStr W (selEnc (selRun X Y H N)) 8 := by
  have hinv := selLoop_inv hW hX hY0 hY hH
  rw [← selRunW_eq hW hX hY0 hY hH, selStr, selRunW]
  refine loopN_semiconj (fun s => vecStr W (selEnc s) 8) _ _ _ _ fun i hi => ?_
  obtain ⟨heq, hs⟩ := hinv i hi.le
  have hfit : ∀ t < 8, Fits W (selEnc (loopN (selNextW W X Y H) i (selInit X Y)) t) := by
    intro t _
    rw [selInit, heq]
    exact fits_selEnc (by nlinarith) hs t
  rw [vecStep_enc (selEntry_congr W X Y H i) hfit]
  exact vecStr_congr fun t _ => by rw [selEntry, selDec_selEnc]

end Ellipsoid

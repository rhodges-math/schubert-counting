module

public import SchubertCounting.Ellipsoid.EllStr

/-!
# The string round is polynomial-time

If the dimension and the two exponents are polynomial-time unary numbers, the objective entries
are polynomial-time words and the oracle is polynomial-time (`Ellipsoid.EllData.PolyTime`), then
every entry of the next state is a polynomial-time word of the context
(`Ellipsoid.EllData.PolyTime.entry`), for every string as old state. No bound on the oracle's
answers is needed.

## Main definitions

* `Ellipsoid.EllData.PolyTime`.

## Main results

* `Ellipsoid.EllData.PolyTime.entry`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming

/-- Reading the context through the first component is polynomial-time. -/
theorem comp_fst {Z : List Bool → List Bool} (hZ : Z ∈ FP) : (fun y => Z (pairFst y)) ∈ FP := by
  have := mem_FP_comp pairFst_mem_FP hZ; exact this

/-- The numerator `muNum d` is a polynomial-time word. -/
theorem WordFn.muNum {W D : List Bool → ℕ} (hW : UnaryFn W) (hD : UnaryFn D) :
    WordFn W fun z => muNum (D z) := by
  have hd := WordFn.ofNat hW hD
  have h1 := WordFn.const hW 1
  refine (((((WordFn.const hW 8).mul hd).mul (hd.add h1)).add h1).mul (hd.mul hd)).of_eq
    fun z => ?_
  simp only [Ellipsoid.muNum]; ring

/-- The denominator `muDen d` is a polynomial-time word. -/
theorem WordFn.muDen {W D : List Bool → ℕ} (hW : UnaryFn W) (hD : UnaryFn D) :
    WordFn W fun z => muDen (D z) := by
  have hd := WordFn.ofNat hW hD
  have h1 := WordFn.const hW 1
  refine (((((WordFn.const hW 8).mul hd).mul (hd.add h1)).mul ((hd.mul hd).sub h1)).mul
    (hd.add h1)).of_eq fun z => ?_
  simp only [Ellipsoid.muDen]; ring

/-- The rounded shift on words is polynomial-time. -/
theorem WordFn.wShift {W B D : List Bool → ℕ} {v S : List Bool → ℤ} (hv : WordFn W v)
    (hS : WordFn W S) (hB : UnaryFn B) (hD : UnaryFn D) :
    WordFn W fun z => wShift (W z) (B z) (D z) (v z) (S z) := by
  have hW := hv.width
  have hd1 := (WordFn.ofNat hW hD).add (WordFn.const hW 1)
  have hden : WordFn W fun z => ((D z : ℤ) + 1) ^ 2 * S z :=
    ((hd1.mul hd1).mul hS).of_eq fun z => by ring
  have hr := Ellipsoid.WordFn.sqrtW (Ellipsoid.WordFn.fdivW (hv.mul hv) hden) hB
  exact WordFn.ite (FPPred.negW hv) hr.neg hr

namespace EllData

/-- The instance data are polynomial-time. -/
structure PolyTime (E : EllData) : Prop where
  dim : UnaryFn E.dim
  hexp : UnaryFn E.hexp
  sexp : UnaryFn E.sexp
  obj : WordFn (fun y => E.sexp (pairFst y) + 2) fun y => E.obj (pairFst y) (pairSnd y).length
  sep : E.sep ∈ FP

variable {E : EllData} (P : E.PolyTime)

namespace PolyTime

include P

/-- The objective exponent is a polynomial-time number. -/
theorem lexBits : UnaryFn fun z => Ellipsoid.lexBits (E.dim z) (E.hexp z) (E.sexp z) :=
  (((((UnaryFn.const 2).mul P.hexp).add (UnaryFn.const 3)).mul P.dim).add P.sexp).add
    (UnaryFn.const 1)

/-- The number of steps is a polynomial-time number. -/
theorem steps : UnaryFn E.steps := by
  have hd := P.dim
  have hh := P.hexp
  have hB : UnaryFn fun z => runB (E.dim z) (E.hexp z) (E.sexp z) :=
    ((((hd.mul (hd.add (UnaryFn.const 2))).add (hd.mul (hd.add ((UnaryFn.const 2).mul hh)))).add
      (((UnaryFn.const 4).mul hd).mul hh)).add (((UnaryFn.const 2).mul hd).mul
      (((UnaryFn.const 5).add ((UnaryFn.const 6).mul hh)).add P.lexBits))).add (UnaryFn.const 1)
  exact ((UnaryFn.const 2).mul (hd.add (UnaryFn.const 1))).mul hB

/-- The precision is a polynomial-time number. -/
theorem pr : UnaryFn E.pr :=
  (P.steps.add ((UnaryFn.const 3).mul P.dim)).add (UnaryFn.const 7)

/-- The size exponent is a polynomial-time number. -/
theorem sz : UnaryFn E.sz := (UnaryFn.const 6).mul P.pr

/-- The word width is a polynomial-time number. -/
theorem wid : UnaryFn E.wid :=
  (((((UnaryFn.const 2).mul P.sz).add ((UnaryFn.const 9).mul P.pr)).add P.sexp)).add
    (UnaryFn.const 8)

/-- The number of square-root bits is a polynomial-time number. -/
theorem bits : UnaryFn E.bits := (P.sz.add ((UnaryFn.const 2).mul P.pr)).add (UnaryFn.const 1)

/-- The number of entries of a state is a polynomial-time number. -/
theorem len : UnaryFn E.len :=
  ((P.dim.mul P.dim).add ((UnaryFn.const 2).mul P.dim)).add (UnaryFn.const 1)

variable {Z X : List Bool → List Bool} (hZ : Z ∈ FP) (hX : X ∈ FP)

include hZ hX

/-- Reading an entry of the stored state is polynomial-time. -/
theorem rd {I : List Bool → ℕ} (hI : UnaryFn I) :
    WordFn (fun y => E.wid (Z y)) fun y => rdW (E.wid (Z y)) (X y) (I y) :=
  WordFn.rdW (P.wid.comp hZ) hX hI

omit hX in
/-- The perturbed objective entries are polynomial-time words. -/
theorem lexW {J : List Bool → ℕ} (hJ : UnaryFn J) :
    WordFn (fun y => E.wid (Z y)) fun y => E.lex (Z y) (J y) := by
  have hW := P.wid.comp hZ
  have hcw : WordFn (fun y => E.wid (Z y)) fun y => E.cw (Z y) (J y) :=
    WordFn.wordInt hW (WordFn.atIndex (W := fun z => E.sexp z + 2) (f := E.obj) P.obj hZ hJ)
      fun y => by rw [length_word]; unfold EllData.wid; omega
  have htb : WordFn (fun y => E.wid (Z y)) fun y => E.tb (Z y) := by
    refine (((WordFn.const hW 1).mul_pow (K := fun y => 2 * E.hexp (Z y) + 1)
      (((UnaryFn.const 2).mul (P.hexp.comp hZ)).add (UnaryFn.const 1))).add
      (WordFn.const hW 1)).of_eq fun y => ?_
    simp only [tb]; push_cast; ring
  exact ((htb.pow (P.dim.comp hZ)).mul hcw).add (htb.pow hJ)

/-- The oracle query is polynomial-time. -/
theorem query : (fun y => E.query (Z y) (rdW (E.wid (Z y)) (X y))) ∈ FP := by
  refine mem_FP_pair (mem_FP_pair hZ ((P.pr.comp hZ).replicate_mem_FP true)) ?_
  refine vecStr_mem_FP (W := fun y => E.wid (Z y)) (P.dim.comp hZ) ?_
  exact P.rd (comp_fst hZ) (comp_fst hX)
    (((P.dim.comp (comp_fst hZ)).mul (P.dim.comp (comp_fst hZ))).add UnaryFn.idx)

/-- The oracle answer is polynomial-time. -/
theorem ans : (fun y => E.ans (Z y) (rdW (E.wid (Z y)) (X y))) ∈ FP := by
  have := mem_FP_comp (P.query hZ hX) P.sep; exact this

/-- The membership flag is a polynomial-time test. -/
theorem flag : FPPred fun y => E.flag (Z y) (rdW (E.wid (Z y)) (X y)) = true := by
  have h : (fun y => pairFst (E.ans (Z y) (rdW (E.wid (Z y)) (X y)))) ∈ FP := by
    have := mem_FP_comp (P.ans hZ hX) pairFst_mem_FP; exact this
  exact FPPred.getBit h (UnaryFn.const 0)

/-- The cut direction entries are polynomial-time words. -/
theorem dir {J : List Bool → ℕ} (hJ : UnaryFn J) :
    WordFn (fun y => E.wid (Z y)) fun y => E.dir (Z y) (rdW (E.wid (Z y)) (X y)) (J y) := by
  have h : (fun y => pairSnd (E.ans (Z y) (rdW (E.wid (Z y)) (X y)))) ∈ FP := by
    have := mem_FP_comp (P.ans hZ hX) pairSnd_mem_FP; exact this
  exact WordFn.ite (P.flag hZ hX) (P.lexW hZ hJ).neg (P.rd hZ h hJ)

/-- The entries of `M g` are polynomial-time words. -/
theorem mg {I : List Bool → ℕ} (hI : UnaryFn I) :
    WordFn (fun y => E.wid (Z y)) fun y => E.mg (Z y) (rdW (E.wid (Z y)) (X y)) (I y) := by
  have hZ' := comp_fst hZ
  have hX' := comp_fst hX
  refine WordFn.sum (P.wid.comp hZ) (P.dim.comp hZ) ?_
  exact (P.rd hZ' hX' (((hI.comp pairFst_mem_FP).mul (P.dim.comp hZ')).add UnaryFn.idx)).mul
    (P.dir hZ' hX' UnaryFn.idx)

/-- The form `gᵀ M g` is a polynomial-time word. -/
theorem sq : WordFn (fun y => E.wid (Z y)) fun y => E.sq (Z y) (rdW (E.wid (Z y)) (X y)) := by
  have hZ' := comp_fst hZ
  have hX' := comp_fst hX
  exact WordFn.sum (P.wid.comp hZ) (P.dim.comp hZ)
    ((P.dir hZ' hX' UnaryFn.idx).mul (P.mg hZ' hX' UnaryFn.idx))

/-- The found flag is a polynomial-time test. -/
theorem fnd : FPPred fun y => E.fnd (Z y) (rdW (E.wid (Z y)) (X y)) :=
  FPPred.negW (P.rd hZ hX (((P.dim.comp hZ).mul (P.dim.comp hZ)).add
    ((UnaryFn.const 2).mul (P.dim.comp hZ)))).neg

/-- The comparison of the centres is a polynomial-time test. -/
theorem better : FPPred fun y => E.better (Z y) (rdW (E.wid (Z y)) (X y)) := by
  have hZ' := comp_fst hZ
  have hX' := comp_fst hX
  have hdd := (P.dim.comp hZ').mul (P.dim.comp hZ')
  have h1 := WordFn.sum (P.wid.comp hZ) (P.dim.comp hZ)
    (f := fun y j => E.lex (Z y) j *
      rdW (E.wid (Z y)) (X y) (E.dim (Z y) * E.dim (Z y) + E.dim (Z y) + j))
    ((P.lexW hZ' UnaryFn.idx).mul (P.rd hZ' hX' ((hdd.add (P.dim.comp hZ')).add UnaryFn.idx)))
  have h2 := WordFn.sum (P.wid.comp hZ) (P.dim.comp hZ)
    (f := fun y j => E.lex (Z y) j * rdW (E.wid (Z y)) (X y) (E.dim (Z y) * E.dim (Z y) + j))
    ((P.lexW hZ' UnaryFn.idx).mul (P.rd hZ' hX' (hdd.add UnaryFn.idx)))
  exact (FPPred.negW (h1.sub h2)).of_iff fun y => by unfold EllData.better; exact Iff.rfl

/-- **Every entry of the next state is a polynomial-time word.** -/
theorem entry {T : List Bool → ℕ} (hT : UnaryFn T) :
    WordFn (fun y => E.wid (Z y)) fun y => E.entry (Z y) (rdW (E.wid (Z y)) (X y)) (T y) := by
  have hW := P.wid.comp hZ
  have hd := P.dim.comp hZ
  have hdd := hd.mul hd
  have hdW := (WordFn.ofNat hW hd).add (WordFn.const hW 1)
  have hsq := P.sq hZ hX
  have hmat := Ellipsoid.WordFn.fdivW ((WordFn.muNum hW hd).mul
    (((hdW.mul hsq).mul (P.rd hZ hX hT)).sub
    (((WordFn.const hW 2).mul (P.mg hZ hX (hT.div hd))).mul (P.mg hZ hX (hT.mod hd)))))
    ((WordFn.muDen hW hd).mul hsq)
  have hctr := (P.rd hZ hX hT).sub
    (Ellipsoid.WordFn.wShift (P.mg hZ hX (hT.sub hdd)) hsq (P.bits.comp hZ) hd)
  have hbest := WordFn.ite ((P.flag hZ hX).and ((P.fnd hZ hX).not.or (P.better hZ hX)))
    (P.rd hZ hX (hT.sub hd)) (P.rd hZ hX hT)
  have hfound := WordFn.ite ((P.fnd hZ hX).or (P.flag hZ hX)) (WordFn.const hW 1)
    (WordFn.const hW 0)
  exact WordFn.ite (FPPred.lt hT hdd) hmat (WordFn.ite (FPPred.lt hT (hdd.add hd)) hctr
    (WordFn.ite (FPPred.lt hT (hdd.add ((UnaryFn.const 2).mul hd))) hbest hfound))

end PolyTime

end EllData

end Ellipsoid

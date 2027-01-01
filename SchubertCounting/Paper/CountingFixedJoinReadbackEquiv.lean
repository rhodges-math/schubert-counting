module

public import SchubertCounting.Paper.CountingFixedJoinProductSolve

/-! # Changing coefficient and target coordinates in the finite join readback -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {R S : Type} [Ring R] [Ring S] {ι β β' : Type*} {N h : ℕ}

/-- Apply a coefficient map to each stored join window. -/
def StoredJoinWindows.map (T : StoredJoinWindows ι R N h) (φ : R →+* S) :
    StoredJoinWindows ι S N h :=
  ⟨T.base.map φ, fun l => (T.individual l).map φ, T.simultaneous.map φ⟩

/-- The target index map on the coefficient equations. -/
def joinStateEquiv (h N : ℕ) (q : β' ≃ β) : ((Fin h × β') × Fin N) ≃ ((Fin h × β) × Fin N) :=
  ((Equiv.refl (Fin h)).prodCongr q).prodCongr (Equiv.refl (Fin N))

/-- The target index map on the output coefficient rows. -/
def joinReadbackEquiv (N : ℕ) (q : β' ≃ β) : β' × Fin N ≃ β × Fin N :=
  q.prodCongr (Equiv.refl (Fin N))

private theorem shiftedContractedWindow_map (T : StoredJoinWindows ι R N h) (φ : R →+* S)
    (e : Fin h) (b : ℕ) (l : Option ι) :
    shiftWindow b (contractedWindow (T.map φ).base (T.map φ).individual
        (T.map φ).simultaneous e l) =
      (shiftWindow b (contractedWindow T.base T.individual T.simultaneous e l)).map φ := by
  refine Matrix.ext fun i j => ?_
  cases l <;> by_cases hb : b ≤ i.2.val <;>
    simp [shiftWindow, contractedWindow, StoredJoinWindows.map, hb, apply_ite φ]

variable [DecidableEq β] [DecidableEq β']

/-- The right-hand columns only change by the corresponding coefficient and index maps. -/
theorem finiteJoinInput_map_reindex (φ : R →+* S) (q : β' ≃ β)
    (T : StoredJoinWindows ι R N h) (e : Fin h) (b : ℕ) :
    finiteJoinCols (β := β') (T.map φ) e b =
      ((finiteJoinCols T e b).submatrix (joinStateEquiv h N q) q).map φ := by
  refine Matrix.ext ?_
  rintro ⟨⟨i, a⟩, d⟩ c
  by_cases hd : b ≤ d.val <;> by_cases hc : a = c <;>
    simp [finiteJoinCols, shiftWindow, repeatBaseColWindow, StoredJoinWindows.map, joinStateEquiv,
      hd, hc, q.injective.eq_iff]

/-- The left readback matrix only changes by the corresponding coefficient and index maps. -/
theorem finiteJoinReadback_map_reindex (φ : R →+* S) (q : β' ≃ β)
    (T : StoredJoinWindows ι R N h) (e : Fin h) (b : ℕ) :
    finiteJoinReadback (β := β') (T.map φ) e b =
      ((finiteJoinReadback T e b).submatrix (joinReadbackEquiv N q)
          (joinStateEquiv h N q)).map φ := by
  refine Matrix.ext ?_
  rintro ⟨a, d⟩ ⟨⟨i, c⟩, f⟩
  by_cases hfd : f ≤ d
  · by_cases hd : b ≤ d.val - f.val <;> by_cases hc : a = c <;>
      simp [finiteJoinReadback, convolutionWindow, shiftWindow, repeatBaseRowWindow,
        StoredJoinWindows.map, joinStateEquiv, joinReadbackEquiv, hfd, hd, hc, q.injective.eq_iff]
  · simp [finiteJoinReadback, convolutionWindow, joinStateEquiv, joinReadbackEquiv, hfd]

variable [Fintype ι]

omit [DecidableEq β] [DecidableEq β'] in
/-- The system matrix commutes with mapping the stored windows and the target tuple. -/
theorem finiteJoinSystem_map_reindex (φ : R →+* S) (q : β' ≃ β)
    (T : StoredJoinWindows ι R N h) (e : Fin h) (bits : Option ι → Bool)
    (Y : Option ι → Matrix β β R) :
    finiteJoinSystem (T.map φ) e bits (fun l => ((Y l).submatrix q q).map φ) =
      ((finiteJoinSystem T e bits Y).submatrix (joinStateEquiv h N q)
          (joinStateEquiv h N q)).map φ := by
  refine Matrix.ext ?_
  rintro ⟨⟨i, a⟩, d⟩ ⟨⟨j, c⟩, f⟩
  by_cases hfd : f ≤ d
  · simp [finiteJoinSystem, convolutionWindow, joinStateEquiv, tensorWindow, hfd,
      shiftedContractedWindow_map, map_sum]
  · simp [finiteJoinSystem, convolutionWindow, joinStateEquiv, hfd]

variable [Fintype β] [Fintype β']

/-- Ring and target-index equivalences preserve both consistency and the common output
of every solution of the finite join system. -/
theorem fixedJoinReadback_map_reindex_iff (φ : R ≃+* S) (q : β' ≃ β)
    (T : StoredJoinWindows ι R N h) (e : Fin h) (b : ℕ) (bits : Option ι → Bool)
    (Y : Option ι → Matrix β β R) (Z : Matrix (β × Fin N) β R) :
    FixedJoinReadback (T.map φ.toRingHom) e b bits (fun l => ((Y l).submatrix q q).map φ.toRingHom)
      ((Z.submatrix (joinReadbackEquiv N q) q).map φ.toRingHom) ↔
      FixedJoinReadback T e b bits Y Z := by
  let A := finiteJoinSystem T e bits Y
  let B := finiteJoinCols (β := β) T e b
  let U := finiteJoinReadback (β := β) T e b
  let d := joinStateEquiv h N q
  let r := joinReadbackEquiv N q
  let f := (Matrix.reindex d.symm q.symm).trans φ.toEquiv.mapMatrix
  let g := (Matrix.reindex r.symm q.symm).trans φ.toEquiv.mapMatrix
  unfold FixedJoinReadback
  rw [finiteJoinSystem_map_reindex φ.toRingHom q T e bits Y,
    finiteJoinInput_map_reindex φ.toRingHom q T e b,
    finiteJoinReadback_map_reindex φ.toRingHom q T e b]
  change ((∃ W, (A.submatrix d d).map φ.toRingHom * W = f B) ∧
    ∀ W, (A.submatrix d d).map φ.toRingHom * W = f B →
        (U.submatrix r d).map φ.toRingHom * W = g Z) ↔
    (∃ W, A * W = B) ∧ ∀ W, A * W = B → U * W = Z
  have hIn (W) : (A.submatrix d d).map φ.toRingHom * f W = f B ↔ A * W = B := by
    change (A.submatrix d d).map φ.toRingHom * (W.submatrix d q).map φ.toRingHom = f B ↔ A * W = B
    rw [← Matrix.map_mul (f := φ.toRingHom), Matrix.submatrix_mul_equiv]
    change f (A * W) = f B ↔ A * W = B
    exact f.injective.eq_iff
  have hOut (W) : (U.submatrix r d).map φ.toRingHom * f W = g Z ↔ U * W = Z := by
    change (U.submatrix r d).map φ.toRingHom * (W.submatrix d q).map φ.toRingHom = g Z ↔ U * W = Z
    rw [← Matrix.map_mul (f := φ.toRingHom), Matrix.submatrix_mul_equiv]
    change g (U * W) = g Z ↔ U * W = Z
    exact g.injective.eq_iff
  constructor
  · rintro ⟨⟨W, hW⟩, hRead⟩
    obtain ⟨V, rfl⟩ := f.surjective W
    exact ⟨⟨V, (hIn V).mp hW⟩, fun V hV => (hOut V).mp (hRead (f V) ((hIn V).mpr hV))⟩
  · rintro ⟨⟨V, hV⟩, hRead⟩
    refine ⟨⟨f V, (hIn V).mpr hV⟩, fun W hW => ?_⟩
    obtain ⟨V', rfl⟩ := f.surjective W
    exact (hOut V').mpr (hRead V' ((hIn V').mp hW))

end Counting.FixedJoin

module

public import SchubertCounting.Paper.CountingFixedJoinProductInitialSpec
public import SchubertCounting.Paper.CountingFixedJoinDigitLoopSpec

/-! # The packed outer scalar oracle and its typed result encoding -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra LinearProgramming Matrix

/-- A scalar result distinguishes shared failure, infinite order, and finite order. -/
def productScalarRowCode (U : ℕ) : Option (WithTop ℤ) → List Bool
  | none => [false, false] ++ word U 0
  | some none => [true, false] ++ word U 0
  | some (some d) => [true, true] ++ word U d

/-- The list result shares one leading success bit and keeps one row packet per query. -/
def productScalarOrdersCode (U : ℕ) : Option (List (WithTop ℤ)) → List Bool
  | none => [false]
  | some orders => [true] ++ orders.flatMap (fun d => productScalarRowCode U (some d))

variable (F : FieldCode)
variable {z : List Bool} {l r s hX hY : ℕ}
variable (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
variable (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
variable (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
variable (eX : Fin hX) (eY : Fin hY)
variable (width : ℕ) (costX : Fin l → ℤ) (costY : Fin r → ℤ)
variable (costXCode costYCode : List Bool) (v : Fin s → F.K z)

local notation "D" => productShapeOf (l := l) (r := r) eX eY
local notation "W" => (width + 1)
local notation "U" => scalarProductWordWidth D s W
local notation "budget" => (2 * hX * s)
local notation "PC" => productAffineCode F C
local notation "PX" => FPNormRank.subCode F z l hX TX
local notation "PY" => FPNormRank.subCode F z r hY TY
local notation "PV" => productVectorCode F v
local notation "typed" => productScalarOrders C TX TY eX eY width costX costY v

/-- The inner run correspondence is needed only for rows whose square and border
both pass their fullness tests. Its returned order fits in the signed output word. -/
def ProductScalarRunMatches : Prop :=
  ∀ u : Fin s → F.K z, productBaseFull C TX TY eX eY = true →
    productBaseFull (productOrderBorder C u v) TX TY eX eY = true →
    ∃ next : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY (6 * budget),
      typed [u] = some [↑next.order] ∧
      productSignedOrderRunS F z PX PY costXCode costYCode
        (productTablesCode F (productOrderInitial C TX TY eX eY u v budget).table)
        D budget U W = productOrderStateCode F U next ∧
      Fits U next.order

private theorem scalarOrders_singleton_border_fail (u : Fin s → F.K z)
    (hBase : productBaseFull C TX TY eX eY = true)
    (hBorder : productBaseFull (productOrderBorder C u v) TX TY eX eY ≠ true) :
    typed [u] = some [⊤] := by
  simp [productScalarOrders, hBase, hBorder]

/-- With a full common square the outer row packet implements the typed singleton query. -/
theorem fullProductRowOrderS_enc_of_run (u : Fin s → F.K z)
    (hBase : productBaseFull C TX TY eX eY = true)
    (hRun : ProductScalarRunMatches F C TX TY eX eY width costX costY costXCode costYCode v) :
    fullProductRowOrderS F z PC PX PY (productVectorCode F u) PV costXCode costYCode D s W =
      productScalarRowCode U ((typed [u]).bind List.head?) := by
  unfold fullProductRowOrderS
  dsimp only
  rw [productBorderCodeS_enc F C u v eX eY,
    productZeroBaseFullS_enc F (productOrderBorder C u v) TX TY eX eY]
  by_cases hB : productBaseFull (productOrderBorder C u v) TX TY eX eY = true
  · obtain ⟨next, hTyped, hRunCode, -⟩ := hRun u hBase hB
    rw [ite_eq_left hB]
    have hInit := productZeroTablesS_enc F C TX TY eX eY u v budget
    have hSize : (D).firstSize = hX := rfl
    simp only [hSize, hInit, hRunCode, productOrderStateCode_success,
      productOrderStateCode_word, hTyped]
    exact congrArg (fun x => [true, true] ++ x) (fitTo_of_length (length_word _ _))
  · rw [ite_eq_right hB,
      scalarOrders_singleton_border_fail F C TX TY eX eY width costX costY v u hBase hB]
    rfl

/-- The packed singleton scalar query has the typed failure, infinity, or finite encoding. -/
theorem productRowOrderS_enc_of_run (u : Fin s → F.K z)
    (hRun : ProductScalarRunMatches F C TX TY eX eY width costX costY costXCode costYCode v) :
    productRowOrderS F z PC PX PY (productVectorCode F u) PV costXCode costYCode D s W =
      productScalarRowCode U ((typed [u]).bind List.head?) := by
  unfold productRowOrderS
  rw [productZeroBaseFullS_enc F C TX TY eX eY]
  by_cases hBase : productBaseFull C TX TY eX eY = true
  · rw [ite_eq_left hBase]
    exact fullProductRowOrderS_enc_of_run F C TX TY eX eY width costX costY costXCode
        costYCode v u hBase hRun
  · have h : typed [u] = none := by simp [productScalarOrders, hBase]
    rw [ite_eq_right hBase, h]
    rfl

/-- A finite typed result gives the exact signed word and its range certificate. -/
theorem productRowOrderS_finite_of_run (u : Fin s → F.K z) {a : ℤ}
    (hRun : ProductScalarRunMatches F C TX TY eX eY width costX costY costXCode costYCode v)
    (hTyped : typed [u] = some [↑a]) :
    productRowOrderS F z PC PX PY (productVectorCode F u) PV costXCode costYCode D s W =
      [true, true] ++ word U a ∧ Fits U a := by
  refine ⟨?_, ?_⟩
  · have h := productRowOrderS_enc_of_run F C TX TY eX eY width costX costY costXCode
      costYCode v u hRun
    rw [hTyped] at h
    exact h
  · have hBase : productBaseFull C TX TY eX eY = true := by
      by_contra hn
      simp [productScalarOrders, hn] at hTyped
    have hBorder : productBaseFull (productOrderBorder C u v) TX TY eX eY = true := by
      by_contra hn
      rw [scalarOrders_singleton_border_fail F C TX TY eX eY width costX costY v u
          hBase hn] at hTyped
      simp at hTyped
    obtain ⟨next, h, -, hFits⟩ := hRun u hBase hBorder
    have ha : next.order = a := by simpa using h.symm.trans hTyped
    rwa [ha] at hFits

private theorem mapM_scalarRowCode {α : Type*} (wordWidth : ℕ) (rows : List α)
    (f : α → Option (WithTop ℤ)) (h : ∀ u ∈ rows, ∃ a, f u = some a) :
    ∃ orders, rows.mapM f = some orders ∧
      rows.flatMap (fun u => productScalarRowCode wordWidth (f u)) =
        orders.flatMap (fun a => productScalarRowCode wordWidth (some a)) := by
  induction rows with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons u us ih =>
    obtain ⟨a, ha⟩ := h u List.mem_cons_self
    obtain ⟨orders, hOrders, hEnc⟩ := ih fun w hw => h w (List.mem_cons_of_mem u hw)
    exact ⟨a :: orders, by simp [List.mapM_cons, ha, hOrders],
      by simp only [List.flatMap_cons, ha, hEnc]⟩

/-- The shared-square list oracle is the packet encoding of the typed list evaluation. -/
theorem productRowOrdersS_enc_of_run (rows : List (Fin s → F.K z))
    (hRun : ProductScalarRunMatches F C TX TY eX eY width costX costY costXCode costYCode v) :
    productRowOrdersS F z PC PX PY (productRowsCode F rows) PV costXCode costYCode D s
        W rows.length =
      productScalarOrdersCode U (typed rows) := by
  unfold productRowOrdersS
  rw [productZeroBaseFullS_enc F C TX TY eX eY]
  by_cases hBase : productBaseFull C TX TY eX eY = true
  · rw [ite_eq_left hBase]
    let f (u : Fin s → F.K z) : Option (WithTop ℤ) :=
      if productBaseFull (productOrderBorder C u v) TX TY eX eY then
        (productOrderRun TX TY eX eY budget width costX costY
          (productOrderInitial C TX TY eX eY u v budget)).map (fun next => ↑next.order)
      else some ⊤
    let row (u : Fin s → F.K z) := (typed [u]).bind List.head?
    have hList (xs : List (Fin s → F.K z)) : typed xs = xs.mapM f := by
      unfold productScalarOrders
      rw [ite_eq_left hBase]
    have hRow (u : Fin s → F.K z) : row u = f u := by
      change (typed [u]).bind List.head? = _
      rw [hList [u]]
      cases h : f u <;> simp [List.mapM_cons, h]
    have hSome (u : Fin s → F.K z) : ∃ a, row u = some a := by
      by_cases hB : productBaseFull (productOrderBorder C u v) TX TY eX eY = true
      · obtain ⟨next, hU, -, -⟩ := hRun u hBase hB
        exact ⟨↑next.order, by simp [row, hU]⟩
      · have h := scalarOrders_singleton_border_fail F C TX TY eX eY width costX costY v u hBase hB
        exact ⟨⊤, by simp [row, h]⟩
    obtain ⟨orders, hOrders, hEnc⟩ := mapM_scalarRowCode U rows row fun u _ => hSome u
    have hTyped : typed rows = some orders :=
      (hList rows).trans
          ((congrArg (fun f => rows.mapM f) (funext fun u => (hRow u).symm)).trans hOrders)
    rw [hTyped]
    have hRows : (List.range rows.length).flatMap (fun i =>
        fullProductRowOrderS F z PC PX PY (blockOf (s * F.w z) (productRowsCode F rows) i)
          PV costXCode costYCode D s W) =
      rows.flatMap (fun u => productScalarRowCode U (row u)) := by
      simp only [List.flatMap_def]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi hj
        have hr : i < rows.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_range]
        rw [productRowsCode_row F rows ⟨i, hr⟩]
        exact fullProductRowOrderS_enc_of_run F C TX TY eX eY width costX costY costXCode costYCode
          v rows[i] hBase hRun
    rw [hRows, hEnc]
    rfl
  · have h : typed rows = none := by simp [productScalarOrders, hBase]
    rw [ite_eq_right hBase, h]
    rfl

end Counting.FixedJoin
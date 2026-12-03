module
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Basic

/-! # Collapsing the complement of an open subspace to the compactification point -/

@[expose] public section
noncomputable section
open Set Topology
open scoped OnePoint

namespace Whitehead.OpenCollapse
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def collapse (U : Set X) (x : X) : OnePoint U := by
  classical
  exact if hx : x ∈ U then (⟨x, hx⟩ : U) else ∞

omit [TopologicalSpace X] in
@[simp] theorem collapse_mem (U : Set X) (x : U) : collapse U x = (x : OnePoint U) := by
  classical
  simp only [collapse, dite_eq_left x.2]

omit [TopologicalSpace X] in
@[simp] theorem collapse_notMem (U : Set X) {x : X} (hx : x ∉ U) : collapse U x = ∞ := by
  classical
  simp only [collapse, dite_eq_right hx]

omit [TopologicalSpace X] in
theorem preimage_of_not_infty (U : Set X) (s : Set (OnePoint U)) (hs : ∞ ∉ s) :
    collapse U ⁻¹' s = Subtype.val '' (((↑) : U → OnePoint U) ⁻¹' s) := by
  classical
  ext x
  by_cases hx : x ∈ U
  · constructor
    · intro h
      exact ⟨⟨x, hx⟩, by simpa [collapse, hx] using h, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      simpa only [Set.mem_preimage, collapse_mem] using ha
  · constructor
    · intro h
      exact (hs (by simpa [collapse, hx] using h)).elim
    · rintro ⟨a, _, ha⟩
      exact (hx (ha ▸ a.2)).elim

omit [TopologicalSpace X] in
theorem preimage_of_infty (U : Set X) (s : Set (OnePoint U)) (hs : ∞ ∈ s) :
    collapse U ⁻¹' s = (Subtype.val '' ((((↑) : U → OnePoint U) ⁻¹' s)ᶜ))ᶜ := by
  have h := preimage_of_not_infty U sᶜ (fun h => h hs)
  have hc := congrArg (fun t : Set X => tᶜ) h
  simpa only [Set.preimage_compl, compl_compl] using hc

theorem continuous_collapse [T2Space X] (U : Set X) (hU : IsOpen U) :
    Continuous (collapse U) := by
  apply continuous_def.mpr
  intro s hs
  by_cases hinf : ∞ ∈ s
  · rw [preimage_of_infty U s hinf]
    have hc := (OnePoint.isOpen_iff_of_mem hinf).1 hs
    exact (hc.2.image continuous_subtype_val).isClosed.isOpen_compl
  · rw [preimage_of_not_infty U s hinf]
    exact hU.isOpenMap_subtype_val _ ((OnePoint.isOpen_iff_of_notMem hinf).1 hs)

omit [TopologicalSpace X] in
theorem collapse_surjective (U : Set X) (hU : Uᶜ.Nonempty) :
    Function.Surjective (collapse U) := by
  intro q
  induction q using OnePoint.rec with
  | infty =>
    obtain ⟨x, hx⟩ := hU
    exact ⟨x, collapse_notMem U hx⟩
  | coe x => exact ⟨x.1, collapse_mem U x⟩

theorem isQuotientMap_collapse [T2Space X] [CompactSpace X] (U : Set X)
    [LocallyCompactSpace U] (hU : IsOpen U) (hne : Uᶜ.Nonempty) :
    Topology.IsQuotientMap (collapse U) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (collapse_surjective U hne) (continuous_collapse U hU)

def descendValue (U : Set X) (g : X → Y) (y : Y) : OnePoint U → Y :=
  OnePoint.rec y (fun x => g x)

omit [TopologicalSpace X] [TopologicalSpace Y] in
@[simp] theorem descendValue_infty (U : Set X) (g : X → Y) (y : Y) :
    descendValue U g y ∞ = y := rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
@[simp] theorem descendValue_coe (U : Set X) (g : X → Y) (y : Y) (x : U) :
    descendValue U g y (x : OnePoint U) = g x := rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem descendValue_collapse (U : Set X) (g : X → Y) (y : Y)
    (hy : ∀ x, x ∉ U → g x = y) (x : X) :
    descendValue U g y (collapse U x) = g x := by
  classical
  by_cases hx : x ∈ U
  · simp only [collapse, dite_eq_left hx, descendValue_coe]
  · rw [collapse_notMem U hx, descendValue_infty, hy x hx]

/-- Descent is continuous because the collapse is an actual topological quotient. -/
def descend [T2Space X] [CompactSpace X] (U : Set X) [LocallyCompactSpace U]
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) (g : C(X, Y)) (y : Y)
    (hy : ∀ x, x ∉ U → g x = y) : C(OnePoint U, Y) where
  toFun := descendValue U g y
  continuous_toFun := (isQuotientMap_collapse U hU hne).continuous_iff.mpr
    (g.continuous.congr (fun x => (descendValue_collapse U g y hy x).symm))

@[simp] theorem descend_collapse [T2Space X] [CompactSpace X] (U : Set X)
    [LocallyCompactSpace U] (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    (g : C(X, Y)) (y : Y) (hy : ∀ x, x ∉ U → g x = y) (x : X) :
    descend U hU hne g y hy (collapse U x) = g x :=
  descendValue_collapse U g y hy x

/-- Homotopies descend as well; the value at the collapsed boundary may move. -/
def descendFamily [T2Space X] [CompactSpace X] (U : Set X) [LocallyCompactSpace U]
    (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    (H : C(unitInterval × X, Y)) (b : C(unitInterval, Y))
    (hb : ∀ s x, x ∉ U → H (s, x) = b s) : C(unitInterval × OnePoint U, Y) where
  toFun st := descendValue U (fun x => H (st.1, x)) (b st.1) st.2
  continuous_toFun := by
    apply (isQuotientMap_collapse U hU hne).continuous_lift_prod_right
    exact H.continuous.congr (fun p =>
      (descendValue_collapse U (fun x => H (p.1, x)) (b p.1) (hb p.1) p.2).symm)

@[simp] theorem descendFamily_collapse [T2Space X] [CompactSpace X] (U : Set X)
    [LocallyCompactSpace U] (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    (H : C(unitInterval × X, Y)) (b : C(unitInterval, Y))
    (hb : ∀ s x, x ∉ U → H (s, x) = b s) (s : unitInterval) (x : X) :
    descendFamily U hU hne H b hb (s, collapse U x) = H (s, x) :=
  descendValue_collapse U (fun x => H (s, x)) (b s) (hb s) x

end Whitehead.OpenCollapse

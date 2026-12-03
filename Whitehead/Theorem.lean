module
public import Whitehead.CellularSurjectivity
public import Whitehead.VerticalPaths

/-! # Whitehead's theorem for CW complexes

A continuous weak homotopy equivalence of CW complexes has a homotopy inverse.
All topological lifting lemmas used below are proved in this project from Mathlib.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Topology

namespace Whitehead
universe u
variable {X Y : TopCat.{u}}

/-- Whitehead's theorem, with weak equivalence expressed by the actual homotopy groups
at every source point and the actual set of path components. -/
theorem whitehead (cX : TopCat.CWComplex X) (cY : TopCat.CWComplex Y)
    (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) : IsHomotopyEquivalence f := by
  let E := TopCat.of (MappingPath f)
  let p : E ⟶ Y := TopCat.ofHom (MappingPath.project f)
  obtain ⟨l, hl⟩ := exists_lift_CW cY p (MappingPath.hasDiskLifting f hf) (𝟙 Y)
  have hlcm : (MappingPath.project f).comp l.hom = ContinuousMap.id Y :=
    congrArg (fun h : Y ⟶ Y => h.hom) hl
  let g := (MappingPath.retract f).comp l.hom
  have hright : (f.comp g).Homotopic (ContinuousMap.id Y) := by
    have h := ContinuousMap.Homotopic.comp
      (⟨MappingPath.projectionHomotopy f⟩ :
        (f.comp (MappingPath.retract f)).Homotopic (MappingPath.project f))
      (ContinuousMap.Homotopic.refl l.hom)
    simpa only [g, ContinuousMap.comp_assoc, hlcm] using h
  let a := l.hom.comp f
  let b := MappingPath.inclusion f
  have hab : ∀ x, MappingPath.project f (a x) = MappingPath.project f (b x) := by
    intro x
    exact congrArg (fun k : C(Y, Y) => k (f x)) hlcm
  have hAB : a.Homotopic b := homotopic_CW_lifts f hf cX a b hab
  have hleft := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (MappingPath.retract f)) hAB
  refine ⟨g, ?_, hright⟩
  simpa only [g, a, b, ContinuousMap.comp_assoc, MappingPath.retract_include] using hleft

/-- The resulting homotopy equivalence has forward map exactly the specified map `f`. -/
def whiteheadEquiv (cX : TopCat.CWComplex X) (cY : TopCat.CWComplex Y)
    (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) : ContinuousMap.HomotopyEquiv X Y :=
  homotopyEquivOfIsHomotopyEquivalence f (whitehead cX cY f hf)

@[simp] theorem whiteheadEquiv_toFun (cX : TopCat.CWComplex X) (cY : TopCat.CWComplex Y)
    (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) : (whiteheadEquiv cX cY f hf).toFun = f := rfl

end Whitehead

module
public import Whitehead.CellCylinder
public import Mathlib.Topology.ContinuousOn

/-! # Homotopy extension for a closed ball and its boundary sphere -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead.CellCylinder
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]

abbrev Sphere (V : Type*) [NormedAddCommGroup V] := {x : V // ‖x‖ = 1}

def boundaryInclusion (b : Sphere V) : Ball V := ⟨b.1, le_of_eq b.2⟩

omit [NormedSpace ℝ V] in
@[fun_prop] theorem continuous_boundaryInclusion : Continuous (boundaryInclusion (V := V)) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val

def hornValue (a : C(Ball V, Y)) (H : C(unitInterval × Sphere V, Y)) (p : Horn V) : Y :=
  if h : p.1.1 = 0 then a p.1.2
  else H (p.1.1, ⟨p.1.2.1, p.2.resolve_left h⟩)

omit [NormedSpace ℝ V] in
theorem hornValue_bottom (a : C(Ball V, Y)) (H : C(unitInterval × Sphere V, Y))
    (p : Horn V) (hp : p.1.1 = 0) : hornValue a H p = a p.1.2 := by
  simp only [hornValue, dite_eq_left hp]

omit [NormedSpace ℝ V] in
theorem hornValue_side (a : C(Ball V, Y)) (H : C(unitInterval × Sphere V, Y))
    (h₀ : ∀ b, H (0, b) = a (boundaryInclusion b))
    (p : Horn V) (hp : ‖p.1.2.1‖ = 1) :
    hornValue a H p = H (p.1.1, ⟨p.1.2.1, hp⟩) := by
  by_cases hs : p.1.1 = 0
  · rw [hornValue_bottom a H p hs, hs]
    exact (h₀ ⟨p.1.2.1, hp⟩).symm
  · simp only [hornValue, dite_eq_right hs]

omit [NormedSpace ℝ V] in
theorem continuous_hornValue (a : C(Ball V, Y)) (H : C(unitInterval × Sphere V, Y))
    (h₀ : ∀ b, H (0, b) = a (boundaryInclusion b)) : Continuous (hornValue a H) := by
  let B : Set (Horn V) := {p | p.1.1 = 0}
  let S : Set (Horn V) := {p | ‖p.1.2.1‖ = 1}
  have hB : IsClosed B := isClosed_eq (by fun_prop) continuous_const
  have hS : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hcover : B ∪ S = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, B, S]
    exact p.2
  have hb : ContinuousOn (hornValue a H) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : B => a p.1.1.2) := by fun_prop
    exact hc.congr (fun p => (hornValue_bottom a H p.1 p.2).symm)
  have hs : ContinuousOn (hornValue a H) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : S => H (p.1.1.1, ⟨p.1.1.2.1, p.2⟩)) := by fun_prop
    exact hc.congr (fun p => (hornValue_side a H h₀ p.1 p.2).symm)
  rw [← continuousOn_univ, ← hcover]
  exact hb.union_of_isClosed hs hB hS

/-- Extension of the boundary homotopy, constructed using the explicit cylinder retraction. -/
def extendHomotopy (a : C(Ball V, Y)) (H : C(unitInterval × Sphere V, Y))
    (h₀ : ∀ b, H (0, b) = a (boundaryInclusion b)) : C(unitInterval × Ball V, Y) :=
  (⟨hornValue a H, continuous_hornValue a H h₀⟩ : C(Horn V, Y)).comp toHorn

@[simp] theorem extendHomotopy_initial (a : C(Ball V, Y))
    (H : C(unitInterval × Sphere V, Y))
    (h₀ : ∀ b, H (0, b) = a (boundaryInclusion b)) (x : Ball V) :
    extendHomotopy a H h₀ (0, x) = a x := by
  change hornValue a H (toHorn (0, x)) = a x
  have heq : toHorn (0, x) = (⟨(0, x), Or.inl rfl⟩ : Horn V) :=
    toHorn_fixed ⟨(0, x), Or.inl rfl⟩
  rw [heq]
  exact hornValue_bottom a H _ rfl

@[simp] theorem extendHomotopy_boundary (a : C(Ball V, Y))
    (H : C(unitInterval × Sphere V, Y))
    (h₀ : ∀ b, H (0, b) = a (boundaryInclusion b)) (s : unitInterval) (b : Sphere V) :
    extendHomotopy a H h₀ (s, boundaryInclusion b) = H (s, b) := by
  change hornValue a H (toHorn (s, boundaryInclusion b)) = H (s, b)
  let p : Horn V := ⟨(s, boundaryInclusion b), Or.inr b.2⟩
  have heq : toHorn (s, boundaryInclusion b) = p := toHorn_fixed p
  rw [heq]
  exact hornValue_side a H h₀ p b.2

theorem exists_homotopy_extension (a : C(Ball V, Y))
    (H : C(unitInterval × Sphere V, Y))
    (h₀ : ∀ b, H (0, b) = a (boundaryInclusion b)) :
    ∃ K : C(unitInterval × Ball V, Y),
      (∀ x, K (0, x) = a x) ∧
      (∀ s b, K (s, boundaryInclusion b) = H (s, b)) :=
  ⟨extendHomotopy a H h₀, extendHomotopy_initial a H h₀, extendHomotopy_boundary a H h₀⟩

end Whitehead.CellCylinder

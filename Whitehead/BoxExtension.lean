module
public import Whitehead.BoxBoundary

/-! # Homotopy extension on an interval times a ball -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead.CellCylinder
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]

theorem exists_box_homotopy_extension (a : C(unitInterval × Ball V, Y))
    (H : C(unitInterval × BoxBoundary V, Y)) (h₀ : ∀ b, H (0, b) = a b.1) :
    ∃ K : C(unitInterval × (unitInterval × Ball V), Y),
      (∀ p, K (0, p) = a p) ∧ (∀ s b, K (s, b.1) = H (s, b)) := by
  let e : (unitInterval × Ball V) ≃ₜ Ball (ℝ × V) := boxBallHomeomorph
  let d : BoxBoundary V ≃ₜ Sphere (ℝ × V) := boxBoundaryHomeomorph
  let a' := a.comp ⟨e.symm, e.symm.continuous⟩
  let H' := H.comp ((ContinuousMap.id unitInterval).prodMap ⟨d.symm, d.symm.continuous⟩)
  have h₀' : ∀ b, H' (0, b) = a' (boundaryInclusion b) := fun b => h₀ (d.symm b)
  obtain ⟨K, hK₀, hKbd⟩ := exists_homotopy_extension a' H' h₀'
  refine ⟨K.comp ((ContinuousMap.id unitInterval).prodMap ⟨e, e.continuous⟩), ?_, ?_⟩
  · intro p
    change K (0, e p) = a p
    rw [hK₀]
    exact congrArg a (e.symm_apply_apply p)
  · intro s b
    change K (s, e b.1) = H (s, b)
    have h : e b.1 = boundaryInclusion (d b) := rfl
    rw [h, hKbd]
    exact congrArg (fun c => H (s, c)) (d.symm_apply_apply b)

end Whitehead.CellCylinder

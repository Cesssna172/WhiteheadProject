module
public import Whitehead.RelativeBallLifting
public import Whitehead.DiskExtension

/-! # Relative homotopy lifting for the native disk pairs -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead.MappingPath
universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_relative_disk_homotopy_lift (f : C(X, Y)) (n : ℕ)
    (a : C(TopCat.disk.{w} n, MappingPath f))
    (H : C(unitInterval × TopCat.disk.{w} n, Y))
    (A : C(unitInterval × TopCat.diskBoundary.{w} n, MappingPath f))
    (hH₀ : ∀ z, H (0, z) = project f (a z))
    (hA₀ : ∀ b, A (0, b) = a (TopCat.diskBoundaryInclusion n b))
    (hAp : ∀ s b, project f (A (s, b)) = H (s, TopCat.diskBoundaryInclusion n b)) :
    ∃ L : C(unitInterval × TopCat.disk.{w} n, MappingPath f),
      (∀ z, L (0, z) = a z) ∧
      (∀ s b, L (s, TopCat.diskBoundaryInclusion n b) = A (s, b)) ∧
      (∀ s z, project f (L (s, z)) = H (s, z)) := by
  let e := diskHomeomorph.{w} n
  let d := boundaryHomeomorph.{w} n
  let a' := a.comp ⟨e.symm, e.symm.continuous⟩
  let H' := H.comp ((ContinuousMap.id unitInterval).prodMap ⟨e.symm, e.symm.continuous⟩)
  let A' := A.comp ((ContinuousMap.id unitInterval).prodMap ⟨d.symm, d.symm.continuous⟩)
  have hH₀' : ∀ z, H' (0, z) = project f (a' z) := fun z => hH₀ (e.symm z)
  have hA₀' : ∀ b, A' (0, b) = a' (CellCylinder.boundaryInclusion b) := by
    intro b
    change A (0, d.symm b) = a (e.symm (CellCylinder.boundaryInclusion b))
    rw [diskHomeomorph_symm_boundary]
    exact hA₀ _
  have hAp' : ∀ s b, project f (A' (s, b)) = H' (s, CellCylinder.boundaryInclusion b) := by
    intro s b
    change project f (A (s, d.symm b)) = H (s, e.symm (CellCylinder.boundaryInclusion b))
    rw [diskHomeomorph_symm_boundary]
    exact hAp _ _
  obtain ⟨L, hL₀, hLbd, hLp⟩ :=
    exists_relative_ball_homotopy_lift f a' H' A' hH₀' hA₀' hAp'
  refine ⟨L.comp ((ContinuousMap.id unitInterval).prodMap ⟨e, e.continuous⟩), ?_, ?_, ?_⟩
  · intro z
    change L (0, e z) = a z
    rw [hL₀]
    exact congrArg a (e.symm_apply_apply z)
  · intro s b
    change L (s, e (TopCat.diskBoundaryInclusion n b)) = A (s, b)
    rw [diskHomeomorph_boundary, hLbd]
    exact congrArg (fun c => A (s, c)) (d.symm_apply_apply b)
  · intro s z
    change project f (L (s, e z)) = H (s, z)
    rw [hLp]
    exact congrArg (fun c => H (s, c)) (e.symm_apply_apply z)

end Whitehead.MappingPath

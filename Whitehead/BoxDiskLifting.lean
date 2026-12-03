module
public import Whitehead.RadialTransport
public import Whitehead.DiskLifting

/-! # The entire boundary of a disk cylinder is a disk boundary pair -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead
open CellCylinder
universe u v w

theorem exists_box_disk_pair (n : ℕ) :
    ∃ e : (unitInterval × Ball (EuclideanSpace ℝ (Fin n))) ≃ₜ TopCat.disk.{w} (n + 1),
    ∃ d : BoxBoundary (EuclideanSpace ℝ (Fin n)) ≃ₜ TopCat.diskBoundary.{w} (n + 1),
      ∀ b, e b.1 = TopCat.diskBoundaryInclusion (n + 1) (d b) := by
  let E := EuclideanSpace ℝ (Fin n)
  let W := ℝ × E
  let F := EuclideanSpace ℝ (Fin (n + 1))
  have hr : Module.finrank ℝ W = Module.finrank ℝ F := by
    simp [W, E, F, Module.finrank_prod, Nat.add_comm]
  let L : W ≃L[ℝ] F := (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hr).some
  let s := sphereHomeomorph L
  let : CompactSpace (Sphere F) := (boundaryHomeomorph.{w} (n + 1)).compactSpace
  let : CompactSpace (Sphere W) := s.symm.compactSpace
  let f₀ : Sphere F := boundaryHomeomorph.{w} (n + 1)
    (ULift.up (CubeSphere.compactificationSphere n OnePoint.infty))
  let h := ballHomeomorphOfSphere s (s.symm f₀) f₀
  let e := (boxBallHomeomorph (V := E)).trans (h.trans (diskHomeomorph.{w} (n + 1)).symm)
  let d := (boxBoundaryHomeomorph (V := E)).trans
    (s.trans (boundaryHomeomorph.{w} (n + 1)).symm)
  refine ⟨e, d, ?_⟩
  intro b
  change (diskHomeomorph (n + 1)).symm (h (boxBallHomeomorph b.1)) =
    TopCat.diskBoundaryInclusion (n + 1) ((boundaryHomeomorph (n + 1)).symm
      (s (boxBoundaryHomeomorph b)))
  have hb : boxBallHomeomorph b.1 = boundaryInclusion (boxBoundaryHomeomorph b) := rfl
  rw [hb]
  change (diskHomeomorph (n + 1)).symm
    (ballHomeomorphOfSphere s (s.symm f₀) f₀ (boundaryInclusion (boxBoundaryHomeomorph b))) = _
  rw [ballHomeomorphOfSphere_boundary, diskHomeomorph_symm_boundary]

namespace MappingPath
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_box_lift (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) (n : ℕ)
    (a : C(BoxBoundary (EuclideanSpace ℝ (Fin n)), MappingPath f))
    (b : C(unitInterval × Ball (EuclideanSpace ℝ (Fin n)), Y))
    (hab : ∀ z, project f (a z) = b z.1) :
    ∃ l : C(unitInterval × Ball (EuclideanSpace ℝ (Fin n)), MappingPath f),
      (∀ z, l z.1 = a z) ∧ (∀ z, project f (l z) = b z) := by
  obtain ⟨e, d, hpair⟩ := exists_box_disk_pair.{0} n
  have hsymm (z : TopCat.diskBoundary.{0} (n + 1)) :
      e.symm (TopCat.diskBoundaryInclusion (n + 1) z) = (d.symm z).1 := by
    apply e.injective
    rw [Homeomorph.apply_symm_apply, hpair, Homeomorph.apply_symm_apply]
  let a' := a.comp ⟨d.symm, d.symm.continuous⟩
  let b' := b.comp ⟨e.symm, e.symm.continuous⟩
  have hab' : ∀ z, project f (a' z) = b' (TopCat.diskBoundaryInclusion (n + 1) z) := by
    intro z
    change project f (a (d.symm z)) = b (e.symm (TopCat.diskBoundaryInclusion (n + 1) z))
    rw [hsymm]
    exact hab (d.symm z)
  obtain ⟨l, hlbd, hlp⟩ := exists_disk_lift f hf (n + 1) a' b' hab'
  refine ⟨l.comp ⟨e, e.continuous⟩, ?_, ?_⟩
  · intro z
    change l (e z.1) = a z
    rw [hpair, hlbd]
    exact congrArg a (d.symm_apply_apply z)
  · intro z
    change project f (l (e z)) = b z
    rw [hlp]
    exact congrArg b (e.symm_apply_apply z)

end MappingPath
end Whitehead

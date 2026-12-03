module
public import Whitehead.CellExtension
public import Mathlib.Topology.Category.TopCat.Sphere

/-! # Homotopy extension for Mathlib's native topological disks -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead
universe u v
variable {Y : Type v} [TopologicalSpace Y]

def diskHomeomorph (n : ℕ) :
    TopCat.disk.{u} n ≃ₜ CellCylinder.Ball (EuclideanSpace ℝ (Fin n)) :=
  Homeomorph.ulift.trans (Homeomorph.setCongr (show
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 = {x | ‖x‖ ≤ 1} from by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]))

def boundaryHomeomorph (n : ℕ) :
    TopCat.diskBoundary.{u} n ≃ₜ CellCylinder.Sphere (EuclideanSpace ℝ (Fin n)) :=
  Homeomorph.ulift.trans (Homeomorph.setCongr (show
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 = {x | ‖x‖ = 1} from by
    ext x
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]))

theorem diskHomeomorph_boundary (n : ℕ) (b : TopCat.diskBoundary.{u} n) :
    diskHomeomorph n (TopCat.diskBoundaryInclusion n b) =
      CellCylinder.boundaryInclusion (boundaryHomeomorph n b) := by
  apply Subtype.ext
  rfl

theorem diskHomeomorph_symm_boundary (n : ℕ)
    (b : CellCylinder.Sphere (EuclideanSpace ℝ (Fin n))) :
    (diskHomeomorph n).symm (CellCylinder.boundaryInclusion b) =
      TopCat.diskBoundaryInclusion n ((boundaryHomeomorph n).symm b) := by
  apply (diskHomeomorph n).injective
  rw [Homeomorph.apply_symm_apply, diskHomeomorph_boundary, Homeomorph.apply_symm_apply]

/-- The native disk pair has the homotopy extension property, including dimension zero. -/
theorem exists_disk_homotopy_extension (n : ℕ) (a : C(TopCat.disk.{u} n, Y))
    (H : C(unitInterval × TopCat.diskBoundary.{u} n, Y))
    (h₀ : ∀ b, H (0, b) = a (TopCat.diskBoundaryInclusion n b)) :
    ∃ K : C(unitInterval × TopCat.disk.{u} n, Y),
      (∀ x, K (0, x) = a x) ∧
      (∀ s b, K (s, TopCat.diskBoundaryInclusion n b) = H (s, b)) := by
  let a' : C(CellCylinder.Ball (EuclideanSpace ℝ (Fin n)), Y) :=
    a.comp ⟨(diskHomeomorph.{u} n).symm, (diskHomeomorph.{u} n).symm.continuous⟩
  let H' : C(unitInterval × CellCylinder.Sphere (EuclideanSpace ℝ (Fin n)), Y) :=
    H.comp ((ContinuousMap.id unitInterval).prodMap
      ⟨(boundaryHomeomorph.{u} n).symm, (boundaryHomeomorph.{u} n).symm.continuous⟩)
  have h₀' : ∀ b, H' (0, b) = a' (CellCylinder.boundaryInclusion b) := by
    intro b
    change H (0, (boundaryHomeomorph n).symm b) =
      a ((diskHomeomorph n).symm (CellCylinder.boundaryInclusion b))
    rw [diskHomeomorph_symm_boundary]
    exact h₀ _
  obtain ⟨K, hK₀, hKbd⟩ := CellCylinder.exists_homotopy_extension a' H' h₀'
  refine ⟨K.comp ((ContinuousMap.id unitInterval).prodMap
    ⟨diskHomeomorph.{u} n, (diskHomeomorph.{u} n).continuous⟩),
    ?_, ?_⟩
  · intro x
    change K (0, diskHomeomorph n x) = a x
    rw [hK₀]
    exact congrArg a ((diskHomeomorph n).symm_apply_apply x)
  · intro s b
    change K (s, diskHomeomorph n (TopCat.diskBoundaryInclusion n b)) = H (s, b)
    rw [diskHomeomorph_boundary, hKbd]
    change H (s, (boundaryHomeomorph n).symm (boundaryHomeomorph n b)) = H (s, b)
    rw [Homeomorph.symm_apply_apply]

end Whitehead

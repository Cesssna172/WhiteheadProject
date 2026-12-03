module
public import Whitehead.MappingFiber
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-! # The zero-dimensional disk lifting problem follows from surjectivity on π₀ -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace Whitehead
universe u

def diskZeroPoint : TopCat.disk.{u} 0 := ULift.up ⟨0, by simp⟩

theorem diskZero_eq (x : TopCat.disk.{u} 0) : x = diskZeroPoint := by
  apply ULift.ext
  apply Subtype.ext
  exact Subsingleton.elim _ _

theorem diskBoundaryZero_false (b : TopCat.diskBoundary.{u} 0) : False := by
  have hb := b.down.property
  have hz : b.down.val = 0 := Subsingleton.elim _ _
  simp only [Metric.mem_sphere, hz, dist_self, zero_ne_one] at hb

theorem hasLiftingProperty_diskZero_of_surjective {E Y : TopCat.{u}} (p : E ⟶ Y)
    (hp : Function.Surjective p) :
    HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} 0) p := by
  constructor
  intro a b sq
  obtain ⟨e, he⟩ := hp (b diskZeroPoint)
  apply CommSq.HasLift.mk'
  refine { l := TopCat.ofHom (ContinuousMap.const _ e), fac_left := ?_, fac_right := ?_ }
  · ext z
    exact (diskBoundaryZero_false z).elim
  · ext z
    change p e = b z
    rw [diskZero_eq z]
    exact he

theorem MappingPath.hasLiftingProperty_diskZero {X Y : TopCat.{u}} (f : C(X, Y))
    (hf : IsWeakHomotopyEquivalence f) :
    HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} 0)
      (TopCat.ofHom (MappingPath.project f)) :=
  hasLiftingProperty_diskZero_of_surjective _ (MappingPath.project_surjective hf)

end Whitehead

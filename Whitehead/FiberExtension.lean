module
public import Whitehead.ConeExtension
public import Whitehead.ZeroLifting

/-! # Disk extension of sphere maps in canonical homotopy fibers -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead.MappingFiber
universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- There is no basepoint constraint on the given sphere map. This is extension
inside a single fiber; a relative lifting theorem over a varying disk map is still needed. -/
theorem exists_disk_extension_add_two (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (x : X) (n : ℕ) (a : C(TopCat.diskBoundary.{w} (n + 2), MappingFiber f (f x))) :
    ∃ K : C(TopCat.disk.{w} (n + 2), MappingFiber f (f x)),
      ∀ b, K (TopCat.diskBoundaryInclusion (n + 2) b) = a b := by
  let a' : C(CubeSphere.Sphere n, MappingFiber f (f x)) :=
    a.comp ⟨ULift.up, by fun_prop⟩
  obtain ⟨H⟩ := nullhomotopic_sphere f hf x n a'
  have ha : a.Homotopic (ContinuousMap.const _ (basePoint f x)) := by
    refine ⟨⟨⟨fun st => H (st.1, st.2.down), by fun_prop⟩, ?_, ?_⟩⟩
    · intro z
      exact H.map_zero_left z.down
    · intro z
      exact H.map_one_left z.down
  exact exists_disk_extension_of_nullhomotopic (n + 2)
    (ULift.up (CubeSphere.basePoint n)) a (basePoint f x) ha

theorem diskBoundaryOne_finite : Finite (TopCat.diskBoundary.{w} 1) := by
  classical
  let : Fintype (CubeSphere.interior (Fin 0)) := Fintype.ofFinite _
  let : Fintype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Fintype.ofEquiv (OnePoint (CubeSphere.interior (Fin 0)))
      (CubeSphere.compactificationSphere 0).toEquiv
  exact inferInstanceAs (Finite (ULift.{w}
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)))

theorem nullhomotopic_of_discrete {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [PathConnectedSpace B] (a : C(A, B)) (b : B) :
    a.Homotopic (ContinuousMap.const _ b) := by
  let P : C(A, C(unitInterval, B)) :=
    ⟨fun z => (PathConnectedSpace.somePath (a z) b).toContinuousMap,
      continuous_of_discreteTopology⟩
  exact ⟨⟨⟨fun st => P st.2 st.1, by fun_prop⟩,
    fun z => (PathConnectedSpace.somePath (a z) b).source,
    fun z => (PathConnectedSpace.somePath (a z) b).target⟩⟩

/-- Every disk-boundary map into this fiber extends, including dimensions zero and one.
This assertion concerns a fixed fiber, not an arbitrary square over the target space. -/
theorem exists_disk_extension (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (x : X) (n : ℕ) (a : C(TopCat.diskBoundary.{w} n, MappingFiber f (f x))) :
    ∃ K : C(TopCat.disk.{w} n, MappingFiber f (f x)),
      ∀ b, K (TopCat.diskBoundaryInclusion n b) = a b := by
  match n with
  | 0 =>
    exact ⟨ContinuousMap.const _ (basePoint f x), fun b => (diskBoundaryZero_false b).elim⟩
  | 1 =>
    let : Finite (TopCat.diskBoundary.{w} 1) := diskBoundaryOne_finite
    let : T2Space (TopCat.diskBoundary.{w} 1) := inferInstanceAs
      (T2Space (ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)))
    let : DiscreteTopology (TopCat.diskBoundary.{w} 1) := inferInstance
    let : PathConnectedSpace (MappingFiber f (f x)) := pathConnectedSpace_of_weak f hf (f x)
    exact exists_disk_extension_of_nullhomotopic 1
      (ULift.up (CubeSphere.compactificationSphere 0 OnePoint.infty)) a (basePoint f x)
      (nullhomotopic_of_discrete a (basePoint f x))
  | n + 2 => exact exists_disk_extension_add_two f hf x n a

end Whitehead.MappingFiber

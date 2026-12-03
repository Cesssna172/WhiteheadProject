module
public import Whitehead.BoxDiskLifting
public import Whitehead.CellularLifting

/-! # Paths within the fibers and homotopy uniqueness of CW lifts -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead
universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

abbrev EndpointData (f : C(X, Y)) :=
  {p : MappingPath f × MappingPath f // MappingPath.project f p.1 = MappingPath.project f p.2}

abbrev VerticalPath (f : C(X, Y)) :=
  {p : C(unitInterval, MappingPath f) //
    ∀ t, MappingPath.project f (p t) = MappingPath.project f (p 0)}

namespace VerticalPath
open MappingPath CellCylinder
variable (f : C(X, Y))

def endpoints : C(VerticalPath f, EndpointData f) where
  toFun p := ⟨(p.1 0, p.1 1), (p.2 1).symm⟩
  continuous_toFun := by fun_prop

theorem exists_ball_endpoint_lift (hf : IsWeakHomotopyEquivalence f) (n : ℕ)
    (a : C(Sphere (EuclideanSpace ℝ (Fin n)), VerticalPath f))
    (b : C(Ball (EuclideanSpace ℝ (Fin n)), EndpointData f))
    (hab : ∀ z, endpoints f (a z) = b (boundaryInclusion z)) :
    ∃ l : C(Ball (EuclideanSpace ℝ (Fin n)), VerticalPath f),
      (∀ z, l (boundaryInclusion z) = a z) ∧ (∀ z, endpoints f (l z) = b z) := by
  let E := EuclideanSpace ℝ (Fin n)
  let a₀ : C(unitInterval × Ball E, MappingPath f) := ⟨fun sz => (b sz.2).1.1, by fun_prop⟩
  let a₁ : C(unitInterval × Ball E, MappingPath f) := ⟨fun sz => (b sz.2).1.2, by fun_prop⟩
  let S : C((unitInterval × Sphere E) × unitInterval, MappingPath f) :=
    ⟨fun p => (a p.1.2).1 p.2, by fun_prop⟩
  have hS₀ : ∀ s z, S ((s, z), 0) = a₀ (s, boundaryInclusion z) :=
    fun _ z => congrArg (fun p : EndpointData f => p.1.1) (hab z)
  have hS₁ : ∀ s z, S ((s, z), 1) = a₁ (s, boundaryInclusion z) :=
    fun _ z => congrArg (fun p : EndpointData f => p.1.2) (hab z)
  let aB : C(BoxBoundary E, MappingPath f) :=
    ⟨fun z => boxValue a₀ a₁ S (0, z), (continuous_boxValue a₀ a₁ S hS₀ hS₁).comp
      (continuous_const.prodMk continuous_id)⟩
  let bB : C(unitInterval × Ball E, Y) := ⟨fun tz => project f (b tz.2).1.1, by fun_prop⟩
  have habB : ∀ z, project f (aB z) = bB z.1 := by
    intro z
    rcases z.2 with ht | ht | hz
    · change project f (boxValue a₀ a₁ S (0, z)) = project f (b z.1.2).1.1
      rw [boxValue_zero a₀ a₁ S (0, z) ht]
      rfl
    · change project f (boxValue a₀ a₁ S (0, z)) = project f (b z.1.2).1.1
      rw [boxValue_one a₀ a₁ S (0, z) ht]
      exact (b z.1.2).2.symm
    · change project f (boxValue a₀ a₁ S (0, z)) = project f (b z.1.2).1.1
      rw [boxValue_side a₀ a₁ S hS₀ hS₁ (0, z) hz]
      exact ((a ⟨z.1.2.1, hz⟩).2 z.1.1).trans
        (congrArg (project f) (hS₀ 0 ⟨z.1.2.1, hz⟩))
  obtain ⟨L, hLbd, hLp⟩ := exists_box_lift f hf n aB bB habB
  have hL₀ (z : Ball E) : L (0, z) = (b z).1.1 := by
    exact (hLbd (⟨(0, z), Or.inl rfl⟩ : BoxBoundary E)).trans
      (boxValue_zero a₀ a₁ S (0, ⟨(0, z), Or.inl rfl⟩) rfl)
  have hL₁ (z : Ball E) : L (1, z) = (b z).1.2 := by
    exact (hLbd (⟨(1, z), Or.inr (Or.inl rfl)⟩ : BoxBoundary E)).trans
      (boxValue_one a₀ a₁ S (0, ⟨(1, z), Or.inr (Or.inl rfl)⟩) rfl)
  have hLside (z : Sphere E) (t : unitInterval) :
      L (t, boundaryInclusion z) = (a z).1 t := by
    let c : BoxBoundary E := ⟨(t, boundaryInclusion z), Or.inr (Or.inr z.2)⟩
    exact (hLbd c).trans (boxValue_side a₀ a₁ S hS₀ hS₁ (0, c) z.2)
  let l : C(Ball E, VerticalPath f) :=
    { toFun := fun z => ⟨⟨fun t => L (t, z), by fun_prop⟩,
        fun t => (hLp (t, z)).trans (hLp (0, z)).symm⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (ContinuousMap.curry
          ⟨fun zt : Ball E × unitInterval => L (zt.2, zt.1), by fun_prop⟩).continuous }
  refine ⟨l, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    apply ContinuousMap.ext
    exact hLside z
  · intro z
    apply Subtype.ext
    exact Prod.ext (hL₀ z) (hL₁ z)

theorem exists_disk_endpoint_lift (hf : IsWeakHomotopyEquivalence f) (n : ℕ)
    (a : C(TopCat.diskBoundary.{w} n, VerticalPath f))
    (b : C(TopCat.disk.{w} n, EndpointData f))
    (hab : ∀ z, endpoints f (a z) = b (TopCat.diskBoundaryInclusion n z)) :
    ∃ l : C(TopCat.disk.{w} n, VerticalPath f),
      (∀ z, l (TopCat.diskBoundaryInclusion n z) = a z) ∧
      (∀ z, endpoints f (l z) = b z) := by
  let e := diskHomeomorph.{w} n
  let d := boundaryHomeomorph.{w} n
  let a' := a.comp ⟨d.symm, d.symm.continuous⟩
  let b' := b.comp ⟨e.symm, e.symm.continuous⟩
  have hab' : ∀ z, endpoints f (a' z) = b' (boundaryInclusion z) := by
    intro z
    change endpoints f (a (d.symm z)) = b (e.symm (boundaryInclusion z))
    rw [diskHomeomorph_symm_boundary]
    exact hab (d.symm z)
  obtain ⟨l, hlbd, hlp⟩ := exists_ball_endpoint_lift f hf n a' b' hab'
  refine ⟨l.comp ⟨e, e.continuous⟩, ?_, ?_⟩
  · intro z
    change l (e (TopCat.diskBoundaryInclusion n z)) = a z
    rw [diskHomeomorph_boundary, hlbd]
    exact congrArg a (d.symm_apply_apply z)
  · intro z
    change endpoints f (l (e z)) = b z
    rw [hlp]
    exact congrArg b (e.symm_apply_apply z)

end VerticalPath

open CategoryTheory
variable {X Y Z : TopCat.{u}}

theorem VerticalPath.hasDiskLifting (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) :
    HasDiskLifting (TopCat.ofHom (VerticalPath.endpoints f)) := by
  intro n
  constructor
  intro a b sq
  have hab : ∀ z, VerticalPath.endpoints f (a z) = b (TopCat.diskBoundaryInclusion n z) :=
    fun z => congrArg (fun h => h z) sq.w
  obtain ⟨l, hlbd, hlp⟩ := VerticalPath.exists_disk_endpoint_lift f hf n a.hom b.hom hab
  apply CommSq.HasLift.mk'
  refine { l := TopCat.ofHom l, fac_left := ?_, fac_right := ?_ }
  · apply TopCat.ext
    exact hlbd
  · apply TopCat.ext
    exact hlp

/-- Any two lifts of a CW map through the mapping-path projection are homotopic. -/
theorem homotopic_CW_lifts (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (c : TopCat.CWComplex Z) (a b : C(Z, MappingPath f))
    (hab : ∀ z, MappingPath.project f (a z) = MappingPath.project f (b z)) : a.Homotopic b := by
  let P := TopCat.of (VerticalPath f)
  let Q := TopCat.of (EndpointData f)
  let p : P ⟶ Q := TopCat.ofHom (VerticalPath.endpoints f)
  let d : C(Z, EndpointData f) := ⟨fun z => ⟨(a z, b z), hab z⟩, by fun_prop⟩
  obtain ⟨l, hl⟩ := exists_lift_CW c p (VerticalPath.hasDiskLifting f hf) (TopCat.ofHom d)
  let l' : C(Z, VerticalPath f) := l.hom
  have he (z : Z) : VerticalPath.endpoints f (l' z) = d z :=
    congrArg (fun h => h z) hl
  refine ⟨⟨⟨fun sz => (l' sz.2).1 sz.1, by fun_prop⟩, ?_, ?_⟩⟩
  · intro z
    exact congrArg (fun q : EndpointData f => q.1.1) (he z)
  · intro z
    exact congrArg (fun q : EndpointData f => q.1.2) (he z)

end Whitehead

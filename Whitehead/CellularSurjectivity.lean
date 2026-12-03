module
public import Whitehead.DiskLifting
public import Whitehead.CellularLifting

/-! # A weak equivalence is surjective on maps out of a CW complex up to homotopy -/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped Topology unitInterval

namespace Whitehead
universe u
variable {X Y Z : TopCat.{u}}

theorem MappingPath.hasDiskLifting (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) :
    HasDiskLifting (TopCat.ofHom (MappingPath.project f)) := by
  intro n
  constructor
  intro a b sq
  have hab : ∀ z, MappingPath.project f (a z) = b (TopCat.diskBoundaryInclusion n z) := by
    intro z
    exact congrArg (fun h => h z) sq.w
  obtain ⟨l, hlbd, hlp⟩ := MappingPath.exists_disk_lift f hf n a.hom b.hom hab
  apply CommSq.HasLift.mk'
  refine { l := TopCat.ofHom l, fac_left := ?_, fac_right := ?_ }
  · apply TopCat.ext
    exact hlbd
  · apply TopCat.ext
    exact hlp

theorem exists_map_lift_up_to_homotopy (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (c : TopCat.CWComplex Z) (a : C(Z, Y)) :
    ∃ b : C(Z, X), (f.comp b).Homotopic a := by
  let E := TopCat.of (MappingPath f)
  let p : E ⟶ Y := TopCat.ofHom (MappingPath.project f)
  obtain ⟨l, hl⟩ := exists_lift_CW c p (MappingPath.hasDiskLifting f hf) (TopCat.ofHom a)
  refine ⟨(MappingPath.retract f).comp l.hom, ?_⟩
  have hp : (MappingPath.project f).comp l.hom = a := by
    exact congrArg (fun h : Z ⟶ Y => h.hom) hl
  have h := (⟨MappingPath.projectionHomotopy f⟩ :
    (f.comp (MappingPath.retract f)).Homotopic (MappingPath.project f))
  have h' := ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl l.hom)
  simpa only [ContinuousMap.comp_assoc, hp] using h'

theorem postcomp_surjective_of_CW (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (c : TopCat.CWComplex Z) :
    Function.Surjective (HomotopyClass.postcomp (Z := Z) f) := by
  intro a
  induction a using Quotient.inductionOn with
  | h a =>
    obtain ⟨b, hb⟩ := exists_map_lift_up_to_homotopy f hf c a
    exact ⟨HomotopyClass.mk b, Quotient.sound hb⟩

/-- This is the right inverse up to homotopy. The left inverse remains a separate requirement. -/
theorem exists_right_homotopy_inverse (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (c : TopCat.CWComplex Y) :
    ∃ g : C(Y, X), (f.comp g).Homotopic (ContinuousMap.id Y) :=
  exists_map_lift_up_to_homotopy f hf c (ContinuousMap.id Y)

end Whitehead

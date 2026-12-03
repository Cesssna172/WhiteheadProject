module
public import Mathlib.Topology.CWComplex.Abstract.Basic
public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Extending disk lifts to genuine relative CW complexes

This uses Mathlib's general closure of left lifting properties under
coproducts, pushouts, and transfinite composition. No topological Whitehead
theorem or external CW-complex development is imported.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace Whitehead
universe u
variable {A B E Y : TopCat.{u}}

def HasDiskLifting (p : E ⟶ Y) : Prop :=
  ∀ n : ℕ, HasLiftingProperty (TopCat.diskBoundaryInclusion n) p

/-- Disk lifting extends over every dimension and the sequential colimit of skeleta. -/
theorem hasLiftingProperty_relativeCW {i : A ⟶ B}
    (c : TopCat.RelativeCWComplex i) (p : E ⟶ Y) (hp : HasDiskLifting p) :
    HasLiftingProperty i p := by
  let I : MorphismProperty TopCat.{u} :=
    MorphismProperty.ofHoms (fun n : ℕ => TopCat.diskBoundaryInclusion.{u} n)
  have hcell (s : c.Cells) : I (TopCat.RelativeCWComplex.basicCell s.j s.i) :=
    MorphismProperty.ofHoms.mk s.j
  let t := c.transfiniteCompositionOfShape' hcell
  have hi : I.rlp.llp i :=
    I.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp ℕ _ t.mem
  apply hi p
  rintro _ _ _ ⟨n⟩
  exact hp n

/-- A CW complex has the left lifting property against a disk-lifting map. -/
theorem hasLiftingProperty_CW (c : TopCat.CWComplex A)
    (p : E ⟶ Y) (hp : HasDiskLifting p) :
    HasLiftingProperty (initial.to A) p :=
  hasLiftingProperty_relativeCW c p hp

/-- In particular, every map from a CW complex lifts through such a map. -/
theorem exists_lift_CW (c : TopCat.CWComplex A)
    (p : E ⟶ Y) (hp : HasDiskLifting p) (f : A ⟶ Y) :
    ∃ g : A ⟶ E, g ≫ p = f := by
  have := hasLiftingProperty_CW c p hp
  have sq : CommSq (initial.to E) (initial.to A) p f := { }
  exact ⟨sq.lift, sq.fac_right⟩

end Whitehead

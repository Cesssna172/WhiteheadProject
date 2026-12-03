module
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy classes and the final algebraic step of Whitehead's theorem

The definitions and proofs in this project are written independently using
Mathlib. No external Whitehead development is imported.
-/

@[expose] public section
noncomputable section
open scoped Topology

namespace Whitehead
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def homotopySetoid (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Setoid C(X, Y) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence

/-- Unbased homotopy classes of actual continuous maps. -/
def HomotopyClass (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Quotient (homotopySetoid X Y)

namespace HomotopyClass

def mk (f : C(X, Y)) : HomotopyClass X Y := Quotient.mk _ f

theorem mk_eq_mk (f g : C(X, Y)) : mk f = mk g ↔ f.Homotopic g :=
  Quotient.eq_iff_equiv

def postcomp (f : C(X, Y)) : HomotopyClass Z X → HomotopyClass Z Y :=
  Quotient.map (fun g => f.comp g) (fun _ _ h => (ContinuousMap.Homotopic.refl f).comp h)

@[simp] theorem postcomp_mk (f : C(X, Y)) (g : C(Z, X)) :
    postcomp f (mk g) = mk (f.comp g) := rfl

def precomp (f : C(X, Y)) : HomotopyClass Y Z → HomotopyClass X Z :=
  Quotient.map (fun g => g.comp f) (fun _ _ h => h.comp (ContinuousMap.Homotopic.refl f))

@[simp] theorem precomp_mk (f : C(X, Y)) (g : C(Y, Z)) :
    precomp f (mk g) = mk (g.comp f) := rfl

end HomotopyClass

/-- A homotopy inverse of the specified map, without changing its forward map. -/
def IsHomotopyEquivalence (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), (g.comp f).Homotopic (ContinuousMap.id X) ∧
    (f.comp g).Homotopic (ContinuousMap.id Y)

/-- The two homotopy-class properties needed to construct a homotopy inverse.
The cellular argument, not this lemma, must establish these properties for a weak equivalence. -/
theorem isHomotopyEquivalence_of_postcomp
    (f : C(X, Y))
    (hs : Function.Surjective (HomotopyClass.postcomp (Z := Y) f))
    (hi : Function.Injective (HomotopyClass.postcomp (Z := X) f)) :
    IsHomotopyEquivalence f := by
  obtain ⟨g, hg⟩ := hs (HomotopyClass.mk (ContinuousMap.id Y))
  induction g using Quotient.inductionOn with
  | h g =>
    have hfg : (f.comp g).Homotopic (ContinuousMap.id Y) :=
      (HomotopyClass.mk_eq_mk _ _).1 hg
    refine ⟨g, ?_, hfg⟩
    apply (HomotopyClass.mk_eq_mk _ _).1
    apply hi
    change HomotopyClass.mk (f.comp (g.comp f)) =
      HomotopyClass.mk (f.comp (ContinuousMap.id X))
    apply (HomotopyClass.mk_eq_mk _ _).2
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp, ContinuousMap.comp_id]
      using hfg.comp (ContinuousMap.Homotopic.refl f)

def homotopyEquivOfIsHomotopyEquivalence (f : C(X, Y))
    (hf : IsHomotopyEquivalence f) : ContinuousMap.HomotopyEquiv X Y where
  toFun := f
  invFun := hf.choose
  left_inv := hf.choose_spec.1
  right_inv := hf.choose_spec.2

@[simp] theorem homotopyEquivOfIsHomotopyEquivalence_toFun (f : C(X, Y))
    (hf : IsHomotopyEquivalence f) :
    (homotopyEquivOfIsHomotopyEquivalence f hf).toFun = f := rfl

end Whitehead

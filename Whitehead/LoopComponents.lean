module
public import Whitehead.HomotopyGroups
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Cubical homotopy classes as components of actual loop spaces -/

@[expose] public section
noncomputable section
open scoped Topology Topology.Homotopy unitInterval

namespace Whitehead
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {N M : Type*} {x : X} {y : Y}

namespace CubeLoop

def pathOfHomotopy {p q : Ω^ N X x}
    (H : p.1.HomotopyRel q.1 (Cube.boundary N)) : Path p q where
  toFun s := ⟨H.toContinuousMap.curry s, fun t ht =>
    (H.eq_fst s ht).trans (p.property t ht)⟩
  continuous_toFun := H.toContinuousMap.curry.continuous.subtype_mk _
  source' := by ext t; exact H.map_zero_left t
  target' := by ext t; exact H.map_one_left t

def homotopyOfPath {p q : Ω^ N X x} (P : Path p q) :
    p.1.HomotopyRel q.1 (Cube.boundary N) where
  toFun st := P st.1 st.2
  continuous_toFun := by fun_prop
  map_zero_left t := congrArg (fun r : Ω^ N X x => r t) P.source
  map_one_left t := congrArg (fun r : Ω^ N X x => r t) P.target
  prop' s t ht := (P s).property t ht |>.trans (p.property t ht).symm

theorem homotopic_iff_joined (p q : Ω^ N X x) : GenLoop.Homotopic p q ↔ Joined p q :=
  ⟨fun ⟨H⟩ => ⟨pathOfHomotopy H⟩, fun ⟨P⟩ => ⟨homotopyOfPath P⟩⟩

@[fun_prop] theorem continuous_map (f : C(X, Y)) (hx : f x = y) :
    Continuous (map (N := N) f hx) :=
  ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _

def mapContinuous (f : C(X, Y)) (hx : f x = y) : C(Ω^ N X x, Ω^ N Y y) :=
  ⟨map f hx, continuous_map f hx⟩

end CubeLoop

def componentCongr (e : X ≃ₜ Y) : ZerothHomotopy X ≃ ZerothHomotopy Y :=
  Quotient.congr e.toEquiv (fun a b => by
    change Joined a b ↔ Joined (e a) (e b)
    constructor
    · intro h
      exact h.map e.continuous
    · intro h
      have h' : Joined (e.symm (e a)) (e.symm (e b)) := h.map e.symm.continuous
      simpa only [Homeomorph.symm_apply_apply] using h')

namespace HomotopyGroup

def componentEquiv : _root_.HomotopyGroup N X x ≃ ZerothHomotopy (Ω^ N X x) :=
  Quotient.congr (Equiv.refl _) (CubeLoop.homotopic_iff_joined)

theorem componentEquiv_map (f : C(X, Y)) (hx : f x = y)
    (a : _root_.HomotopyGroup N X x) :
    componentEquiv (map f hx a) = componentMap (CubeLoop.mapContinuous f hx)
      (componentEquiv a) := by
  refine Quotient.inductionOn a ?_
  intro p
  rfl

/-- Reindexing follows from a homeomorphism of loop spaces, with no change of homotopy groups. -/
def indexEquiv (e : M ≃ N) :
    _root_.HomotopyGroup M X x ≃ _root_.HomotopyGroup N X x :=
  componentEquiv.trans ((componentCongr (GenLoop.congr x e)).trans componentEquiv.symm)

@[simp] theorem indexEquiv_mk (e : M ≃ N) (p : Ω^ M X x) :
    indexEquiv e (⟦p⟧ : _root_.HomotopyGroup M X x) = ⟦GenLoop.congr x e p⟧ := rfl

theorem indexEquiv_map (e : M ≃ N) (f : C(X, Y)) (hx : f x = y)
    (a : _root_.HomotopyGroup M X x) :
    indexEquiv e (map f hx a) = map f hx (indexEquiv e a) := by
  refine Quotient.inductionOn a ?_
  intro p
  rfl

/-- The actual adjunction on cubical loop spaces descends to homotopy groups. -/
def iterateEquiv :
    _root_.HomotopyGroup M (Ω^ N X x) GenLoop.const ≃
      _root_.HomotopyGroup (M ⊕ N) X x :=
  componentEquiv.trans
    ((componentCongr (GenLoop.genLoopGenLoopEquiv x)).trans componentEquiv.symm)

@[simp] theorem iterateEquiv_mk (p : Ω^ M (Ω^ N X x) GenLoop.const) :
    iterateEquiv (⟦p⟧ : _root_.HomotopyGroup M (Ω^ N X x) GenLoop.const) =
      ⟦GenLoop.genLoopGenLoopEquiv x p⟧ := rfl

theorem iterateEquiv_map (f : C(X, Y)) (hx : f x = y)
    (a : _root_.HomotopyGroup M (Ω^ N X x) GenLoop.const) :
    iterateEquiv (map (CubeLoop.mapContinuous f hx) (CubeLoop.map_const f hx) a) =
      map f hx (iterateEquiv a) := by
  refine Quotient.inductionOn a ?_
  intro p
  rfl

end HomotopyGroup
end Whitehead

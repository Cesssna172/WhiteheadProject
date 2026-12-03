module
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-! # Induced maps on cubical homotopy groups -/

@[expose] public section
noncomputable section
open scoped Topology Topology.Homotopy unitInterval

namespace Whitehead
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X} {y : Y} {z : Z} {N : Type*}

namespace CubeLoop

/-- Postcomposition preserves the boundary condition of a generalized loop. -/
def map (f : C(X, Y)) (hx : f x = y) (p : Ω^ N X x) : Ω^ N Y y :=
  ⟨f.comp p.1, fun t ht => (congrArg f (p.property t ht)).trans hx⟩

@[simp] theorem map_apply (f : C(X, Y)) (hx : f x = y) (p : Ω^ N X x) (t) :
    map f hx p t = f (p t) := rfl

theorem map_homotopic (f : C(X, Y)) (hx : f x = y)
    {p q : Ω^ N X x} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (map f hx p) (map f hx q) := by
  obtain ⟨H⟩ := h
  exact ⟨H.compContinuousMap f⟩

theorem map_id (p : Ω^ N X x) : map (ContinuousMap.id X) rfl p = p := by
  apply GenLoop.ext
  intro t
  rfl

theorem map_comp (f : C(X, Y)) (hx : f x = y) (g : C(Y, Z)) (hy : g y = z)
    (p : Ω^ N X x) :
    map g hy (map f hx p) =
      map (g.comp f) (by change g (f x) = z; rw [hx, hy]) p := by
  apply GenLoop.ext
  intro t
  rfl

@[simp] theorem map_const (f : C(X, Y)) (hx : f x = y) :
    map (N := N) f hx GenLoop.const = GenLoop.const := by
  apply GenLoop.ext
  intro t
  exact hx

theorem map_transAt [DecidableEq N] (f : C(X, Y)) (hx : f x = y)
    (i : N) (p q : Ω^ N X x) :
    map f hx (GenLoop.transAt i p q) =
      GenLoop.transAt i (map f hx p) (map f hx q) := by
  apply GenLoop.ext
  intro t
  simp only [map_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- Homotopies through based maps act identically on cubical homotopy classes. -/
theorem map_homotopicRel {f g : C(X, Y)} (hf : f x = y) (hg : g x = y)
    (H : f.HomotopyRel g ({x} : Set X)) (p : Ω^ N X x) :
    GenLoop.Homotopic (map f hf p) (map g hg p) := by
  refine ⟨⟨⟨fun st => H (st.1, p st.2),
    H.continuous.comp (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))⟩,
    ?_, ?_⟩, ?_⟩
  · intro t
    exact H.map_zero_left (p t)
  · intro t
    exact H.map_one_left (p t)
  · intro s t ht
    have hp : p t = x := p.property t ht
    change H (s, p t) = f (p t)
    rw [hp]
    exact H.eq_fst s (Set.mem_singleton x)

end CubeLoop

namespace HomotopyGroup

def map (f : C(X, Y)) (hx : f x = y) :
    _root_.HomotopyGroup N X x → _root_.HomotopyGroup N Y y :=
  Quotient.map (CubeLoop.map f hx) (fun _ _ h => CubeLoop.map_homotopic f hx h)

@[simp] theorem map_mk (f : C(X, Y)) (hx : f x = y) (p : Ω^ N X x) :
    map f hx (⟦p⟧ : _root_.HomotopyGroup N X x) = ⟦CubeLoop.map f hx p⟧ := rfl

theorem map_id (a : _root_.HomotopyGroup N X x) : map (ContinuousMap.id X) rfl a = a := by
  refine Quotient.inductionOn a ?_
  intro p
  exact congrArg Quotient.mk' (CubeLoop.map_id p)

theorem map_comp (f : C(X, Y)) (hx : f x = y) (g : C(Y, Z)) (hy : g y = z)
    (a : _root_.HomotopyGroup N X x) :
    map g hy (map f hx a) = map (g.comp f) (by change g (f x) = z; rw [hx, hy]) a := by
  refine Quotient.inductionOn a ?_
  intro p
  exact congrArg Quotient.mk' (CubeLoop.map_comp f hx g hy p)

theorem map_eq_of_homotopyRel {f g : C(X, Y)} (hf : f x = y) (hg : g x = y)
    (H : f.HomotopyRel g ({x} : Set X)) (a : _root_.HomotopyGroup N X x) :
    map f hf a = map g hg a := by
  refine Quotient.inductionOn a ?_
  intro p
  exact Quotient.sound (CubeLoop.map_homotopicRel hf hg H p)

/-- Positive-degree induced maps are genuine group homomorphisms. -/
def mapHom [DecidableEq N] [Nonempty N] (f : C(X, Y)) (hx : f x = y) :
    _root_.HomotopyGroup N X x →* _root_.HomotopyGroup N Y y where
  toFun := map f hx
  map_one' := by
    rw [_root_.HomotopyGroup.one_def, map_mk, CubeLoop.map_const]
    exact _root_.HomotopyGroup.one_def.symm
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro p q
    simp only [_root_.HomotopyGroup.mul_spec (i := Classical.arbitrary N),
      map_mk, CubeLoop.map_transAt]
    rfl

end HomotopyGroup

/-- The actual map of path components, including spaces with no points. -/
def componentMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map f (fun _ _ h => h.map f.continuous)

@[simp] theorem componentMap_mk (f : C(X, Y)) (x : X) :
    componentMap f (ZerothHomotopy.mk x) = ZerothHomotopy.mk (f x) := rfl

/-- Weak equivalence means bijectivity on components and every positive homotopy group,
at every point of the source. It does not impose nonemptiness. -/
def IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (componentMap f) ∧
    ∀ x : X, ∀ n : ℕ,
      Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) f (x := x) rfl)

end Whitehead

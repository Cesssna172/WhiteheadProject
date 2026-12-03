module
public import Whitehead.LoopComponents
public import Whitehead.MappingFiber

/-! # Path lifting in positive iterated loop spaces -/

@[expose] public section
noncomputable section
open scoped Topology Topology.Homotopy unitInterval

namespace Whitehead
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

namespace CubeLoop

theorem componentMap_bijective (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (x : X) (n : ℕ) :
    Function.Bijective (componentMap (mapContinuous (N := Fin (n + 1)) f (x := x) rfl)) := by
  let eX := HomotopyGroup.componentEquiv (N := Fin (n + 1)) (X := X) (x := x)
  let eY := HomotopyGroup.componentEquiv (N := Fin (n + 1)) (X := Y) (x := f x)
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := eX.surjective a
    obtain ⟨b, rfl⟩ := eX.surjective b
    apply congrArg eX
    apply (hf.2 x n).1
    apply eY.injective
    exact (HomotopyGroup.componentEquiv_map f rfl a).trans
      (hab.trans (HomotopyGroup.componentEquiv_map f rfl b).symm)
  · intro b
    obtain ⟨a, ha⟩ := (hf.2 x n).2 (eY.symm b)
    refine ⟨eX a, ?_⟩
    change componentMap (mapContinuous f rfl) (HomotopyGroup.componentEquiv a) = b
    rw [← HomotopyGroup.componentEquiv_map, ha]
    exact eY.apply_symm_apply b

def loopClassIterateEquiv (x : X) (n : ℕ) :
    Path.Homotopic.Quotient (GenLoop.const : Ω^ (Fin (n + 1)) X x) GenLoop.const ≃
      _root_.HomotopyGroup (Fin ((n + 1) + 1)) X x :=
  (PathClass.loopEquiv GenLoop.const).symm.trans
    (HomotopyGroup.iterateEquiv.trans
      (HomotopyGroup.indexEquiv
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (n + 1))))))

theorem loopClassIterateEquiv_map (f : C(X, Y)) (x : X) (n : ℕ)
    (p : Path.Homotopic.Quotient (GenLoop.const : Ω^ (Fin (n + 1)) X x) GenLoop.const) :
    loopClassIterateEquiv (f x) n (p.map (mapContinuous f rfl)) =
      HomotopyGroup.map f rfl (loopClassIterateEquiv x n p) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem loopMap_surjective (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (x : X) (n : ℕ) :
    Function.Surjective (fun p :
      Path.Homotopic.Quotient (GenLoop.const : Ω^ (Fin (n + 1)) X x) GenLoop.const =>
        p.map (mapContinuous f rfl)) := by
  intro q
  obtain ⟨a, ha⟩ := (hf.2 x (n + 1)).2 (loopClassIterateEquiv (f x) n q)
  refine ⟨(loopClassIterateEquiv x n).symm a, ?_⟩
  apply (loopClassIterateEquiv (f x) n).injective
  change loopClassIterateEquiv (f x) n
    (((loopClassIterateEquiv x n).symm a).map (mapContinuous f rfl)) = _
  rw [loopClassIterateEquiv_map, Equiv.apply_symm_apply, ha]

/-- A path starting at the constant loop lifts up to homotopy with both endpoints fixed. -/
theorem exists_path_lift_from_const (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (x : X) (n : ℕ) (p : Ω^ (Fin (n + 1)) X x)
    (q : Path GenLoop.const (map f rfl p)) :
    ∃ P : Path GenLoop.const p,
      (P.map (mapContinuous f rfl).continuous).Homotopic q :=
  PathClass.exists_path_lift_of (mapContinuous f rfl)
    (componentMap_bijective f hf x n).1 (loopMap_surjective f hf x n) q

end CubeLoop
end Whitehead

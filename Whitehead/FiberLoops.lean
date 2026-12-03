module
public import Whitehead.WeakLoopLifting

/-! # Vanishing of the positive homotopy groups of a canonical homotopy fiber -/

@[expose] public section
noncomputable section
open scoped Topology Topology.Homotopy unitInterval

namespace Whitehead
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

namespace MappingFiber
variable (f : C(X, Y)) (x : X) (N : Type*)

def basePoint : MappingFiber f (f x) := ofPath f x (f x) (Path.refl (f x))

def loopToFiber (p : Ω^ N (MappingFiber f (f x)) (basePoint f x)) :
    MappingFiber (CubeLoop.mapContinuous (N := N) f (x := x) rfl) GenLoop.const := by
  let a : Ω^ N X x := ⟨⟨fun t => (p t).1.1.1, by fun_prop⟩, fun t ht =>
    congrArg (fun z : MappingFiber f (f x) => z.1.1.1) (p.property t ht)⟩
  let γ : Path (CubeLoop.map f rfl a) GenLoop.const :=
    { toFun s := ⟨⟨fun t => (p t).1.1.2 s, by fun_prop⟩, fun t ht => by
        change (p t).1.1.2 s = f x
        exact congrArg (fun z : MappingFiber f (f x) => z.1.1.2 s)
          (p.property t ht)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply ContinuousMap.continuous_of_continuous_uncurry
        change Continuous (fun st : unitInterval × (N → unitInterval) => (p st.2).1.1.2 st.1)
        fun_prop
      source' := by apply GenLoop.ext; intro t; exact (p t).1.2
      target' := by apply GenLoop.ext; intro t; exact (p t).2 }
  exact ofPath (CubeLoop.mapContinuous f rfl) a GenLoop.const γ

/-- Uncurrying a point of the homotopy fiber in a loop space gives a loop in the fiber. -/
def fiberToLoop :
    C(MappingFiber (CubeLoop.mapContinuous (N := N) f (x := x) rfl) GenLoop.const,
      Ω^ N (MappingFiber f (f x)) (basePoint f x)) where
  toFun q :=
    ⟨⟨fun t =>
      ⟨⟨(q.1.1.1 t, ⟨fun s => q.1.1.2 s t, by fun_prop⟩),
        congrArg (fun z : Ω^ N Y (f x) => z t) q.1.2⟩,
        congrArg (fun z : Ω^ N Y (f x) => z t) q.2⟩, by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      refine q.1.1.1.1.continuous.prodMk ?_
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun ts : (N → unitInterval) × unitInterval => q.1.1.2 ts.2 ts.1)
      fun_prop⟩, by
      intro t ht
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact q.1.1.1.property t ht
      · ext s
        exact (q.1.1.2 s).property t ht⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · change Continuous (fun qt :
        MappingFiber (CubeLoop.mapContinuous (N := N) f (x := x) rfl) GenLoop.const ×
          (N → unitInterval) => qt.1.1.1.1 qt.2)
      fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun qts :
        (MappingFiber (CubeLoop.mapContinuous (N := N) f (x := x) rfl) GenLoop.const ×
          (N → unitInterval)) × unitInterval => qts.1.1.1.1.2 qts.2 qts.1.2)
      fun_prop

@[simp] theorem fiberToLoop_loopToFiber
    (p : Ω^ N (MappingFiber f (f x)) (basePoint f x)) :
    fiberToLoop f x N (loopToFiber f x N p) = p := by
  apply GenLoop.ext
  intro t
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · ext s
    rfl

@[simp] theorem fiberToLoop_basePoint :
    fiberToLoop f x N (basePoint (CubeLoop.mapContinuous f rfl) GenLoop.const) =
      GenLoop.const := by
  apply GenLoop.ext
  intro t
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · ext s
    rfl

/-- The weak equivalence hypotheses, rather than a separate lifting assumption, give
a based nullhomotopy of every positive-dimensional loop in this fiber. -/
theorem nullhomotopic_loop (hf : IsWeakHomotopyEquivalence f) (n : ℕ)
    (p : Ω^ (Fin (n + 1)) (MappingFiber f (f x)) (basePoint f x)) :
    GenLoop.Homotopic p GenLoop.const := by
  let g := CubeLoop.mapContinuous (N := Fin (n + 1)) f (x := x) rfl
  let a := basePoint g GenLoop.const
  let b := loopToFiber f x (Fin (n + 1)) p
  have hj : Joined a b := joined_of_endpoint_path_lifting g a b (fun q =>
    CubeLoop.exists_path_lift_from_const f hf x n b.1.1.1 q)
  have hmap := hj.map (fiberToLoop f x (Fin (n + 1))).continuous
  have hj' : Joined GenLoop.const p := by
    simpa only [a, b, g, fiberToLoop_basePoint, fiberToLoop_loopToFiber] using hmap
  exact (CubeLoop.homotopic_iff_joined p GenLoop.const).2 hj'.symm

theorem homotopyGroup_eq_one (hf : IsWeakHomotopyEquivalence f) (n : ℕ)
    (a : _root_.HomotopyGroup (Fin (n + 1)) (MappingFiber f (f x)) (basePoint f x)) :
    a = 1 := by
  refine Quotient.inductionOn a ?_
  intro p
  exact Quotient.sound (nullhomotopic_loop f x hf n p)

theorem subsingleton_homotopyGroup (hf : IsWeakHomotopyEquivalence f) (n : ℕ) :
    Subsingleton (_root_.HomotopyGroup (Fin (n + 1))
      (MappingFiber f (f x)) (basePoint f x)) :=
  ⟨fun a b => (homotopyGroup_eq_one f x hf n a).trans
    (homotopyGroup_eq_one f x hf n b).symm⟩

end MappingFiber
end Whitehead

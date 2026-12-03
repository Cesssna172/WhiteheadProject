module
public import Whitehead.HomotopyGroups

/-! # A weak equivalence induces bijections on path classes with fixed endpoints -/

@[expose] public section
noncomputable section
open scoped Topology Topology.Homotopy unitInterval

namespace Whitehead
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

namespace PathClass
open Path.Homotopic.Quotient

/-- The usual cubical first homotopy group, expressed as path classes. -/
def loopEquiv (x : X) :
    _root_.HomotopyGroup (Fin 1) X x ≃ Path.Homotopic.Quotient x x :=
  (_root_.HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).trans
    CategoryTheory.End.homEquiv

theorem loopEquiv_map (f : C(X, Y)) (x : X)
    (a : _root_.HomotopyGroup (Fin 1) X x) :
    loopEquiv (f x) (HomotopyGroup.map f rfl a) = (loopEquiv x a).map f := by
  refine Quotient.inductionOn a ?_
  intro p
  rfl

@[simp] theorem map_refl (f : C(X, Y)) (x : X) : (refl x).map f = refl (f x) := rfl

theorem map_trans (f : C(X, Y)) {x₀ x₁ x₂ : X}
    (p : Path.Homotopic.Quotient x₀ x₁) (q : Path.Homotopic.Quotient x₁ x₂) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)

theorem map_symm (f : C(X, Y)) {x₀ x₁ : X}
    (p : Path.Homotopic.Quotient x₀ x₁) : (p.symm).map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem loopMap_bijective (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) (x : X) :
    Function.Bijective (fun p : Path.Homotopic.Quotient x x => p.map f) := by
  constructor
  · intro p q hpq
    obtain ⟨a, rfl⟩ := (loopEquiv x).surjective p
    obtain ⟨b, rfl⟩ := (loopEquiv x).surjective q
    apply congrArg (loopEquiv x)
    apply (hf.2 x 0).1
    apply (loopEquiv (f x)).injective
    exact (loopEquiv_map f x a).trans (hpq.trans (loopEquiv_map f x b).symm)
  · intro q
    obtain ⟨a, ha⟩ := (hf.2 x 0).2 ((loopEquiv (f x)).symm q)
    refine ⟨loopEquiv x a, ?_⟩
    change (loopEquiv x a).map f = q
    rw [← loopEquiv_map, ha, Equiv.apply_symm_apply]

theorem joined_of_image_joined (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    {x₀ x₁ : X} (h : Joined (f x₀) (f x₁)) : Joined x₀ x₁ := by
  apply Quotient.exact (s := pathSetoid X)
  apply hf.1.1
  exact Quotient.sound h

/-- Path lifting up to homotopy uses injectivity on components and surjectivity on loops
only at the first endpoint. -/
theorem map_surjective_of (f : C(X, Y)) (x₀ x₁ : X)
    (hc : Function.Injective (componentMap f))
    (hl₀ : Function.Surjective (fun p : Path.Homotopic.Quotient x₀ x₀ => p.map f)) :
    Function.Surjective (fun p : Path.Homotopic.Quotient x₀ x₁ => p.map f) := by
  intro q
  obtain ⟨q₀, rfl⟩ := mk_surjective q
  have hj : Joined x₀ x₁ := Quotient.exact (s := pathSetoid X)
    (hc (ZerothHomotopy.sound q₀))
  obtain ⟨p₀⟩ := hj
  let p := mk p₀
  let q := mk q₀
  obtain ⟨l, hl⟩ := hl₀ (q.trans (p.map f).symm)
  refine ⟨l.trans p, ?_⟩
  change (l.trans p).map f = q
  change l.map f = q.trans (p.map f).symm at hl
  rw [map_trans, hl, trans_assoc, symm_trans, trans_refl]

/-- Fullness of the induced fundamental groupoid functor, proved from π₀ and π₁. -/
theorem map_surjective (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) (x₀ x₁ : X) :
    Function.Surjective (fun p : Path.Homotopic.Quotient x₀ x₁ => p.map f) :=
  map_surjective_of f x₀ x₁ hf.1.1 (loopMap_bijective f hf x₀).2

/-- Faithfulness follows from injectivity on the loop group at the first endpoint. -/
theorem map_injective (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) (x₀ x₁ : X) :
    Function.Injective (fun p : Path.Homotopic.Quotient x₀ x₁ => p.map f) := by
  intro p q hpq
  have hl : p.trans q.symm = refl x₀ := by
    apply (loopMap_bijective f hf x₀).1
    change (p.trans q.symm).map f = (refl x₀).map f
    change p.map f = q.map f at hpq
    rw [map_trans, map_symm, hpq, trans_symm, map_refl]
  calc
    p = (p.trans q.symm).trans q := by rw [trans_assoc, symm_trans, trans_refl]
    _ = q := by rw [hl, refl_trans]

theorem map_bijective (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) (x₀ x₁ : X) :
    Function.Bijective (fun p : Path.Homotopic.Quotient x₀ x₁ => p.map f) :=
  ⟨map_injective f hf x₀ x₁, map_surjective f hf x₀ x₁⟩

/-- A specified path between image points lifts up to homotopy relative to both endpoints. -/
theorem exists_path_lift_of (f : C(X, Y))
    {x₀ x₁ : X} (hc : Function.Injective (componentMap f))
    (hl : Function.Surjective (fun p : Path.Homotopic.Quotient x₀ x₀ => p.map f))
    (q : Path (f x₀) (f x₁)) :
    ∃ p : Path x₀ x₁, (p.map f.continuous).Homotopic q := by
  obtain ⟨p, hp⟩ := map_surjective_of f x₀ x₁ hc hl (mk q)
  obtain ⟨p₀, rfl⟩ := mk_surjective p
  exact ⟨p₀, (Path.Homotopic.Quotient.eq).1 hp⟩

theorem exists_path_lift (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    {x₀ x₁ : X} (q : Path (f x₀) (f x₁)) :
    ∃ p : Path x₀ x₁, (p.map f.continuous).Homotopic q := by
  obtain ⟨p, hp⟩ := map_surjective f hf x₀ x₁ (mk q)
  obtain ⟨p₀, rfl⟩ := mk_surjective p
  exact ⟨p₀, (Path.Homotopic.Quotient.eq).1 hp⟩

theorem homotopic_of_image_homotopic (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    {x₀ x₁ : X} {p q : Path x₀ x₁}
    (h : (p.map f.continuous).Homotopic (q.map f.continuous)) : p.Homotopic q := by
  apply (Path.Homotopic.Quotient.eq).1
  apply map_injective f hf x₀ x₁
  exact (Path.Homotopic.Quotient.eq).2 h

end PathClass
end Whitehead

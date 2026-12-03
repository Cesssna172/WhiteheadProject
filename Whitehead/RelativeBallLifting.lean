module
public import Whitehead.BoxExtension
public import Whitehead.MappingPath

/-! # Relative homotopy lifting for the mapping-path projection on a ball -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead.MappingPath
open CellCylinder
variable {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (f : C(X, Y))

/-- Both the initial lift and the entire boundary lift are retained exactly. -/
theorem exists_relative_ball_homotopy_lift
    (a : C(Ball V, MappingPath f)) (H : C(unitInterval × Ball V, Y))
    (A : C(unitInterval × Sphere V, MappingPath f))
    (hH₀ : ∀ z, H (0, z) = project f (a z))
    (hA₀ : ∀ b, A (0, b) = a (boundaryInclusion b))
    (hAp : ∀ s b, project f (A (s, b)) = H (s, boundaryInclusion b)) :
    ∃ L : C(unitInterval × Ball V, MappingPath f),
      (∀ z, L (0, z) = a z) ∧
      (∀ s b, L (s, boundaryInclusion b) = A (s, b)) ∧
      (∀ s z, project f (L (s, z)) = H (s, z)) := by
  let aX := (retract f).comp a
  let AX := (retract f).comp A
  have hAX₀ : ∀ b, AX (0, b) = aX (boundaryInclusion b) :=
    fun b => congrArg (retract f) (hA₀ b)
  obtain ⟨K, hK₀, hKbd⟩ := exists_homotopy_extension aX AX hAX₀
  let F₀ := f.comp K
  let S : C((unitInterval × Sphere V) × unitInterval, Y) :=
    ⟨fun p => (A p.1).1.2 p.2, by fun_prop⟩
  have hS₀ : ∀ s b, S ((s, b), 0) = F₀ (s, boundaryInclusion b) := by
    intro s b
    change (A (s, b)).1.2 0 = f (K (s, boundaryInclusion b))
    rw [hKbd]
    exact (A (s, b)).2
  have hS₁ : ∀ s b, S ((s, b), 1) = H (s, boundaryInclusion b) := hAp
  let B : C(unitInterval × BoxBoundary V, Y) :=
    ⟨boxValue F₀ H S, continuous_boxValue F₀ H S hS₀ hS₁⟩
  let γ : C(unitInterval × Ball V, Y) := ⟨fun tz => (a tz.2).1.2 tz.1, by fun_prop⟩
  have hB₀ : ∀ b, B (0, b) = γ b.1 := by
    intro b
    rcases b.2 with ht | ht | hb
    · change boxValue F₀ H S (0, b) = (a b.1.2).1.2 b.1.1
      rw [boxValue_zero F₀ H S (0, b) ht, ht]
      change f (K (0, b.1.2)) = (a b.1.2).1.2 0
      rw [hK₀]
      exact (a b.1.2).2.symm
    · change boxValue F₀ H S (0, b) = (a b.1.2).1.2 b.1.1
      rw [boxValue_one F₀ H S (0, b) ht, ht]
      exact hH₀ b.1.2
    · change boxValue F₀ H S (0, b) = (a b.1.2).1.2 b.1.1
      rw [boxValue_side F₀ H S hS₀ hS₁ (0, b) hb]
      change (A (0, ⟨b.1.2.1, hb⟩)).1.2 b.1.1 = (a b.1.2).1.2 b.1.1
      rw [hA₀]
      rfl
  obtain ⟨Γ, hΓ₀, hΓbd⟩ := exists_box_homotopy_extension γ B hB₀
  have hΓstart (s : unitInterval) (z : Ball V) : Γ (s, (0, z)) = f (K (s, z)) := by
    have h := hΓbd s (⟨(0, z), Or.inl rfl⟩ : BoxBoundary V)
    exact h.trans (boxValue_zero F₀ H S (s, ⟨(0, z), Or.inl rfl⟩) rfl)
  have hΓend (s : unitInterval) (z : Ball V) : Γ (s, (1, z)) = H (s, z) := by
    have h := hΓbd s (⟨(1, z), Or.inr (Or.inl rfl)⟩ : BoxBoundary V)
    exact h.trans (boxValue_one F₀ H S (s, ⟨(1, z), Or.inr (Or.inl rfl)⟩) rfl)
  have hΓside (s : unitInterval) (b : Sphere V) (t : unitInterval) :
      Γ (s, (t, boundaryInclusion b)) = (A (s, b)).1.2 t := by
    let c : BoxBoundary V := ⟨(t, boundaryInclusion b), Or.inr (Or.inr b.2)⟩
    exact (hΓbd s c).trans (boxValue_side F₀ H S hS₀ hS₁ (s, c) b.2)
  let L : C(unitInterval × Ball V, MappingPath f) :=
    { toFun := fun sz => ⟨(K sz, ⟨fun t => Γ (sz.1, (t, sz.2)), by fun_prop⟩),
        hΓstart sz.1 sz.2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        refine K.continuous.prodMk ?_
        exact (ContinuousMap.curry
          ⟨fun p : (unitInterval × Ball V) × unitInterval => Γ (p.1.1, (p.2, p.1.2)),
            by fun_prop⟩).continuous }
  refine ⟨L, ?_, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    apply Prod.ext
    · exact hK₀ z
    · ext t
      exact hΓ₀ (t, z)
  · intro s b
    apply Subtype.ext
    apply Prod.ext
    · exact hKbd s b
    · ext t
      exact hΓside s b t
  · exact hΓend

end Whitehead.MappingPath

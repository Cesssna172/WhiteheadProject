module
public import Whitehead.CellExtension

/-! # The boundary of an interval times a normed ball -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead.CellCylinder
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]

abbrev BoxBoundary (V : Type*) [NormedAddCommGroup V] :=
  {p : unitInterval × Ball V // p.1 = 0 ∨ p.1 = 1 ∨ ‖p.2.1‖ = 1}

theorem affine_interval_abs_le (s : unitInterval) : |2 * (s : ℝ) - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [s.2.1, s.2.2]

def boxBallHomeomorph : (unitInterval × Ball V) ≃ₜ Ball (ℝ × V) where
  toFun p := ⟨(2 * (p.1 : ℝ) - 1, p.2.1), by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨affine_interval_abs_le p.1, p.2.2⟩⟩
  invFun z := by
    have h₁ : |z.1.1| ≤ 1 := (le_max_left _ ‖z.1.2‖).trans z.2
    have h₂ : ‖z.1.2‖ ≤ 1 := (le_max_right ‖z.1.1‖ _).trans z.2
    have hb := abs_le.mp h₁
    exact (⟨(z.1.1 + 1) / 2, by constructor <;> linarith [hb.1, hb.2]⟩, ⟨z.1.2, h₂⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp
      ring
    · rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      change Continuous (fun z : Ball (ℝ × V) => (z.1.1 + 1) / 2)
      fun_prop
    · apply Continuous.subtype_mk
      exact continuous_snd.comp continuous_subtype_val

theorem box_norm_eq_one_iff (p : unitInterval × Ball V) :
    ‖(boxBallHomeomorph p).1‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1 ∨ ‖p.2.1‖ = 1 := by
  change max |2 * (p.1 : ℝ) - 1| ‖p.2.1‖ = 1 ↔ _
  constructor
  · intro hm
    by_cases hz : ‖p.2.1‖ = 1
    · exact Or.inr (Or.inr hz)
    · have ha : |2 * (p.1 : ℝ) - 1| = 1 := by
        rcases le_total |2 * (p.1 : ℝ) - 1| ‖p.2.1‖ with h | h
        · rw [max_eq_right h] at hm
          exact (hz hm).elim
        · rwa [max_eq_left h] at hm
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 ha with h | h
      · exact Or.inr (Or.inl (Subtype.ext (by change (p.1 : ℝ) = 1; linarith)))
      · exact Or.inl (Subtype.ext (by change (p.1 : ℝ) = 0; linarith))
  · rintro (h | h | h)
    · rw [h]
      change max |2 * (0 : ℝ) - 1| ‖p.2.1‖ = 1
      convert (max_eq_left p.2.2) using 1 <;> norm_num
    · rw [h]
      change max |2 * (1 : ℝ) - 1| ‖p.2.1‖ = 1
      convert (max_eq_left p.2.2) using 1 <;> norm_num
    · rw [h]
      exact max_eq_right (affine_interval_abs_le p.1)

def boxBoundaryHomeomorph : BoxBoundary V ≃ₜ Sphere (ℝ × V) where
  toFun b := ⟨(boxBallHomeomorph b.1).1, (box_norm_eq_one_iff b.1).2 b.2⟩
  invFun b := ⟨boxBallHomeomorph.symm ⟨b.1, b.2.le⟩, by
    apply (box_norm_eq_one_iff _).1
    rw [Homeomorph.apply_symm_apply]
    exact b.2⟩
  left_inv b := by apply Subtype.ext; exact boxBallHomeomorph.symm_apply_apply b.1
  right_inv b := by
    apply Subtype.ext
    change (boxBallHomeomorph (boxBallHomeomorph.symm ⟨b.1, b.2.le⟩)).1 = b.1
    exact congrArg (fun z : Ball (ℝ × V) => z.1)
      (boxBallHomeomorph.apply_symm_apply ⟨b.1, b.2.le⟩)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def boxValue (a₀ a₁ : C(unitInterval × Ball V, Y))
    (S : C((unitInterval × Sphere V) × unitInterval, Y))
    (p : unitInterval × BoxBoundary V) : Y :=
  if h₀ : p.2.1.1 = 0 then a₀ (p.1, p.2.1.2)
  else if h₁ : p.2.1.1 = 1 then a₁ (p.1, p.2.1.2)
  else S ((p.1, ⟨p.2.1.2.1, (p.2.2.resolve_left h₀).resolve_left h₁⟩), p.2.1.1)

omit [NormedSpace ℝ V] in
theorem boxValue_zero (a₀ a₁ : C(unitInterval × Ball V, Y))
    (S : C((unitInterval × Sphere V) × unitInterval, Y))
    (p : unitInterval × BoxBoundary V) (hp : p.2.1.1 = 0) :
    boxValue a₀ a₁ S p = a₀ (p.1, p.2.1.2) := by
  simp only [boxValue, dite_eq_left hp]

omit [NormedSpace ℝ V] in
theorem boxValue_one (a₀ a₁ : C(unitInterval × Ball V, Y))
    (S : C((unitInterval × Sphere V) × unitInterval, Y))
    (p : unitInterval × BoxBoundary V) (hp : p.2.1.1 = 1) :
    boxValue a₀ a₁ S p = a₁ (p.1, p.2.1.2) := by
  have h₀ : p.2.1.1 ≠ 0 := by rw [hp]; exact one_ne_zero
  simp only [boxValue, dite_eq_right h₀, dite_eq_left hp]

theorem boxValue_side (a₀ a₁ : C(unitInterval × Ball V, Y))
    (S : C((unitInterval × Sphere V) × unitInterval, Y))
    (h₀ : ∀ s b, S ((s, b), 0) = a₀ (s, boundaryInclusion b))
    (h₁ : ∀ s b, S ((s, b), 1) = a₁ (s, boundaryInclusion b))
    (p : unitInterval × BoxBoundary V) (hp : ‖p.2.1.2.1‖ = 1) :
    boxValue a₀ a₁ S p = S ((p.1, ⟨p.2.1.2.1, hp⟩), p.2.1.1) := by
  by_cases ht₀ : p.2.1.1 = 0
  · rw [boxValue_zero a₀ a₁ S p ht₀, ht₀]
    exact (h₀ p.1 ⟨p.2.1.2.1, hp⟩).symm
  · by_cases ht₁ : p.2.1.1 = 1
    · rw [boxValue_one a₀ a₁ S p ht₁, ht₁]
      exact (h₁ p.1 ⟨p.2.1.2.1, hp⟩).symm
    · simp only [boxValue, dite_eq_right ht₀, dite_eq_right ht₁]

theorem continuous_boxValue (a₀ a₁ : C(unitInterval × Ball V, Y))
    (S : C((unitInterval × Sphere V) × unitInterval, Y))
    (h₀ : ∀ s b, S ((s, b), 0) = a₀ (s, boundaryInclusion b))
    (h₁ : ∀ s b, S ((s, b), 1) = a₁ (s, boundaryInclusion b)) :
    Continuous (boxValue a₀ a₁ S) := by
  let T₀ : Set (unitInterval × BoxBoundary V) := {p | p.2.1.1 = 0}
  let T₁ : Set (unitInterval × BoxBoundary V) := {p | p.2.1.1 = 1}
  let B : Set (unitInterval × BoxBoundary V) := {p | ‖p.2.1.2.1‖ = 1}
  have hc₀ : IsClosed T₀ := isClosed_eq (by fun_prop) continuous_const
  have hc₁ : IsClosed T₁ := isClosed_eq (by fun_prop) continuous_const
  have hcB : IsClosed B := isClosed_eq (by fun_prop) continuous_const
  have hf₀ : ContinuousOn (boxValue a₀ a₁ S) T₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun p : T₀ => a₀ (p.1.1, p.1.2.1.2)) := by fun_prop
    exact h.congr (fun p => (boxValue_zero a₀ a₁ S p.1 p.2).symm)
  have hf₁ : ContinuousOn (boxValue a₀ a₁ S) T₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun p : T₁ => a₁ (p.1.1, p.1.2.1.2)) := by fun_prop
    exact h.congr (fun p => (boxValue_one a₀ a₁ S p.1 p.2).symm)
  have hfB : ContinuousOn (boxValue a₀ a₁ S) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun p : B =>
      S ((p.1.1, ⟨p.1.2.1.2.1, p.2⟩), p.1.2.1.1)) := by fun_prop
    exact h.congr (fun p => (boxValue_side a₀ a₁ S h₀ h₁ p.1 p.2).symm)
  have hcover : (T₀ ∪ T₁) ∪ B = Set.univ := by
    ext p
    simp only [Set.mem_union, T₀, T₁, B, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact p.2.2.elim (fun h => Or.inl (Or.inl h))
      (fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  rw [← continuousOn_univ, ← hcover]
  exact (hf₀.union_of_isClosed hf₁ hc₀ hc₁).union_of_isClosed hfB (hc₀.union hc₁) hcB

end Whitehead.CellCylinder

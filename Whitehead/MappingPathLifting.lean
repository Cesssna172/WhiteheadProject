module
public import Whitehead.MappingPath
public import Mathlib.Tactic.Linarith

/-!
# Explicit homotopy lifting for the mapping-path projection

The initial path is retained on a subinterval of length `1 / (1 + s)`.
The remaining subinterval follows the prescribed homotopy up to time `s`.
At `s = 0` this is exactly the original path, without a reparametrization.
-/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead
namespace Interval

def clamp (r : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one r

@[simp] theorem clamp_coe (s : unitInterval) : clamp (s : ℝ) = s :=
  Set.projIcc_of_mem zero_le_one s.2

@[simp] theorem clamp_zero : clamp 0 = 0 := clamp_coe 0
@[simp] theorem clamp_one : clamp 1 = 1 := clamp_coe 1

@[fun_prop] theorem continuous_clamp : Continuous clamp :=
  (continuous_projIcc : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one))

end Interval

universe u v w
variable {X : Type u} {Y : Type v} {A : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
variable {f : C(X, Y)}

namespace MappingPath
open Whitehead.Interval

def continuationValue (a : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (st : unitInterval × A) (t : unitInterval) : Y :=
  if (1 + (st.1 : ℝ)) * (t : ℝ) ≤ 1 then
    (a st.2).1.2 (clamp ((1 + (st.1 : ℝ)) * (t : ℝ)))
  else H (clamp ((1 + (st.1 : ℝ)) * (t : ℝ) - 1), st.2)

theorem continuous_continuationValue (a : C(A, MappingPath f))
    (H : C(unitInterval × A, Y)) (h₀ : ∀ z, H (0, z) = project f (a z)) :
    Continuous (fun p : (unitInterval × A) × unitInterval => continuationValue a H p.1 p.2) := by
  unfold continuationValue
  apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
  intro p hp
  rw [hp, sub_self, clamp_one, clamp_zero]
  exact (h₀ p.1.2).symm

theorem continuationValue_initial (a : C(A, MappingPath f))
    (H : C(unitInterval × A, Y)) (z : A) (t : unitInterval) :
    continuationValue a H (0, z) t = (a z).1.2 t := by
  have ht : (t : ℝ) ≤ 1 := t.2.2
  simp [continuationValue, ht]

theorem continuationValue_start (a : C(A, MappingPath f))
    (H : C(unitInterval × A, Y)) (st : unitInterval × A) :
    continuationValue a H st 0 = f (a st.2).1.1 := by
  simpa [continuationValue] using (a st.2).2

theorem continuationValue_end (a : C(A, MappingPath f))
    (H : C(unitInterval × A, Y)) (h₀ : ∀ z, H (0, z) = project f (a z))
    (s : unitInterval) (z : A) : continuationValue a H (s, z) 1 = H (s, z) := by
  by_cases hs : s = 0
  · subst s
    rw [continuationValue_initial]
    exact (h₀ z).symm
  · have hsne : (s : ℝ) ≠ 0 := by
      intro heq
      exact hs (Subtype.ext heq)
    have hsnonneg := s.2.1
    have hgt : ¬ 1 + (s : ℝ) ≤ 1 := by
      intro hle
      apply hsne
      linarith
    simp [continuationValue, hgt]

/-- A lift for an arbitrary parameter space, with the exact prescribed initial map. -/
def liftHomotopy (a : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (h₀ : ∀ z, H (0, z) = project f (a z)) : C(unitInterval × A, MappingPath f) where
  toFun st := ⟨((a st.2).1.1,
    ⟨continuationValue a H st, (continuous_continuationValue a H h₀).comp
      (continuous_const.prodMk continuous_id)⟩), continuationValue_start a H st⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (continuous_fst.comp (continuous_subtype_val.comp
      (a.continuous.comp continuous_snd))).prodMk ?_
    exact (ContinuousMap.curry
      ⟨fun p : (unitInterval × A) × unitInterval => continuationValue a H p.1 p.2,
        continuous_continuationValue a H h₀⟩).continuous

@[simp] theorem liftHomotopy_initial (a : C(A, MappingPath f))
    (H : C(unitInterval × A, Y)) (h₀ : ∀ z, H (0, z) = project f (a z)) (z : A) :
    liftHomotopy a H h₀ (0, z) = a z := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · ext t
    exact continuationValue_initial a H z t

@[simp] theorem liftHomotopy_projects (a : C(A, MappingPath f))
    (H : C(unitInterval × A, Y)) (h₀ : ∀ z, H (0, z) = project f (a z))
    (st : unitInterval × A) : project f (liftHomotopy a H h₀ st) = H st :=
  continuationValue_end a H h₀ st.1 st.2

theorem exists_homotopy_lift (a : C(A, MappingPath f))
    (H : C(unitInterval × A, Y)) (h₀ : ∀ z, H (0, z) = project f (a z)) :
    ∃ L : C(unitInterval × A, MappingPath f),
      (∀ z, L (0, z) = a z) ∧ (∀ st, project f (L st) = H st) :=
  ⟨liftHomotopy a H h₀, liftHomotopy_initial a H h₀, liftHomotopy_projects a H h₀⟩

end MappingPath
end Whitehead

module
public import Whitehead.HomotopyClasses

/-!
# Mapping-path factorization

The mapping-path space of `f` consists of a point `a : X` and a path starting
at `f a`. Its endpoint projects to `Y`. Truncation of paths explicitly deforms
this space onto the copy of `X` given by constant paths.
-/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead

namespace Interval
def scale (s t : unitInterval) : unitInterval :=
  ⟨(s : ℝ) * (t : ℝ), unitInterval.mul_mem s.2 t.2⟩

@[fun_prop] theorem continuous_scale :
    Continuous (fun p : unitInterval × unitInterval => scale p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

@[simp] theorem scale_zero (t : unitInterval) : scale 0 t = 0 := by
  apply Subtype.ext
  simp [scale]

@[simp] theorem scale_one (t : unitInterval) : scale 1 t = t := by
  apply Subtype.ext
  simp [scale]

@[simp] theorem scale_zero_right (s : unitInterval) : scale s 0 = 0 := by
  apply Subtype.ext
  simp [scale]

end Interval

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

abbrev MappingPath (f : C(X, Y)) :=
  {p : X × C(unitInterval, Y) // p.2 0 = f p.1}

namespace MappingPath
open Whitehead.Interval
variable (f : C(X, Y))

def inclusion : C(X, MappingPath f) where
  toFun a := ⟨(a, ContinuousMap.const _ (f a)), rfl⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk
      (ContinuousMap.curry ⟨fun p : X × unitInterval => f p.1, by fun_prop⟩).continuous

def retract : C(MappingPath f, X) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

def project : C(MappingPath f, Y) :=
  ⟨fun p => p.1.2 1, by fun_prop⟩

@[simp] theorem retract_include : (retract f).comp (inclusion f) = ContinuousMap.id X := by
  ext a
  rfl

@[simp] theorem project_include : (project f).comp (inclusion f) = f := by
  ext a
  rfl

def truncate (s : unitInterval) (p : MappingPath f) : MappingPath f :=
  ⟨(p.1.1, ⟨fun t => p.1.2 (scale s t), by
      exact p.1.2.continuous.comp
        (continuous_scale.comp (continuous_const.prodMk continuous_id))⟩), by
    change p.1.2 (scale s 0) = f p.1.1
    rw [scale_zero_right]
    exact p.2⟩

@[fun_prop] theorem continuous_truncate :
    Continuous (fun p : unitInterval × MappingPath f => truncate f p.1 p.2) := by
  apply Continuous.subtype_mk
  refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
  exact (ContinuousMap.curry
    ⟨fun p : (unitInterval × MappingPath f) × unitInterval =>
      p.1.2.1.2 (scale p.1.1 p.2), by fun_prop⟩).continuous

@[simp] theorem truncate_zero (p : MappingPath f) :
    truncate f 0 p = inclusion f (retract f p) := by
  apply Subtype.ext
  change (p.1.1, (truncate f 0 p).1.2) =
    (p.1.1, ContinuousMap.const unitInterval (f p.1.1))
  apply Prod.ext
  · rfl
  · ext t
    change p.1.2 (scale 0 t) = f p.1.1
    simpa only [scale_zero] using p.2

@[simp] theorem truncate_one (p : MappingPath f) : truncate f 1 p = p := by
  apply Subtype.ext
  change (p.1.1, (truncate f 1 p).1.2) = (p.1.1, p.1.2)
  apply Prod.ext
  · rfl
  · ext t
    change p.1.2 (scale 1 t) = p.1.2 t
    rw [scale_one]

@[simp] theorem truncate_include (s : unitInterval) (a : X) :
    truncate f s (inclusion f a) = inclusion f a := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · ext t
    rfl

/-- A specified strong deformation of the mapping-path space onto the domain. -/
def deformation :
    ((inclusion f).comp (retract f)).Homotopy (ContinuousMap.id (MappingPath f)) where
  toFun p := truncate f p.1 p.2
  continuous_toFun := continuous_truncate f
  map_zero_left := truncate_zero f
  map_one_left := truncate_one f

def domainEquiv : ContinuousMap.HomotopyEquiv X (MappingPath f) where
  toFun := inclusion f
  invFun := retract f
  left_inv := by rw [retract_include]
  right_inv := ⟨deformation f⟩

/-- Evaluation along the path witnesses `f ∘ retract ≃ project`. -/
def projectionHomotopy : (f.comp (retract f)).Homotopy (project f) where
  toFun p := p.2.1.2 p.1
  continuous_toFun := by fun_prop
  map_zero_left p := p.2
  map_one_left _ := rfl

end MappingPath
end Whitehead

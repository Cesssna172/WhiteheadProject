module
public import Whitehead.OpenCollapse
public import Whitehead.HomotopyGroups
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # The quotient of a finite cube by its boundary is a genuine Euclidean sphere -/

@[expose] public section
noncomputable section
open Set Topology
open scoped unitInterval OnePoint

namespace Whitehead.CubeSphere

abbrev openInterval := {t : unitInterval // 0 < (t : ℝ) ∧ (t : ℝ) < 1}

def intervalBall : openInterval ≃ₜ Metric.ball (0 : ℝ) 1 where
  toFun t := ⟨2 * (t.1 : ℝ) - 1, by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [t.2.1, t.2.2]⟩
  invFun z := by
    have hz : -1 < (z : ℝ) ∧ (z : ℝ) < 1 :=
      abs_lt.mp (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using z.2)
    exact ⟨⟨((z : ℝ) + 1) / 2, by constructor <;> linarith [hz.1, hz.2]⟩,
      by constructor <;> linarith [hz.1, hz.2]⟩
  left_inv t := by apply Subtype.ext; apply Subtype.ext; dsimp; ring
  right_inv z := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun z : Metric.ball (0 : ℝ) 1 => ((z : ℝ) + 1) / 2)
    fun_prop

def intervalReal : openInterval ≃ₜ ℝ := intervalBall.trans Homeomorph.unitBall.symm

def interior (N : Type*) : Set (N → unitInterval) :=
  {t | ∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1}

theorem isOpen_interior (N : Type*) [Finite N] : IsOpen (interior N) := by
  have h : interior N = ⋂ i : N, {t : N → unitInterval | 0 < (t i : ℝ) ∧ (t i : ℝ) < 1} := by
    ext t
    simp only [interior, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun t : N → unitInterval => (t i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

instance (N : Type*) [Finite N] : LocallyCompactSpace (interior N) :=
  (isOpen_interior N).locallyCompactSpace

def interiorPi (N : Type*) : interior N ≃ₜ (N → openInterval) where
  toFun t i := ⟨t.1 i, t.2 i⟩
  invFun t := ⟨fun i => (t i).1, fun i => (t i).2⟩
  left_inv t := rfl
  right_inv t := rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))

def interiorReal (N : Type*) : interior N ≃ₜ (N → ℝ) :=
  (interiorPi N).trans (Homeomorph.piCongrRight (fun _ => intervalReal))

theorem not_interior_iff_boundary {N : Type*} (t : N → unitInterval) :
    t ∉ interior N ↔ t ∈ Cube.boundary N := by
  classical
  simp only [interior, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt]
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl (Subtype.ext (le_antisymm hi (t i).2.1))⟩
    · exact ⟨i, Or.inr (Subtype.ext (le_antisymm (t i).2.2 hi))⟩
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl (by rw [hi]; exact le_rfl)⟩
    · exact ⟨i, Or.inr (by rw [hi]; exact le_rfl)⟩

theorem complement_nonempty (N : Type*) [Nonempty N] : (interior N)ᶜ.Nonempty := by
  refine ⟨fun _ => 0, (not_interior_iff_boundary _).2 ?_⟩
  exact ⟨Classical.arbitrary N, Or.inl rfl⟩

/-- Stereographic compactification is applied to an actual finite-dimensional real space. -/
def compactificationSphere (n : ℕ) :
    OnePoint (interior (Fin n)) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  (interiorReal (Fin n)).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (by simp))

def basePoint (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
  compactificationSphere (n + 1) ∞

def quotient (n : ℕ) :
    C(Fin (n + 1) → unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  ⟨fun t => compactificationSphere (n + 1) (OpenCollapse.collapse (interior (Fin (n + 1))) t),
    (compactificationSphere (n + 1)).continuous.comp
      (OpenCollapse.continuous_collapse _ (isOpen_interior _))⟩

theorem quotient_boundary (n : ℕ) (t : Fin (n + 1) → unitInterval)
    (ht : t ∈ Cube.boundary (Fin (n + 1))) : quotient n t = basePoint n := by
  change compactificationSphere (n + 1) (OpenCollapse.collapse _ t) = _
  rw [OpenCollapse.collapse_notMem _ ((not_interior_iff_boundary t).2 ht)]
  rfl

theorem isQuotientMap_quotient (n : ℕ) : IsQuotientMap (quotient n) :=
  (compactificationSphere (n + 1)).isQuotientMap.comp
    (OpenCollapse.isQuotientMap_collapse _ (isOpen_interior _)
      (complement_nonempty (Fin (n + 1))))

end Whitehead.CubeSphere

module
public import Whitehead.DiskExtension
public import Whitehead.SphereClasses

/-! # A nullhomotopy of a sphere map extends it to the disk -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead.CellCylinder
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]

def coneMap : C(unitInterval × Sphere V, Ball V) where
  toFun p := ⟨(p.1 : ℝ) • p.2.1, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.2.1, p.2.2, mul_one]
    exact p.1.2.2⟩
  continuous_toFun := by fun_prop

@[simp] theorem coneMap_norm (p : unitInterval × Sphere V) :
    ‖(coneMap p).1‖ = (p.1 : ℝ) := by
  change ‖(p.1 : ℝ) • p.2.1‖ = (p.1 : ℝ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.2.1, p.2.2, mul_one]

@[simp] theorem coneMap_one (b : Sphere V) : coneMap (1, b) = boundaryInclusion b := by
  apply Subtype.ext
  simp [coneMap, boundaryInclusion]

theorem coneMap_surjective (b₀ : Sphere V) : Function.Surjective (coneMap (V := V)) := by
  intro z
  by_cases hz : z.1 = 0
  · refine ⟨(0, b₀), ?_⟩
    apply Subtype.ext
    simp [coneMap, hz]
  · have hn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let b : Sphere V := ⟨‖z.1‖⁻¹ • z.1, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg z.1)]
      exact inv_mul_cancel₀ hn⟩
    refine ⟨(⟨‖z.1‖, norm_nonneg _, z.2⟩, b), ?_⟩
    apply Subtype.ext
    change ‖z.1‖ • (‖z.1‖⁻¹ • z.1) = z.1
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem isQuotientMap_cone [CompactSpace (Sphere V)] (b₀ : Sphere V) :
    Topology.IsQuotientMap (coneMap (V := V)) :=
  Topology.IsQuotientMap.of_surjective_continuous (coneMap_surjective b₀) coneMap.continuous

theorem cone_factors (H : C(unitInterval × Sphere V, Y)) (y : Y)
    (h₀ : ∀ b, H (0, b) = y) : Function.FactorsThrough H (coneMap (V := V)) := by
  intro p q hpq
  have hs : p.1 = q.1 := Subtype.ext
    ((coneMap_norm p).symm.trans
      ((congrArg (fun z : Ball V => ‖z.1‖) hpq).trans (coneMap_norm q)))
  by_cases hz : p.1 = 0
  · have hz' : q.1 = 0 := hs.symm.trans hz
    change H (p.1, p.2) = H (q.1, q.2)
    rw [hz, hz', h₀, h₀]
  · have hne : (p.1 : ℝ) ≠ 0 := fun h => hz (Subtype.ext h)
    have hv : (p.1 : ℝ) • p.2.1 = (p.1 : ℝ) • q.2.1 := by
      have h := congrArg (fun z : Ball V => z.1) hpq
      change (p.1 : ℝ) • p.2.1 = (q.1 : ℝ) • q.2.1 at h
      rwa [← hs] at h
    have hb : p.2 = q.2 := by
      apply Subtype.ext
      calc
        p.2.1 = (p.1 : ℝ)⁻¹ • ((p.1 : ℝ) • p.2.1) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (p.1 : ℝ)⁻¹ • ((p.1 : ℝ) • q.2.1) := congrArg ((p.1 : ℝ)⁻¹ • ·) hv
        _ = q.2.1 := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact congrArg H (Prod.ext hs hb)

theorem exists_extension_of_nullhomotopic [CompactSpace (Sphere V)] (b₀ : Sphere V)
    (a : C(Sphere V, Y)) (y : Y) (ha : a.Homotopic (ContinuousMap.const _ y)) :
    ∃ K : C(Ball V, Y), ∀ b, K (boundaryInclusion b) = a b := by
  obtain ⟨H⟩ := ha
  let F := H.symm.toContinuousMap
  have h₀ : ∀ b, F (0, b) = y := H.symm.map_zero_left
  have hf := cone_factors F y h₀
  let hq := isQuotientMap_cone b₀
  refine ⟨hq.lift F hf, ?_⟩
  intro b
  have h := congrArg (fun g : C(unitInterval × Sphere V, Y) => g (1, b))
    (hq.lift_comp F hf)
  change (hq.lift F hf) (coneMap (1, b)) = F (1, b) at h
  rw [coneMap_one] at h
  exact h.trans (H.symm.map_one_left b)

end Whitehead.CellCylinder

namespace Whitehead
universe u v
variable {Y : Type v} [TopologicalSpace Y]

theorem exists_disk_extension_of_nullhomotopic (n : ℕ)
    (b₀ : TopCat.diskBoundary.{u} n) (a : C(TopCat.diskBoundary.{u} n, Y)) (y : Y)
    (ha : a.Homotopic (ContinuousMap.const _ y)) :
    ∃ K : C(TopCat.disk.{u} n, Y), ∀ b, K (TopCat.diskBoundaryInclusion n b) = a b := by
  let e := boundaryHomeomorph.{u} n
  let a' := a.comp ⟨e.symm, e.symm.continuous⟩
  have ha' : a'.Homotopic (ContinuousMap.const _ y) :=
    ha.comp (ContinuousMap.Homotopic.refl ⟨e.symm, e.symm.continuous⟩)
  let : CompactSpace (CellCylinder.Sphere (EuclideanSpace ℝ (Fin n))) :=
    e.compactSpace
  obtain ⟨K, hK⟩ := CellCylinder.exists_extension_of_nullhomotopic (e b₀) a' y ha'
  refine ⟨K.comp ⟨diskHomeomorph.{u} n, (diskHomeomorph.{u} n).continuous⟩, ?_⟩
  intro b
  change K (diskHomeomorph n (TopCat.diskBoundaryInclusion n b)) = a b
  rw [diskHomeomorph_boundary, hK]
  exact congrArg a (e.symm_apply_apply b)

end Whitehead

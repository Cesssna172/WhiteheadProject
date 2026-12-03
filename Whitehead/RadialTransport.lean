module
public import Whitehead.ConeExtension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Transporting ball pairs along a linear homeomorphism, using radial normalization -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead.CellCylinder
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem sphere_ne_zero (v : Sphere V) : v.1 ≠ 0 := by
  intro h
  have hv := v.2
  rw [h, norm_zero] at hv
  exact zero_ne_one hv

theorem sphere_image_norm_ne_zero (e : V ≃L[ℝ] W) (v : Sphere V) : ‖e v.1‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (fun h => sphere_ne_zero v (e.injective (h.trans e.map_zero.symm)))

def sphereMap (e : V ≃L[ℝ] W) : C(Sphere V, Sphere W) where
  toFun v := ⟨‖e v.1‖⁻¹ • e v.1, by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (sphere_image_norm_ne_zero e v)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun v : Sphere V => e v.1) := e.continuous.comp continuous_subtype_val
    exact (hc.norm.inv₀ (sphere_image_norm_ne_zero e)).smul hc

theorem sphereMap_inverse (e : V ≃L[ℝ] W) (v : Sphere V) :
    sphereMap e.symm (sphereMap e v) = v := by
  apply Subtype.ext
  change ‖e.symm (‖e v.1‖⁻¹ • e v.1)‖⁻¹ • e.symm (‖e v.1‖⁻¹ • e v.1) = v.1
  rw [e.symm.map_smul, e.symm_apply_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), v.2, mul_one, inv_inv,
    smul_smul, mul_inv_cancel₀ (sphere_image_norm_ne_zero e v), one_smul]

def sphereHomeomorph (e : V ≃L[ℝ] W) : Sphere V ≃ₜ Sphere W where
  toFun := sphereMap e
  invFun := sphereMap e.symm
  left_inv := sphereMap_inverse e
  right_inv := by intro w; exact sphereMap_inverse e.symm w
  continuous_toFun := (sphereMap e).continuous
  continuous_invFun := (sphereMap e.symm).continuous

variable [CompactSpace (Sphere V)]

def coneTransport (e : Sphere V ≃ₜ Sphere W) (v₀ : Sphere V) : C(Ball V, Ball W) := by
  let F : C(unitInterval × Sphere V, Ball W) :=
    ⟨fun p => coneMap (p.1, e p.2), by fun_prop⟩
  have h₀ : ∀ b, F (0, b) = (⟨0, by simp⟩ : Ball W) := by
    intro b
    apply Subtype.ext
    simp [F, coneMap]
  exact (isQuotientMap_cone v₀).lift F (cone_factors F _ h₀)

theorem coneTransport_cone (e : Sphere V ≃ₜ Sphere W) (v₀ : Sphere V)
    (s : unitInterval) (v : Sphere V) :
    coneTransport e v₀ (coneMap (s, v)) = coneMap (s, e v) := by
  have h := (isQuotientMap_cone v₀).lift_comp
    (⟨fun p : unitInterval × Sphere V => coneMap (p.1, e p.2), by fun_prop⟩ :
      C(unitInterval × Sphere V, Ball W))
    (cone_factors _ (⟨0, by simp⟩ : Ball W) (by intro b; apply Subtype.ext; simp [coneMap]))
  exact congrArg (fun g : C(unitInterval × Sphere V, Ball W) => g (s, v)) h

@[simp] theorem coneTransport_boundary (e : Sphere V ≃ₜ Sphere W) (v₀ : Sphere V)
    (v : Sphere V) : coneTransport e v₀ (boundaryInclusion v) = boundaryInclusion (e v) := by
  simpa only [coneMap_one] using coneTransport_cone e v₀ 1 v

variable [CompactSpace (Sphere W)]

theorem coneTransport_inverse (e : Sphere V ≃ₜ Sphere W) (v₀ : Sphere V) (w₀ : Sphere W)
    (z : Ball V) : coneTransport e.symm w₀ (coneTransport e v₀ z) = z := by
  obtain ⟨⟨s, v⟩, rfl⟩ := coneMap_surjective v₀ z
  rw [coneTransport_cone, coneTransport_cone, Homeomorph.symm_apply_apply]

def ballHomeomorphOfSphere (e : Sphere V ≃ₜ Sphere W) (v₀ : Sphere V) (w₀ : Sphere W) :
    Ball V ≃ₜ Ball W where
  toFun := coneTransport e v₀
  invFun := coneTransport e.symm w₀
  left_inv := coneTransport_inverse e v₀ w₀
  right_inv := by intro z; exact coneTransport_inverse e.symm w₀ v₀ z
  continuous_toFun := (coneTransport e v₀).continuous
  continuous_invFun := (coneTransport e.symm w₀).continuous

@[simp] theorem ballHomeomorphOfSphere_boundary (e : Sphere V ≃ₜ Sphere W)
    (v₀ : Sphere V) (w₀ : Sphere W) (v : Sphere V) :
    ballHomeomorphOfSphere e v₀ w₀ (boundaryInclusion v) = boundaryInclusion (e v) :=
  coneTransport_boundary e v₀ v

end Whitehead.CellCylinder

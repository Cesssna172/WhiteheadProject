module
public import Whitehead.CellExtension
public import Whitehead.CubeSphere

/-! # Homotopy extension for finite cubes and changes of the loop basepoint -/

@[expose] public section
noncomputable section
open scoped Topology Topology.Homotopy unitInterval

namespace Whitehead
universe u
variable {Y : Type u} [TopologicalSpace Y]

namespace CubeGeometry
variable (N : Type*) [Fintype N]

def ballHomeomorph : (N → unitInterval) ≃ₜ CellCylinder.Ball (N → ℝ) where
  toFun t := ⟨fun i => 2 * (t i : ℝ) - 1, by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(t i).2.1, (t i).2.2]⟩
  invFun z i := by
    have hi : |z.1 i| ≤ 1 := (norm_le_pi_norm z.1 i).trans z.2
    have hi' := abs_le.mp hi
    exact ⟨(z.1 i + 1) / 2, by constructor <;> linarith [hi'.1, hi'.2]⟩
  left_inv t := by ext i; dsimp; ring
  right_inv z := by apply Subtype.ext; funext i; dsimp; ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    change Continuous (fun z : CellCylinder.Ball (N → ℝ) => (z.1 i + 1) / 2)
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2

theorem norm_eq_one_iff (t : N → unitInterval) :
    ‖(ballHomeomorph N t).1‖ = 1 ↔ t ∈ Cube.boundary N := by
  constructor
  · intro hn
    by_contra hb
    have ht : t ∈ CubeSphere.interior N := by
      by_contra hi
      exact hb ((CubeSphere.not_interior_iff_boundary t).1 hi)
    have hlt : ‖(ballHomeomorph N t).1‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      intro i
      change ‖2 * (t i : ℝ) - 1‖ < 1
      rw [Real.norm_eq_abs]
      rw [abs_lt]
      constructor <;> linarith [(ht i).1, (ht i).2]
    exact (ne_of_lt hlt) hn
  · rintro ⟨i, hi⟩
    apply le_antisymm (ballHomeomorph N t).2
    have hc : ‖(ballHomeomorph N t).1 i‖ = 1 := by
      change ‖2 * (t i : ℝ) - 1‖ = 1
      rcases hi with hi | hi <;> norm_num [hi]
    exact hc.symm.trans_le (norm_le_pi_norm _ i)

def boundaryHomeomorph : Cube.boundary N ≃ₜ CellCylinder.Sphere (N → ℝ) where
  toFun b := ⟨(ballHomeomorph N b.1).1, (norm_eq_one_iff N b.1).2 b.2⟩
  invFun z := ⟨(ballHomeomorph N).symm ⟨z.1, z.2.le⟩, by
    apply (norm_eq_one_iff N _).1
    rw [Homeomorph.apply_symm_apply]
    exact z.2⟩
  left_inv b := by apply Subtype.ext; exact (ballHomeomorph N).symm_apply_apply b.1
  right_inv z := by
    apply Subtype.ext
    change ((ballHomeomorph N) ((ballHomeomorph N).symm ⟨z.1, z.2.le⟩)).1 = z.1
    exact congrArg (fun w : CellCylinder.Ball (N → ℝ) => w.1)
      ((ballHomeomorph N).apply_symm_apply ⟨z.1, z.2.le⟩)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem symm_boundary (b : CellCylinder.Sphere (N → ℝ)) :
    (ballHomeomorph N).symm (CellCylinder.boundaryInclusion b) =
      ((boundaryHomeomorph N).symm b).1 := rfl

theorem exists_homotopy_extension (a : C(N → unitInterval, Y))
    (H : C(unitInterval × Cube.boundary N, Y))
    (h₀ : ∀ b, H (0, b) = a b.1) :
    ∃ K : C(unitInterval × (N → unitInterval), Y),
      (∀ t, K (0, t) = a t) ∧ (∀ s b, K (s, b.1) = H (s, b)) := by
  let e := ballHomeomorph N
  let d := boundaryHomeomorph N
  let a' := a.comp ⟨e.symm, e.symm.continuous⟩
  let H' := H.comp ((ContinuousMap.id unitInterval).prodMap ⟨d.symm, d.symm.continuous⟩)
  have h₀' : ∀ b, H' (0, b) = a' (CellCylinder.boundaryInclusion b) := fun b => h₀ (d.symm b)
  obtain ⟨K, hK₀, hKbd⟩ := CellCylinder.exists_homotopy_extension a' H' h₀'
  refine ⟨K.comp ((ContinuousMap.id unitInterval).prodMap ⟨e, e.continuous⟩), ?_, ?_⟩
  · intro t
    change K (0, e t) = a t
    rw [hK₀]
    exact congrArg a (e.symm_apply_apply t)
  · intro s b
    change K (s, e b.1) = H (s, b)
    have h : e b.1 = CellCylinder.boundaryInclusion (d b) := rfl
    rw [h, hKbd]
    exact congrArg (fun c => H (s, c)) (d.symm_apply_apply b)

end CubeGeometry

namespace CubeLoop

/-- A prescribed path of basepoints extends to a free homotopy of a cubical loop. -/
theorem exists_homotopy_along_basepoint {N : Type*} [Fintype N] {x y : Y}
    (p : Ω^ N Y x) (γ : Path x y) :
    ∃ q : Ω^ N Y y, ∃ K : p.1.Homotopy q.1,
      ∀ s t, t ∈ Cube.boundary N → K (s, t) = γ s := by
  let H : C(unitInterval × Cube.boundary N, Y) := ⟨fun sb => γ sb.1, by fun_prop⟩
  have h₀ : ∀ b, H (0, b) = p.1 b.1 :=
    fun b => γ.source.trans (p.property b.1 b.2).symm
  obtain ⟨K, hK₀, hKbd⟩ := CubeGeometry.exists_homotopy_extension N p.1 H h₀
  let q : Ω^ N Y y := ⟨⟨fun t => K (1, t), K.continuous.comp
    (continuous_const.prodMk continuous_id)⟩, fun t ht =>
      (hKbd 1 ⟨t, ht⟩).trans γ.target⟩
  exact ⟨q, ⟨K, hK₀, fun _ => rfl⟩, fun s t ht => hKbd s ⟨t, ht⟩⟩

end CubeLoop
end Whitehead

module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.Linarith

/-! # A concrete cylinder retraction for the homotopy extension property -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead.CellCylinder
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Ball (V : Type*) [NormedAddCommGroup V] := {x : V // ‖x‖ ≤ 1}
abbrev Horn (V : Type*) [NormedAddCommGroup V] :=
  {p : unitInterval × Ball V // p.1 = 0 ∨ ‖p.2.1‖ = 1}

def denominator (p : unitInterval × Ball V) : ℝ :=
  max (1 - (p.1 : ℝ) / 2) ‖p.2.1‖

omit [NormedSpace ℝ V] in
theorem denominator_pos (p : unitInterval × Ball V) : 0 < denominator p := by
  have hs := p.1.2.2
  have h := le_max_left (1 - (p.1 : ℝ) / 2) ‖p.2.1‖
  dsimp [denominator]
  linarith

omit [NormedSpace ℝ V] in
theorem denominator_le_one (p : unitInterval × Ball V) : denominator p ≤ 1 := by
  apply max_le
  · have hs := p.1.2.1
    linarith
  · exact p.2.2

omit [NormedSpace ℝ V] in
@[fun_prop] theorem continuous_denominator :
    Continuous (denominator : unitInterval × Ball V → ℝ) := by
  unfold denominator
  fun_prop

def time (p : unitInterval × Ball V) : unitInterval :=
  ⟨2 - (2 - (p.1 : ℝ)) / denominator p, by
    have hd := denominator_pos p
    have hdl : 1 - (p.1 : ℝ) / 2 ≤ denominator p :=
      le_max_left (1 - (p.1 : ℝ) / 2) ‖p.2.1‖
    have hdu := denominator_le_one p
    have hs := p.1.2.2
    have hlo : 1 ≤ (2 - (p.1 : ℝ)) / denominator p :=
      (le_div_iff₀ hd).2 (by linarith)
    have hhi : (2 - (p.1 : ℝ)) / denominator p ≤ 2 :=
      (div_le_iff₀ hd).2 (by change 2 - (p.1 : ℝ) ≤ 2 * denominator p; linarith)
    exact ⟨by linarith, by linarith⟩⟩

def point (p : unitInterval × Ball V) : Ball V :=
  ⟨(denominator p)⁻¹ • p.2.1, by
    have hd := denominator_pos p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    have hn : ‖p.2.1‖ ≤ denominator p :=
      le_max_right (1 - (p.1 : ℝ) / 2) ‖p.2.1‖
    have h : ‖p.2.1‖ / denominator p ≤ 1 :=
      (div_le_iff₀ hd).2 (by simpa using hn)
    simpa only [div_eq_inv_mul] using h⟩

omit [NormedSpace ℝ V] in
@[fun_prop] theorem continuous_time :
    Continuous (time : unitInterval × Ball V → unitInterval) := by
  apply Continuous.subtype_mk
  exact continuous_const.sub ((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).div continuous_denominator
      (fun p => ne_of_gt (denominator_pos p)))

@[fun_prop] theorem continuous_point : Continuous (point : unitInterval × Ball V → Ball V) := by
  apply Continuous.subtype_mk
  exact (continuous_denominator.inv₀ (fun p => ne_of_gt (denominator_pos p))).smul
    (continuous_subtype_val.comp continuous_snd)

def retract : C(unitInterval × Ball V, unitInterval × Ball V) :=
  ⟨fun p => (time p, point p), continuous_time.prodMk continuous_point⟩

omit [NormedSpace ℝ V] in
theorem denominator_bottom (x : Ball V) : denominator (0, x) = 1 := by
  change max (1 - (0 : ℝ) / 2) ‖x.1‖ = 1
  simp only [zero_div, sub_zero, max_eq_left x.2]

omit [NormedSpace ℝ V] in
theorem denominator_side (p : unitInterval × Ball V) (hp : ‖p.2.1‖ = 1) :
    denominator p = 1 := by
  unfold denominator
  rw [hp, max_eq_right]
  have hs := p.1.2.1
  linarith

theorem retract_bottom (x : Ball V) : retract (0, x) = (0, x) := by
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (0 : ℝ)) / denominator (0, x) = 0
    rw [denominator_bottom]
    norm_num
  · apply Subtype.ext
    change (denominator (0, x))⁻¹ • x.1 = x.1
    rw [denominator_bottom]
    simp

theorem retract_side (p : unitInterval × Ball V) (hp : ‖p.2.1‖ = 1) : retract p = p := by
  have hd := denominator_side p hp
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / denominator p = (p.1 : ℝ)
    rw [hd, div_one]
    linarith
  · apply Subtype.ext
    change (denominator p)⁻¹ • p.2.1 = p.2.1
    rw [hd]
    simp

theorem retract_range (p : unitInterval × Ball V) :
    (retract p).1 = 0 ∨ ‖(retract p).2.1‖ = 1 := by
  rcases le_total (1 - (p.1 : ℝ) / 2) ‖p.2.1‖ with h | h
  · right
    have hd : denominator p = ‖p.2.1‖ := max_eq_right h
    have hn : ‖p.2.1‖ ≠ 0 := by
      rw [← hd]
      exact ne_of_gt (denominator_pos p)
    change ‖(denominator p)⁻¹ • p.2.1‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (denominator_pos p)), hd]
    exact inv_mul_cancel₀ hn
  · left
    have hd : denominator p = 1 - (p.1 : ℝ) / 2 := max_eq_left h
    have hq : (2 - (p.1 : ℝ)) / denominator p = 2 :=
      (div_eq_iff (ne_of_gt (denominator_pos p))).2 (by rw [hd]; linarith)
    apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / denominator p = 0
    rw [hq]
    simp

/-- Retraction onto the bottom and side of the cylinder, continuous in both variables. -/
def toHorn : C(unitInterval × Ball V, Horn V) :=
  ⟨fun p => ⟨retract p, retract_range p⟩, retract.continuous.subtype_mk _⟩

theorem toHorn_fixed (p : Horn V) : toHorn p.1 = p := by
  apply Subtype.ext
  rcases p.2 with hp | hp
  · have heq : p.1 = (0, p.1.2) := Prod.ext hp rfl
    change retract p.1 = p.1
    rw [heq]
    exact retract_bottom _
  · exact retract_side p.1 hp

end Whitehead.CellCylinder

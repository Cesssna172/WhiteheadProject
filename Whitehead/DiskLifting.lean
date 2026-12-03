module
public import Whitehead.RelativeDiskLifting
public import Whitehead.MappingPathLifting
public import Whitehead.FiberExtension

/-! # Disk lifting for the mapping-path projection of a weak equivalence -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead
universe u v w

def diskCenter (n : ℕ) : TopCat.disk.{w} n :=
  (diskHomeomorph n).symm ⟨0, by simp⟩

def diskScale (n : ℕ) : C(unitInterval × TopCat.disk.{w} n, TopCat.disk.{w} n) where
  toFun p := (diskHomeomorph n).symm ⟨(p.1 : ℝ) • (diskHomeomorph n p.2).1, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
    calc
      (p.1 : ℝ) * ‖(diskHomeomorph n p.2).1‖ ≤ (p.1 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (diskHomeomorph n p.2).2 p.1.2.1
      _ ≤ 1 := by simpa only [mul_one] using p.1.2.2⟩
  continuous_toFun := by fun_prop

@[simp] theorem diskScale_zero (n : ℕ) (z : TopCat.disk.{w} n) :
    diskScale n (0, z) = diskCenter n := by
  apply (diskHomeomorph n).injective
  apply Subtype.ext
  simp [diskScale, diskCenter]

@[simp] theorem diskScale_one (n : ℕ) (z : TopCat.disk.{w} n) :
    diskScale n (1, z) = z := by
  apply (diskHomeomorph n).injective
  apply Subtype.ext
  simp [diskScale]

namespace MappingPath
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boundary lift is specified in advance; no lifting hypothesis is added to weak equivalence. -/
theorem exists_disk_lift (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f) (n : ℕ)
    (a : C(TopCat.diskBoundary.{w} n, MappingPath f)) (b : C(TopCat.disk.{w} n, Y))
    (hab : ∀ z, project f (a z) = b (TopCat.diskBoundaryInclusion n z)) :
    ∃ l : C(TopCat.disk.{w} n, MappingPath f),
      (∀ z, l (TopCat.diskBoundaryInclusion n z) = a z) ∧
      (∀ z, project f (l z) = b z) := by
  obtain ⟨p⟩ := MappingFiber.nonempty_of_component_surjective f hf.1.2 (b (diskCenter n))
  let x := p.1.1.1
  let γ := MappingFiber.toPath f p
  let H₀ : (ContinuousMap.const (TopCat.disk.{w} n) (f x)).Homotopy
      (ContinuousMap.const _ (b (diskCenter n))) :=
    ⟨⟨fun sz => γ sz.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩
  let H₁ : (ContinuousMap.const _ (b (diskCenter n))).Homotopy b :=
    ⟨b.comp (diskScale n), fun z => congrArg b (diskScale_zero n z),
      fun z => congrArg b (diskScale_one n z)⟩
  let H := H₀.trans H₁
  let R : C(unitInterval × TopCat.diskBoundary.{w} n, Y) :=
    ⟨fun sz => H (unitInterval.symm sz.1, TopCat.diskBoundaryInclusion n sz.2), by fun_prop⟩
  have hR₀ : ∀ z, R (0, z) = project f (a z) := by
    intro z
    change H (unitInterval.symm 0, TopCat.diskBoundaryInclusion n z) = project f (a z)
    rw [unitInterval.symm_zero]
    exact (H.map_one_left _).trans (hab z).symm
  obtain ⟨J, hJ₀, hJp⟩ := exists_homotopy_lift a R hR₀
  let A : C(unitInterval × TopCat.diskBoundary.{w} n, MappingPath f) :=
    ⟨fun sz => J (unitInterval.symm sz.1, sz.2), by fun_prop⟩
  have hAp : ∀ s z, project f (A (s, z)) = H (s, TopCat.diskBoundaryInclusion n z) := by
    intro s z
    change project f (J (unitInterval.symm s, z)) = _
    rw [hJp]
    change H (unitInterval.symm (unitInterval.symm s), _) = _
    rw [unitInterval.symm_symm]
  let a₀ : C(TopCat.diskBoundary.{w} n, MappingFiber f (f x)) :=
    ⟨fun z => ⟨A (0, z), (hAp 0 z).trans (H.map_zero_left _)⟩, by fun_prop⟩
  obtain ⟨K, hK⟩ := MappingFiber.exists_disk_extension f hf x n a₀
  let aD : C(TopCat.disk.{w} n, MappingPath f) := ⟨fun z => (K z).1, by fun_prop⟩
  have hHD : ∀ z, H (0, z) = project f (aD z) :=
    fun z => (H.map_zero_left z).trans (K z).2.symm
  have hAD : ∀ z, A (0, z) = aD (TopCat.diskBoundaryInclusion n z) :=
    fun z => (congrArg Subtype.val (hK z)).symm
  obtain ⟨L, _, hLbd, hLp⟩ :=
    exists_relative_disk_homotopy_lift f n aD H.toContinuousMap A hHD hAD hAp
  refine ⟨⟨fun z => L (1, z), by fun_prop⟩, ?_, ?_⟩
  · intro z
    change L (1, TopCat.diskBoundaryInclusion n z) = a z
    rw [hLbd]
    change J (unitInterval.symm 1, z) = a z
    rw [unitInterval.symm_one, hJ₀]
  · intro z
    exact (hLp 1 z).trans (H.map_one_left z)

end MappingPath
end Whitehead

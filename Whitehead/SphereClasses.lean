module
public import Whitehead.CubeSphere
public import Whitehead.FiberLoops
public import Whitehead.CubeExtension

/-! # Based maps from genuine spheres and based cubical loops -/

@[expose] public section
noncomputable section
open scoped Topology Topology.Homotopy unitInterval OnePoint

namespace Whitehead.CubeSphere
universe u
variable {X : Type u} [TopologicalSpace X] {x : X}

abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1

def toSphere (n : ℕ) (p : Ω^ (Fin (n + 1)) X x) : C(Sphere n, X) :=
  (OpenCollapse.descend (interior (Fin (n + 1))) (isOpen_interior _)
    (complement_nonempty _) p.1 x (fun t ht =>
      p.property t ((not_interior_iff_boundary t).1 ht))).comp
        ⟨(compactificationSphere (n + 1)).symm,
          (compactificationSphere (n + 1)).symm.continuous⟩

@[simp] theorem toSphere_basePoint (n : ℕ) (p : Ω^ (Fin (n + 1)) X x) :
    toSphere n p (basePoint n) = x := by
  simp only [toSphere, basePoint, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply]
  rfl

@[simp] theorem toSphere_quotient (n : ℕ) (p : Ω^ (Fin (n + 1)) X x)
    (t : Fin (n + 1) → unitInterval) : toSphere n p (quotient n t) = p t := by
  simp only [toSphere, quotient, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply, OpenCollapse.descend_collapse]
  rfl

def toLoop (n : ℕ) (a : C(Sphere n, X)) (ha : a (basePoint n) = x) :
    Ω^ (Fin (n + 1)) X x :=
  ⟨a.comp (quotient n), fun t ht => (congrArg a (quotient_boundary n t ht)).trans ha⟩

@[simp] theorem toLoop_toSphere (n : ℕ) (p : Ω^ (Fin (n + 1)) X x) :
    toLoop n (toSphere n p) (toSphere_basePoint n p) = p := by
  apply GenLoop.ext
  intro t
  exact toSphere_quotient n p t

@[simp] theorem toSphere_toLoop (n : ℕ) (a : C(Sphere n, X)) (ha : a (basePoint n) = x) :
    toSphere n (toLoop n a ha) = a := by
  ext z
  obtain ⟨t, rfl⟩ := (isQuotientMap_quotient n).surjective z
  rw [toSphere_quotient]
  rfl

@[simp] theorem toSphere_const (n : ℕ) :
    toSphere n (GenLoop.const : Ω^ (Fin (n + 1)) X x) = ContinuousMap.const _ x := by
  ext z
  obtain ⟨t, rfl⟩ := (isQuotientMap_quotient n).surjective z
  rw [toSphere_quotient]
  rfl

/-- Moving the basepoint is allowed for free homotopies of sphere maps. -/
def toSphereMovingHomotopy (n : ℕ) {y : X}
    {p : Ω^ (Fin (n + 1)) X x} {q : Ω^ (Fin (n + 1)) X y}
    (H : p.1.Homotopy q.1) (b : C(unitInterval, X))
    (hb : ∀ s t, t ∈ Cube.boundary (Fin (n + 1)) → H (s, t) = b s) :
    (toSphere n p).Homotopy (toSphere n q) := by
  let F := OpenCollapse.descendFamily (interior (Fin (n + 1))) (isOpen_interior _)
    (complement_nonempty _) H.toContinuousMap b
      (fun s t ht => hb s t ((not_interior_iff_boundary t).1 ht))
  let K := F.comp ((ContinuousMap.id unitInterval).prodMap
    ⟨(compactificationSphere (n + 1)).symm,
      (compactificationSphere (n + 1)).symm.continuous⟩)
  have hK (s : unitInterval) (t : Fin (n + 1) → unitInterval) :
      K (s, quotient n t) = H (s, t) := by
    change F (s, (compactificationSphere (n + 1)).symm
      (compactificationSphere (n + 1) (OpenCollapse.collapse _ t))) = H (s, t)
    rw [Homeomorph.symm_apply_apply]
    exact OpenCollapse.descendFamily_collapse _ _ _ _ _ _ s t
  refine ⟨K, ?_, ?_⟩
  · intro z
    obtain ⟨t, rfl⟩ := (isQuotientMap_quotient n).surjective z
    change K (0, quotient n t) = toSphere n p (quotient n t)
    rw [hK, toSphere_quotient]
    exact H.map_zero_left t
  · intro z
    obtain ⟨t, rfl⟩ := (isQuotientMap_quotient n).surjective z
    change K (1, quotient n t) = toSphere n q (quotient n t)
    rw [hK, toSphere_quotient]
    exact H.map_one_left t

/-- A homotopy relative to the cubical boundary becomes a homotopy of sphere maps
relative to the compactification point. -/
def toSphereHomotopy (n : ℕ) {p q : Ω^ (Fin (n + 1)) X x}
    (H : p.1.HomotopyRel q.1 (Cube.boundary (Fin (n + 1)))) :
    (toSphere n p).HomotopyRel (toSphere n q) ({basePoint n} : Set (Sphere n)) := by
  let F := OpenCollapse.descendFamily (interior (Fin (n + 1))) (isOpen_interior _)
    (complement_nonempty _) H.toContinuousMap (ContinuousMap.const _ x)
      (fun s t ht => (H.eq_fst s ((not_interior_iff_boundary t).1 ht)).trans
        (p.property t ((not_interior_iff_boundary t).1 ht)))
  let K := F.comp ((ContinuousMap.id unitInterval).prodMap
    ⟨(compactificationSphere (n + 1)).symm,
      (compactificationSphere (n + 1)).symm.continuous⟩)
  have hK (s : unitInterval) (t : Fin (n + 1) → unitInterval) :
      K (s, quotient n t) = H (s, t) := by
    change F (s, (compactificationSphere (n + 1)).symm
      (compactificationSphere (n + 1) (OpenCollapse.collapse _ t))) = H (s, t)
    rw [Homeomorph.symm_apply_apply]
    exact OpenCollapse.descendFamily_collapse _ _ _ _ _ _ s t
  refine { toContinuousMap := K, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }
  · intro z
    obtain ⟨t, rfl⟩ := (isQuotientMap_quotient n).surjective z
    change K (0, quotient n t) = toSphere n p (quotient n t)
    rw [hK, toSphere_quotient]
    exact H.map_zero_left t
  · intro z
    obtain ⟨t, rfl⟩ := (isQuotientMap_quotient n).surjective z
    change K (1, quotient n t) = toSphere n q (quotient n t)
    rw [hK, toSphere_quotient]
    exact H.map_one_left t
  · intro s z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    rw [toSphere_basePoint]
    change F (s, (compactificationSphere (n + 1)).symm
      (compactificationSphere (n + 1) ∞)) = x
    rw [Homeomorph.symm_apply_apply]
    rfl

theorem nullhomotopic_of_loop_nullhomotopic (n : ℕ) (a : C(Sphere n, X))
    (ha : a (basePoint n) = x)
    (h : GenLoop.Homotopic (toLoop n a ha) GenLoop.const) :
    a.HomotopicRel (ContinuousMap.const _ x) ({basePoint n} : Set (Sphere n)) := by
  obtain ⟨H⟩ := h
  have K := toSphereHomotopy n H
  rw [toSphere_toLoop, toSphere_const] at K
  exact ⟨K⟩

/-- Vanishing at one basepoint suffices for free nullhomotopy in its path component. -/
theorem nullhomotopic_of_joined_and_loops (n : ℕ) (a : C(Sphere n, X)) (x₀ : X)
    (hj : Joined (a (basePoint n)) x₀)
    (hnull : ∀ q : Ω^ (Fin (n + 1)) X x₀, GenLoop.Homotopic q GenLoop.const) :
    a.Homotopic (ContinuousMap.const _ x₀) := by
  obtain ⟨γ⟩ := hj
  obtain ⟨q, K, hK⟩ := CubeLoop.exists_homotopy_along_basepoint (toLoop n a rfl) γ
  have H := toSphereMovingHomotopy n K γ.toContinuousMap hK
  rw [toSphere_toLoop] at H
  obtain ⟨L⟩ := hnull q
  have H' := toSphereHomotopy n L
  rw [toSphere_const] at H'
  exact ⟨H.trans H'.toHomotopy⟩

end Whitehead.CubeSphere

namespace Whitehead.MappingFiber
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem nullhomotopic_based_sphere (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (x : X) (n : ℕ) (a : C(CubeSphere.Sphere n, MappingFiber f (f x)))
    (ha : a (CubeSphere.basePoint n) = basePoint f x) :
    a.HomotopicRel (ContinuousMap.const _ (basePoint f x))
      ({CubeSphere.basePoint n} : Set (CubeSphere.Sphere n)) :=
  CubeSphere.nullhomotopic_of_loop_nullhomotopic n a ha
    (nullhomotopic_loop f x hf n (CubeSphere.toLoop n a ha))

theorem nullhomotopic_sphere (f : C(X, Y)) (hf : IsWeakHomotopyEquivalence f)
    (x : X) (n : ℕ) (a : C(CubeSphere.Sphere n, MappingFiber f (f x))) :
    a.Homotopic (ContinuousMap.const _ (basePoint f x)) :=
  CubeSphere.nullhomotopic_of_joined_and_loops n a (basePoint f x)
    ((pathConnectedSpace_of_weak f hf (f x)).joined _ _)
    (nullhomotopic_loop f x hf n)

end Whitehead.MappingFiber

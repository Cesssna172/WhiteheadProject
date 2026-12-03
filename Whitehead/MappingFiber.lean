module
public import Whitehead.MappingPath
public import Whitehead.PathClasses

/-! # The homotopy fibers of a weak equivalence are nonempty and path connected -/

@[expose] public section
noncomputable section
open scoped Topology unitInterval

namespace Whitehead
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

abbrev MappingFiber (f : C(X, Y)) (y : Y) :=
  {p : MappingPath f // MappingPath.project f p = y}

namespace MappingFiber
variable (f : C(X, Y))

def ofPath (x : X) (y : Y) (p : Path (f x) y) : MappingFiber f y :=
  ⟨⟨(x, p.toContinuousMap), p.source⟩, p.target⟩

def toPath {y : Y} (p : MappingFiber f y) : Path (f p.1.1.1) y :=
  ⟨p.1.1.2, p.1.2, p.2⟩

@[simp] theorem ofPath_toPath {y : Y} (p : MappingFiber f y) :
    ofPath f p.1.1.1 y (toPath f p) = p := rfl

def verticalPath {x : X} {y : Y} {p q : Path (f x) y} (H : p.Homotopy q) :
    Path (ofPath f x y p) (ofPath f x y q) where
  toFun s := ofPath f x y (H.eval s)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_const.prodMk H.toContinuousMap.curry.continuous
  source' := by rw [H.eval_zero]
  target' := by rw [H.eval_one]

def suffix {x₀ x₁ : X} (p : Path x₀ x₁) (s : unitInterval) : Path (p s) x₁ where
  toFun t := p (Set.Icc.convexComb s 1 t)
  continuous_toFun := p.continuous.comp (Set.Icc.continuous_convexComb s 1)
  source' := by rw [Set.Icc.convexComb_zero]
  target' := by rw [Set.Icc.convexComb_one, p.target]

theorem continuous_suffix {x₀ x₁ : X} (p : Path x₀ x₁) :
    Continuous (fun st : unitInterval × unitInterval => suffix p st.1 st.2) := by
  exact p.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))

/-- Move the first coordinate along a path, retaining the remaining part of that path. -/
def horizontalPath {x₀ x₁ : X} {y : Y} (p : Path x₀ x₁) (q : Path (f x₁) y) :
    Path (ofPath f x₀ y ((p.map f.continuous).trans q))
      (ofPath f x₁ y ((Path.refl (f x₁)).trans q)) where
  toFun s := ofPath f (p s) y (((suffix p s).map f.continuous).trans q)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine p.continuous.prodMk ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Path.trans_continuous_family
      (fun s => (suffix p s).map f.continuous)
      (f.continuous.comp (continuous_suffix p)) (fun _ => q)
      (q.continuous.comp continuous_snd)
  source' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact p.source
    · change (((suffix p 0).map f.continuous).trans q).toContinuousMap =
        ((p.map f.continuous).trans q).toContinuousMap
      have h : (suffix p 0).map f.continuous =
          (p.map f.continuous).cast (congrArg f p.source) rfl := by
        ext t
        simp only [Path.map_coe, suffix, Path.coe_mk_mk, Set.Icc.convexComb_zero_one,
          Path.cast_coe]
      rw [h]
      rfl
  target' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact p.target
    · change (((suffix p 1).map f.continuous).trans q).toContinuousMap =
        ((Path.refl (f x₁)).trans q).toContinuousMap
      have h : (suffix p 1).map f.continuous =
          (Path.refl (f x₁)).cast (congrArg f p.target) rfl := by
        ext t
        simp only [Path.map_coe, suffix, Path.coe_mk_mk, Set.Icc.convexComb_eq,
          p.target, Path.cast_coe, Path.refl_apply]
        rfl
      rw [h]
      rfl

theorem joined_of_endpoint_path_lifting {y : Y} (a b : MappingFiber f y)
    (hl : ∀ q : Path (f a.1.1.1) (f b.1.1.1),
      ∃ p : Path a.1.1.1 b.1.1.1, (p.map f.continuous).Homotopic q) : Joined a b := by
  let γ := toPath f a
  let δ := toPath f b
  obtain ⟨p, hp⟩ := hl (γ.trans δ.symm)
  have h : ((p.map f.continuous).trans δ).Homotopic γ := by
    apply Path.Homotopic.Quotient.eq.mp
    open Path.Homotopic.Quotient in
      calc
        mk ((p.map f.continuous).trans δ) = (mk (γ.trans δ.symm)).trans (mk δ) :=
          congrArg (fun l => l.trans (mk δ)) (Path.Homotopic.Quotient.eq.mpr hp)
        _ = mk γ := by rw [mk_trans, mk_symm, trans_assoc, symm_trans, trans_refl]
  obtain ⟨H⟩ := h
  have h₁ : Joined (ofPath f a.1.1.1 y γ)
      (ofPath f a.1.1.1 y ((p.map f.continuous).trans δ)) :=
    ⟨verticalPath f H.symm⟩
  have h₂ := (⟨horizontalPath f p δ⟩ : Joined
    (ofPath f a.1.1.1 y ((p.map f.continuous).trans δ))
    (ofPath f b.1.1.1 y ((Path.refl (f b.1.1.1)).trans δ)))
  have h₃ : Joined (ofPath f b.1.1.1 y ((Path.refl (f b.1.1.1)).trans δ))
      (ofPath f b.1.1.1 y δ) := ⟨verticalPath f (Path.Homotopy.reflTrans δ)⟩
  exact Joined.trans h₁ (Joined.trans h₂ h₃)

theorem nonempty_of_component_surjective
    (hf : Function.Surjective (componentMap f)) (y : Y) : Nonempty (MappingFiber f y) := by
  obtain ⟨a, ha⟩ := hf (ZerothHomotopy.mk y)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  have h : Joined (f x) y := Quotient.exact (s := pathSetoid Y) ha
  obtain ⟨p⟩ := h
  exact ⟨ofPath f x y p⟩

theorem pathConnectedSpace_of_weak (hf : IsWeakHomotopyEquivalence f) (y : Y) :
    PathConnectedSpace (MappingFiber f y) where
  nonempty := nonempty_of_component_surjective f hf.1.2 y
  joined a b := joined_of_endpoint_path_lifting f a b
    (fun q => PathClass.exists_path_lift f hf q)

end MappingFiber

theorem MappingPath.project_surjective {f : C(X, Y)} (hf : IsWeakHomotopyEquivalence f) :
    Function.Surjective (MappingPath.project f) := by
  intro y
  obtain ⟨p⟩ := MappingFiber.nonempty_of_component_surjective f hf.1.2 y
  exact ⟨p.1, p.2⟩

end Whitehead

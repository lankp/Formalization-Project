/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.LimitPreservingOfFinitePresentation

/-!
# Morphisms from an affine limit to a morphism locally of finite presentation

Let `a : F ⟶ G` be a morphism of algebraic spaces that is locally of finite presentation and `c` a
cofiltered limit of affine objects over `T`.

## Main results

* `AlgebraicGeometry.Space.exists_hom_of_locallyOfFinitePresentation`: a lift to `F` of a morphism
  from `c` to `G` is defined at a stage.
* `AlgebraicGeometry.Space.eventually_eq_homs_of_locallyOfFinitePresentation`: two lifts that agree
  on `c` agree at a stage.

## References

* [Stacks Project, Tag 049I](https://stacks.math.columbia.edu/tag/049I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A lift to `F` of a section of `G` over an affine limit is defined at a stage. -/
theorem exists_section_of_locallyOfFinitePresentation
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (a : F ⟶ G)
    (ha : IsLocallyOfFinitePresentation B S hS a)
    (T : BigFppfOver B S hS) (t : G.obj (.op T))
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (E : J ⥤ Over T) (c : Cone E)
    (hc : IsLimit ((Over.forget T ⋙ BigFppfOver.toScheme B S hS).mapCone c))
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj
      (E.obj j).left))
    (hPt : IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt.left))
    (x : F.obj (.op c.pt.left)) (hx : a.app _ x = G.map c.pt.hom.op t) :
    ∃ (j : J) (y : F.obj (.op (E.obj j).left)),
      a.app _ y = G.map (E.obj j).hom.op t ∧ F.map (c.π.app j).left.op y = x := by
  have hpres :=
    relativelyLimitPreserving_of_isLocallyOfFinitePresentation
      B S hS hF hG ha T t
  obtain ⟨hcolim⟩ := hpres J E c hc hE hPt
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hcolim
    (⟨x, hx⟩ : (sectionFiber B S hS a T t).obj (.op c.pt))
  exact ⟨j.unop, y.val, y.property, congrArg Subtype.val hy⟩

/-- A lift to `F` of a morphism from an affine limit to `G` is defined at a stage. -/
theorem exists_hom_of_locallyOfFinitePresentation
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (a : F ⟶ G)
    (ha : IsLocallyOfFinitePresentation B S hS a)
    (T : BigFppfOver B S hS) (t : yoneda.obj T ⟶ G)
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (E : J ⥤ Over T) (c : Cone E)
    (hc : IsLimit ((Over.forget T ⋙ BigFppfOver.toScheme B S hS).mapCone c))
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj
      (E.obj j).left))
    (hPt : IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt.left))
    (f : yoneda.obj c.pt.left ⟶ F) (hf : f ≫ a = yoneda.map c.pt.hom ≫ t) :
    ∃ (j : J) (g : yoneda.obj (E.obj j).left ⟶ F),
      g ≫ a = yoneda.map (E.obj j).hom ≫ t ∧
        yoneda.map (c.π.app j).left ≫ g = f := by
  have hx : a.app _ (yonedaEquiv f) = G.map c.pt.hom.op (yonedaEquiv t) := by
    rw [← yonedaEquiv_comp, yonedaEquiv_naturality, hf]
  obtain ⟨j, y, hy, he⟩ := exists_section_of_locallyOfFinitePresentation
    B S hS hF hG a ha T (yonedaEquiv t) E c hc hE hPt (yonedaEquiv f) hx
  refine ⟨j, yonedaEquiv.symm y, yonedaEquiv.injective ?_, yonedaEquiv.injective ?_⟩
  · rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yonedaEquiv_naturality]
    exact hy
  · simpa only [← yonedaEquiv_naturality, Equiv.apply_symm_apply] using he

/-- Two lifts of a section of `G` that agree on an affine limit agree at a stage. -/
theorem eventually_eq_sections_of_locallyOfFinitePresentation
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (a : F ⟶ G)
    (ha : IsLocallyOfFinitePresentation B S hS a)
    (T : BigFppfOver B S hS) (t : G.obj (.op T))
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (E : J ⥤ Over T) (c : Cone E)
    (hc : IsLimit ((Over.forget T ⋙ BigFppfOver.toScheme B S hS).mapCone c))
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj
      (E.obj j).left))
    (hPt : IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt.left))
    (j : J) (x y : F.obj (.op (E.obj j).left))
    (hx : a.app _ x = G.map (E.obj j).hom.op t)
    (hy : a.app _ y = G.map (E.obj j).hom.op t)
    (hxy : F.map (c.π.app j).left.op x = F.map (c.π.app j).left.op y) :
    ∃ (k : J) (e : k ⟶ j),
      F.map (E.map e).left.op x = F.map (E.map e).left.op y := by
  have hpres :=
    relativelyLimitPreserving_of_isLocallyOfFinitePresentation
      B S hS hF hG ha T t
  obtain ⟨k, e, he⟩ := eventually_eq_of_limitPreserving _ _ hpres E c hc hE hPt j
    (⟨x, hx⟩ : (sectionFiber B S hS a T t).obj (.op (E.obj j)))
    ⟨y, hy⟩ (Subtype.ext hxy)
  exact ⟨k, e, congrArg Subtype.val he⟩

/-- Two lifts of a morphism `T ⟶ G` that agree on an affine limit over `T` agree at a stage. -/
theorem eventually_eq_homs_of_locallyOfFinitePresentation
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (a : F ⟶ G)
    (ha : IsLocallyOfFinitePresentation B S hS a)
    (T : BigFppfOver B S hS) (t : yoneda.obj T ⟶ G)
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (E : J ⥤ Over T) (c : Cone E)
    (hc : IsLimit ((Over.forget T ⋙ BigFppfOver.toScheme B S hS).mapCone c))
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj
      (E.obj j).left))
    (hPt : IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt.left))
    (f g : yoneda.obj T ⟶ F) (hf : f ≫ a = t) (hg : g ≫ a = t)
    (hfg : yoneda.map c.pt.hom ≫ f = yoneda.map c.pt.hom ≫ g) :
    ∃ j : J, yoneda.map (E.obj j).hom ≫ f = yoneda.map (E.obj j).hom ≫ g := by
  obtain ⟨j⟩ := IsCofiltered.nonempty (C := J)
  let x := yonedaEquiv (yoneda.map (E.obj j).hom ≫ f)
  let y := yonedaEquiv (yoneda.map (E.obj j).hom ≫ g)
  have hx : a.app _ x = G.map (E.obj j).hom.op (yonedaEquiv t) := by
    simp [x, ← yonedaEquiv_comp, yonedaEquiv_naturality, Category.assoc, hf]
  have hy : a.app _ y = G.map (E.obj j).hom.op (yonedaEquiv t) := by
    simp [y, ← yonedaEquiv_comp, yonedaEquiv_naturality, Category.assoc, hg]
  have hw {Z Z' : Over T} (e : Z ⟶ Z') (φ : yoneda.obj T ⟶ F) :
      F.map e.left.op (yonedaEquiv (yoneda.map Z'.hom ≫ φ)) =
        yonedaEquiv (yoneda.map Z.hom ≫ φ) := by
    rw [yonedaEquiv_naturality, ← Category.assoc, ← Functor.map_comp, Over.w]
  have hxy : F.map (c.π.app j).left.op x = F.map (c.π.app j).left.op y :=
    (hw _ f).trans ((congrArg yonedaEquiv hfg).trans (hw _ g).symm)
  obtain ⟨k, e, he⟩ := eventually_eq_sections_of_locallyOfFinitePresentation
    B S hS hF hG a ha T (yonedaEquiv t) E c hc hE hPt j x y hx hy hxy
  exact ⟨k, yonedaEquiv.injective ((hw _ f).symm.trans (he.trans (hw _ g)))⟩

end AlgebraicGeometry.Space

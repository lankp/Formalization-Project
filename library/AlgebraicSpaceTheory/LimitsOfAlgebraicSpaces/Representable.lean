/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentation/Representable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineCriterion
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationLimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Transport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor

/-!
# Representable transformations that are relatively limit preserving

## Main results

* `AlgebraicGeometry.relativelyLimitPreserving_of_presheaf_locallyOfFinitePresentation`: a
  representable transformation is relatively limit preserving if its base changes are locally of
  finite presentation.
* `AlgebraicGeometry.relativelyLimitPreserving_comp_of_etale_chart`: so is the composition of an
  étale chart with a morphism of algebraic spaces locally of finite presentation.

## References

* [Stacks Project, Tag 049J](https://stacks.math.columbia.edu/tag/049J)
* [Stacks Project, Tag 04AK](https://stacks.math.columbia.edu/tag/04AK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Representable

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : F ⟶ G}
  (ha : yoneda.relativelyRepresentable a)
  {X : BigFppfOver B S hS} (y : G.obj (Opposite.op X))

/-- A morphism over `X` into the pullback of `a` along `y`, composed with the first projection, is
a lift of `y` through `a`. -/
private theorem repFiber_app_eq {c : BigFppfOver B S hS} {h : c ⟶ X}
    {g : c ⟶ ha.pullback (yonedaEquiv.symm y)}
    (hg : g ≫ ha.snd (yonedaEquiv.symm y) = h) :
    a.app (Opposite.op c) (yonedaEquiv (yoneda.map g ≫ ha.fst (yonedaEquiv.symm y))) =
      G.map h.op y := by
  rw [← yonedaEquiv_comp, Category.assoc, ha.w, ← Category.assoc, ← Functor.map_comp, hg,
    ← yonedaEquiv_naturality, Equiv.apply_symm_apply]

/-- A lift of the restriction of `y` along `h` through `a` is a commutative square with `a` and
`y`. -/
private theorem repFiber_lift_comm {c : BigFppfOver B S hS} {h : c ⟶ X}
    {x : F.obj (Opposite.op c)} (hx : a.app (Opposite.op c) x = G.map h.op y) :
    yonedaEquiv.symm x ≫ a = yoneda.map h ≫ yonedaEquiv.symm y := by
  apply yonedaEquiv.injective
  rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yonedaEquiv_naturality,
    Equiv.apply_symm_apply]

/-- The morphisms over `X` into the pullback of `a` along `y` are the lifts of `y` through `a`. -/
private noncomputable def repFiberEquiv (Y : (Over X)ᵒᵖ) :
    (yoneda.obj (Over.mk (ha.snd (yonedaEquiv.symm y)))).obj Y ≃
      (sectionFiber B S hS a X y).obj Y where
  toFun φ := ⟨_, repFiber_app_eq B S hS ha y (Over.w φ)⟩
  invFun x :=
    Over.homMk (ha.lift (yonedaEquiv.symm x.1) Y.unop.hom
      (repFiber_lift_comm B S hS y x.2)) (ha.lift_snd _ _ _)
  left_inv φ :=
    Over.OverMorphism.ext (ha.hom_ext
      ((ha.lift_fst _ _ _).trans (Equiv.symm_apply_apply _ _))
      ((ha.lift_snd _ _ _).trans (Over.w φ).symm))
  right_inv _x :=
    Subtype.ext ((congrArg yonedaEquiv (ha.lift_fst _ _ _)).trans
      (Equiv.apply_symm_apply _ _))

/-- The presheaf of lifts of `y` through a representable `a` is represented by the pullback of `a`
along `y`. -/
private noncomputable def repFiberIso :
    yoneda.obj (Over.mk (ha.snd (yonedaEquiv.symm y))) ≅ sectionFiber B S hS a X y :=
  NatIso.ofComponents (fun Y ↦ (repFiberEquiv B S hS ha y Y).toIso) (by
    intro Y Z g
    ext φ
    apply Subtype.ext
    change yonedaEquiv (yoneda.map (g.unop ≫ φ).left ≫ ha.fst (yonedaEquiv.symm y)) =
      F.map g.unop.left.op (yonedaEquiv (yoneda.map φ.left ≫ ha.fst (yonedaEquiv.symm y)))
    rw [yonedaEquiv_naturality, Over.comp_left, Functor.map_comp, Category.assoc])

end Representable

/-- A representable transformation is relatively limit preserving if its base changes are locally
of finite presentation. -/
theorem relativelyLimitPreserving_of_presheaf_locallyOfFinitePresentation
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : F ⟶ G}
    (ha : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    RelativelyLimitPreserving.{u, u, u, u} B S hS a := by
  intro X y
  exact limitPreserving_of_natIso (repFiberIso B S hS ha.rep y)
    (limitPreserving_yoneda_of_locallyOfFinitePresentation B S hS X
      (Over.mk (ha.rep.snd (yonedaEquiv.symm y))) (ha.property_snd (yonedaEquiv.symm y)))

/-- An étale morphism of schemes is locally of finite presentation. -/
theorem etale_le_locallyOfFinitePresentation :
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) ≤
      @AlgebraicGeometry.LocallyOfFinitePresentation.{u} := fun _ _ g hg ↦
  have : Etale g := hg
  inferInstance

/-- A morphism from a scheme to an algebraic space is locally of finite presentation if and only if
its base changes to schemes are. -/
private theorem isLocallyOfFinitePresentation_iff_presheaf
    {U : BigFppfOver B S hS} {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hG : IsAlgebraicSpace B S hS G) (f : yoneda.obj U ⟶ G) :
    Space.IsLocallyOfFinitePresentation B S hS f ↔
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f :=
  have := DCAG.Descent.isLocalAtTarget_fppfPrecoverage
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
  Space.holdsOnEveryEtaleChart_iff_relative B S hS
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
    (isAlgebraicSpace_yoneda B S hS U) hG f
    (Space.relativelyRepresentable_of_isAlgebraicSpace B S hS hG f)

/-- A representable étale transformation is locally of finite presentation. -/
private theorem presheaf_locallyOfFinitePresentation_of_etale
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : F ⟶ G}
    (ha : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a :=
  MorphismProperty.relative_monotone (MorphismProperty.monotone_inverseImage
    (BigFppfOver.toScheme B S hS) etale_le_locallyOfFinitePresentation) _ ha

/-- The composition of an étale chart with a morphism of algebraic spaces locally of finite
presentation is relatively limit preserving. -/
theorem relativelyLimitPreserving_comp_of_etale_chart
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    {a : F ⟶ G} (ha : Space.IsLocallyOfFinitePresentation B S hS a)
    {U : BigFppfOver B S hS} (p : yoneda.obj U ⟶ F)
    (hp : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p) :
    RelativelyLimitPreserving.{u, u, u, u} B S hS (p ≫ a) := by
  have hU := isAlgebraicSpace_yoneda B S hS U
  have hpChart := (isLocallyOfFinitePresentation_iff_presheaf B S hS hF p).mpr
    (presheaf_locallyOfFinitePresentation_of_etale B S hS hp)
  exact relativelyLimitPreserving_of_presheaf_locallyOfFinitePresentation B S hS
    ((isLocallyOfFinitePresentation_iff_presheaf B S hS hG (p ≫ a)).mp
      (Space.isLocallyOfFinitePresentation_comp B S hS hU hF hG p a hpChart ha))

end AlgebraicGeometry

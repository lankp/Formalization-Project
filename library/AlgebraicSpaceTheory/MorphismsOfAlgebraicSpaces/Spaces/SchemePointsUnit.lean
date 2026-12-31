/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchemePointsAffineHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SpecGlobalFunctionsChartSquare
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HomOfCompEq
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteObjectOver

/-!
# The functor of points of a scheme on the site

An object `Z` of the big fppf category over `S` has two functors of points: the morphisms to `Z`
over `S`, and the morphisms to the scheme of `Z`.  The second is defined for every scheme, also for
one that is not in the site.

## Main definitions

* `AlgebraicGeometry.Space.schemePointsUnit`: the map from the first functor of points to the
  second.

## Main results

* `AlgebraicGeometry.Space.isPullback_schemePointsUnit`: this map is cartesian over the morphisms of
  the site.
* `AlgebraicGeometry.Space.presheaf_inverseImage_schemePointsMap`: an affine morphism of schemes
  locally of finite type induces a representable morphism of functors of points, whose base changes
  keep every property that is stable under base change.

## References

* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The two functors of points of an object of the site -/

/-- The map from the morphisms to an object `Z` of the site to the morphisms to the scheme of `Z`.
-/
def schemePointsUnit (Z : BigFppfOver B S hS) :
    yoneda.obj Z ⟶ schemePoints B S hS ((BigFppfOver.toScheme B S hS).obj Z) :=
  yonedaEquiv.symm (𝟙 ((BigFppfOver.toScheme B S hS).obj Z))

/-- The map `schemePointsUnit` sends a morphism of the site to its morphism of schemes. -/
@[simp]
theorem schemePointsUnit_app (Z : BigFppfOver B S hS) (T : (BigFppfOver B S hS)ᵒᵖ)
    (t : (yoneda.obj Z).obj T) :
    (schemePointsUnit B S hS Z).app T t = (BigFppfOver.toScheme B S hS).map t := by
  change (BigFppfOver.toScheme B S hS).map t ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- A point of the functor of points of a scheme restricts by composition. -/
theorem schemePoints_map {T : Scheme.{u}} {U V : (BigFppfOver B S hS)ᵒᵖ} (k : U ⟶ V)
    (v : (schemePoints B S hS T).obj U) :
    (schemePoints B S hS T).map k v = (BigFppfOver.toScheme B S hS).map k.unop ≫ v :=
  rfl

/-- The point that corresponds to `schemePointsUnit` is the identity. -/
@[simp]
theorem yonedaEquiv_schemePointsUnit (Z : BigFppfOver B S hS) :
    yonedaEquiv (schemePointsUnit B S hS Z) = 𝟙 ((BigFppfOver.toScheme B S hS).obj Z) :=
  Equiv.apply_symm_apply _ _

/-- A point of the functor of points of a scheme is `schemePointsUnit` followed by the morphism of
schemes to which it corresponds. -/
theorem schemePointsUnit_comp_schemePointsMap (Z : BigFppfOver B S hS) {T : Scheme.{u}}
    (g : yoneda.obj Z ⟶ schemePoints B S hS T) :
    schemePointsUnit B S hS Z ≫ schemePointsMap B S hS (yonedaEquiv g) = g := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp_schemePointsMap, yonedaEquiv_schemePointsUnit]
  exact Category.id_comp _

section UnitPullback

variable {W Z : BigFppfOver B S hS} (π : W ⟶ Z)

/-- The map `schemePointsUnit` is natural in the object of the site. -/
theorem commSq_schemePointsUnit :
    schemePointsUnit B S hS W ≫
        schemePointsMap B S hS ((BigFppfOver.toScheme B S hS).map π) =
      yoneda.map π ≫ schemePointsUnit B S hS Z := by
  ext T t
  change (BigFppfOver.toScheme B S hS).map t ≫ (BigFppfOver.toScheme B S hS).map π =
    (BigFppfOver.toScheme B S hS).map (t ≫ π)
  rw [Functor.map_comp]

variable (s : PullbackCone (schemePointsMap B S hS ((BigFppfOver.toScheme B S hS).map π))
  (schemePointsUnit B S hS Z))

/-- The commutativity of a cone over the square of `schemePointsUnit`, in terms of morphisms of
schemes. -/
private theorem unitCone_cond (T : (BigFppfOver B S hS)ᵒᵖ) (x : s.pt.obj T) :
    s.fst.app T x ≫ (BigFppfOver.toScheme B S hS).map π =
      (BigFppfOver.toScheme B S hS).map (s.snd.app T x) := by
  have h := CategoryTheory.congr_fun (NatTrans.congr_app s.condition T) x
  simp only [NatTrans.comp_app_apply] at h
  exact h

/-- The point of the source that a point of a cone over the square of `schemePointsUnit` gives. -/
private def unitConeLiftApp (T : (BigFppfOver B S hS)ᵒᵖ) (x : s.pt.obj T) : T.unop ⟶ W :=
  BigFppfOver.homOfCompEq B S hS (s.fst.app T x) (by
    rw [← BigFppfOver.toScheme_map_comp_hom π, ← Category.assoc,
      unitCone_cond B S hS π s T x, BigFppfOver.toScheme_map_comp_hom])

/-- The morphism of schemes of the point of the source that a point of a cone gives. -/
private theorem toScheme_map_unitConeLiftApp (T : (BigFppfOver B S hS)ᵒᵖ) (x : s.pt.obj T) :
    (BigFppfOver.toScheme B S hS).map (unitConeLiftApp B S hS π s T x) = s.fst.app T x :=
  BigFppfOver.toScheme_map_homOfCompEq B S hS _ _

/-- The morphism to the source that a cone over the square of `schemePointsUnit` gives. -/
private def unitConeLift : s.pt ⟶ yoneda.obj W where
  app T := TypeCat.ofHom fun x ↦ unitConeLiftApp B S hS π s T x
  naturality T T' k := by
    ext x
    refine (BigFppfOver.toScheme B S hS).map_injective ?_
    have h := CategoryTheory.congr_fun (s.fst.naturality k) x
    simp only [ConcreteCategory.comp_apply] at h
    change (BigFppfOver.toScheme B S hS).map (unitConeLiftApp B S hS π s T' (s.pt.map k x)) =
      (BigFppfOver.toScheme B S hS).map (k.unop ≫ unitConeLiftApp B S hS π s T x)
    rw [Functor.map_comp, toScheme_map_unitConeLiftApp, toScheme_map_unitConeLiftApp, h]
    exact schemePoints_map B S hS k _

/-- For a morphism of the site, the square of `schemePointsUnit` is cartesian. -/
theorem isPullback_schemePointsUnit :
    IsPullback (schemePointsUnit B S hS W) (yoneda.map π)
      (schemePointsMap B S hS ((BigFppfOver.toScheme B S hS).map π))
      (schemePointsUnit B S hS Z) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (commSq_schemePointsUnit B S hS π) (unitConeLift B S hS π) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hm _ ↦ ?_))
  · ext T x
    exact toScheme_map_unitConeLiftApp B S hS π s T x
  · ext T x
    refine (BigFppfOver.toScheme B S hS).map_injective ?_
    change (BigFppfOver.toScheme B S hS).map (unitConeLiftApp B S hS π s T x ≫ π) =
      (BigFppfOver.toScheme B S hS).map (s.snd.app T x)
    rw [Functor.map_comp, toScheme_map_unitConeLiftApp]
    exact unitCone_cond B S hS π s T x
  · ext T x
    refine (BigFppfOver.toScheme B S hS).map_injective ?_
    have h := CategoryTheory.congr_fun (NatTrans.congr_app hm T) x
    simp only [NatTrans.comp_app_apply, schemePointsUnit_app] at h
    change (BigFppfOver.toScheme B S hS).map (m.app T x) =
      (BigFppfOver.toScheme B S hS).map (unitConeLiftApp B S hS π s T x)
    rw [toScheme_map_unitConeLiftApp]
    exact h

end UnitPullback

/-! ### Morphisms of schemes on functors of points -/

/-- The functor of points on the site carries cartesian squares of schemes to cartesian squares. -/
theorem isPullback_schemePointsMap {P Q T T' : Scheme.{u}} {a : P ⟶ Q} {b : P ⟶ T} {f : Q ⟶ T'}
    {g : T ⟶ T'} (h : IsPullback a b f g) :
    IsPullback (schemePointsMap B S hS a) (schemePointsMap B S hS b)
      (schemePointsMap B S hS f) (schemePointsMap B S hS g) :=
  (h.map yoneda).map
    ((Functor.whiskeringLeft (BigFppfOver B S hS)ᵒᵖ Scheme.{u}ᵒᵖ (Type u)).obj
      (BigFppfOver.toScheme B S hS).op)

/-- Let `f` be an affine morphism of schemes that is locally of finite type and has a property `Q`
stable under base change. The morphism that `f` induces on functors of points is representable, and
its base changes have `Q`. -/
theorem presheaf_inverseImage_schemePointsMap (Q : MorphismProperty Scheme.{u})
    [Q.IsStableUnderBaseChange] {T T' : Scheme.{u}} (f : T ⟶ T')
    [AlgebraicGeometry.IsAffineHom f] [LocallyOfFiniteType f] (hf : Q f) :
    (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf
      (schemePointsMap B S hS f) := by
  have _ := CategoryTheory.MorphismProperty.inverseImage_isStableUnderBaseChange
    (BigFppfOver.toScheme B S hS) Q
  refine MorphismProperty.relative.of_exists (fun Z g ↦ ?_)
  set γ := yonedaEquiv g
  have hflip : IsPullback (pullback.snd γ f) (pullback.fst γ f) f γ :=
    (IsPullback.of_hasPullback γ f).flip
  have hsize : B.Contains (pullback γ f) :=
    (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact (pullback.fst γ f)).trans_lt Z.left.2
  refine ⟨BigFppfOver.siteObjectOver B S hS Z hsize (pullback.fst γ f),
    schemePointsUnit B S hS (BigFppfOver.siteObjectOver B S hS Z hsize (pullback.fst γ f)) ≫
      schemePointsMap B S hS (pullback.snd γ f),
    BigFppfOver.siteMapOver B S hS Z hsize (pullback.fst γ f), ?_, ?_⟩
  · have hpaste := IsPullback.paste_horiz
      (isPullback_schemePointsUnit B S hS
        (BigFppfOver.siteMapOver B S hS Z hsize (pullback.fst γ f)))
      (isPullback_schemePointsMap B S hS hflip)
    rwa [schemePointsUnit_comp_schemePointsMap B S hS Z g] at hpaste
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := Q) hflip hf

end AlgebraicGeometry.Space

end

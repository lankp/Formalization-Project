/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSite/Properties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite.Charts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Descent.EtaleLocal.Criterion
public import SchemeTheory.Descent.EtaleLocal.Properties
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Separated morphisms of algebraic spaces on a larger big fppf site

The inverse image commutes with the diagonal, so it preserves and reflects separated
morphisms.

## Main results

* `AlgebraicGeometry.Space.presheaf_changeBigSite_map`: the inverse image preserves the properties
  of representable morphisms that are local for the fppf topology on the target.
* `AlgebraicGeometry.Space.isSeparated_of_changeBigSite_map`,
  `AlgebraicGeometry.Space.isSeparated_changeBigSite_map`

## References

* [Stacks Project, Tag 03HK](https://stacks.math.columbia.edu/tag/03HK)
* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- Pullbacks of transported morphisms, given directly: instance search does not find
`AlgebraicGeometry.BigFppfOver.hasPullback_presheaf` for them under Lean v4.35.0. -/
local instance (priority := high) hasPullback_changeBigSite_map_ChangeOfBigSiteProperties
    {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan ((changeBigSite B B' h S hS).map f).hom
      ((changeBigSite B B' h S hS).map g).hom) :=
  AlgebraicGeometry.BigFppfOver.hasPullback_presheaf _ _

/-- Let `P` be a property of morphisms of schemes that is stable under base change and fppf local on
the target.  If a morphism of algebraic spaces over `S` is representable with `P`, then so is its
inverse image, provided that this is representable. -/
theorem presheaf_changeBigSite_map (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsLocalAtTarget Scheme.fppfPrecoverage]
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : MorphismProperty.presheaf (P.inverseImage (BigFppfOver.toScheme B S hS)) f.hom)
    (hrep : yoneda.relativelyRepresentable ((changeBigSite B B' h S hS).map f).hom) :
    MorphismProperty.presheaf (P.inverseImage (BigFppfOver.toScheme B' S (largerContains h hS)))
      ((changeBigSite B B' h S hS).map f).hom := by
  obtain ⟨V, φ, hφS, hφE⟩ := Y.property.exists_atlas
  have hφ := presheaf_surjective_and_etale_sheafPullbackChart (h := h) Y.property hφS hφE
  rw [presheaf_inverseImage_iff_atlas_snd B' S (largerContains h hS) P _ hrep _ _ hφ.1 hφ.2]
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact property_of_isPullback_of_isPullback B' S (largerContains h hS) (hrep.isPullback _)
    (isPullback_sheafPullbackChart_map X.property Y.property (hf.rep.isPullback φ))
    (hf.property_snd φ)

/-- The fibre product `X ×[Y] X` of algebraic spaces over `S`. -/
noncomputable abbrev selfPullbackSpace {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    AlgebraicSpaces B S hS :=
  ⟨pullback f.hom f.hom,
    isAlgebraicSpace_pullback B S hS f.hom f.hom X.property X.property Y.property⟩

/-- The diagonal `X ⟶ X ×[Y] X` of a morphism of algebraic spaces over `S`. -/
noncomputable abbrev diagonalSpace {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    X ⟶ selfPullbackSpace B S hS f :=
  ObjectProperty.homMk (pullback.diagonal f.hom)

/-- The inverse image of the diagonal of `f` is the diagonal of the inverse image of `f`. -/
theorem changeBigSite_map_diagonalSpace {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ((changeBigSite B B' h S hS).map (diagonalSpace B S hS f)).hom ≫
        (isPullback_changeBigSite_map B B' h S hS
          (fst := (ObjectProperty.homMk (pullback.fst f.hom f.hom) :
            selfPullbackSpace B S hS f ⟶ X))
          (snd := (ObjectProperty.homMk (pullback.snd f.hom f.hom) :
            selfPullbackSpace B S hS f ⟶ X)) (f := f) (g := f)
          (IsPullback.of_hasPullback f.hom f.hom)).isoPullback.hom =
      pullback.diagonal ((changeBigSite B B' h S hS).map f).hom := by
  let G := changeBigSite B B' h S hS
  have hfst : diagonalSpace B S hS f ≫
      (ObjectProperty.homMk (pullback.fst f.hom f.hom) : selfPullbackSpace B S hS f ⟶ X) = 𝟙 X :=
    ObjectProperty.hom_ext _ (pullback.diagonal_fst f.hom)
  have hsnd : diagonalSpace B S hS f ≫
      (ObjectProperty.homMk (pullback.snd f.hom f.hom) : selfPullbackSpace B S hS f ⟶ X) = 𝟙 X :=
    ObjectProperty.hom_ext _ (pullback.diagonal_snd f.hom)
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.diagonal_fst]
    exact congrArg (fun φ ↦ φ.hom) ((G.map_comp _ _).symm.trans
      ((congrArg G.map hfst).trans (G.map_id X)))
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.diagonal_snd]
    exact congrArg (fun φ ↦ φ.hom) ((G.map_comp _ _).symm.trans
      ((congrArg G.map hsnd).trans (G.map_id X)))

/-- The inverse image of the diagonal of `f` has a property of morphisms of schemes if and only if
the diagonal of the inverse image of `f` has it. -/
private theorem presheaf_changeBigSite_map_diagonalSpace_iff (P : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    MorphismProperty.presheaf (P.inverseImage (BigFppfOver.toScheme B' S (largerContains h hS)))
        ((changeBigSite B B' h S hS).map (diagonalSpace B S hS f)).hom ↔
      MorphismProperty.presheaf (P.inverseImage (BigFppfOver.toScheme B' S (largerContains h hS)))
        (pullback.diagonal ((changeBigSite B B' h S hS).map f).hom) := by
  let e := (isPullback_changeBigSite_map B B' h S hS
    (fst := (ObjectProperty.homMk (pullback.fst f.hom f.hom) : selfPullbackSpace B S hS f ⟶ X))
    (snd := (ObjectProperty.homMk (pullback.snd f.hom f.hom) : selfPullbackSpace B S hS f ⟶ X))
    (f := f) (g := f) (IsPullback.of_hasPullback f.hom f.hom)).isoPullback
  have hcomp := changeBigSite_map_diagonalSpace B B' h S hS f
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · rw [← hcomp]
    exact @MorphismProperty.RespectsIso.postcomp _ _ _ (MorphismProperty.relative_respectsIso _)
      _ _ _ e.hom (Iso.isIso_hom e) _ hd
  · rw [(Iso.eq_comp_inv e).mpr hcomp]
    exact @MorphismProperty.RespectsIso.postcomp _ _ _ (MorphismProperty.relative_respectsIso _)
      _ _ _ e.inv (Iso.isIso_inv e) _ hd

/-- A morphism of algebraic spaces over `S` is separated if its inverse image on a larger big fppf
site is. -/
theorem isSeparated_of_changeBigSite_map {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsSeparated B' S (largerContains h hS) ((changeBigSite B B' h S hS).map f).hom) :
    IsSeparated B S hS f.hom :=
  presheaf_of_presheaf_changeBigSite_map B B' h S hS _ (diagonalSpace B S hS f)
    (relativelyRepresentable_pullbackDiagonal B S hS f.hom X.property)
    ((presheaf_changeBigSite_map_diagonalSpace_iff B B' h S hS _ f).mpr hf)

/-- The inverse image of a separated morphism of algebraic spaces over `S` on a larger big fppf site
is separated. -/
theorem isSeparated_changeBigSite_map {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsSeparated B S hS f.hom) :
    IsSeparated B' S (largerContains h hS) ((changeBigSite B B' h S hS).map f).hom := by
  have := DCAG.Descent.isLocalAtTarget_fppfPrecoverage
    (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})
  let e := (isPullback_changeBigSite_map B B' h S hS
    (fst := (ObjectProperty.homMk (pullback.fst f.hom f.hom) : selfPullbackSpace B S hS f ⟶ X))
    (snd := (ObjectProperty.homMk (pullback.snd f.hom f.hom) : selfPullbackSpace B S hS f ⟶ X))
    (f := f) (g := f) (IsPullback.of_hasPullback f.hom f.hom)).isoPullback
  have hrep : yoneda.relativelyRepresentable
      ((changeBigSite B B' h S hS).map (diagonalSpace B S hS f)).hom := by
    rw [(Iso.eq_comp_inv e).mpr (changeBigSite_map_diagonalSpace B B' h S hS f)]
    exact @MorphismProperty.RespectsIso.postcomp _ _ _
      (Functor.relativelyRepresentable.respectsIso _) _ _ _ e.inv (Iso.isIso_inv e) _
      (relativelyRepresentable_pullbackDiagonal B' S (largerContains h hS) _
        ((changeBigSite B B' h S hS).obj X).property)
  exact (presheaf_changeBigSite_map_diagonalSpace_iff B B' h S hS _ f).mp
    (presheaf_changeBigSite_map B B' h S hS
      (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})
      (diagonalSpace B S hS f) hf hrep)

end AlgebraicGeometry.Space

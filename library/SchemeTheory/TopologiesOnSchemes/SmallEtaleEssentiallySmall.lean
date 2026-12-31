/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SmallEtaleEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Preliminaries.SetTheory.EssentiallySmall
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites

/-!
# The small étale site as a subcategory of all étale schemes

The small étale site of a scheme `S` in a big étale site consists of the étale schemes over `S`
below a cardinal. It is essentially small, and it is a full subcategory of Mathlib's small étale
site, that of all étale schemes over `S`, which is not essentially small.

## Main definitions

* `AlgebraicGeometry.SmallEtale.toEtaleSite`: the fully faithful functor to Mathlib's small étale
  site.

## Main results

* `AlgebraicGeometry.SmallEtale.essentiallySmall`,
  `AlgebraicGeometry.SmallAffineEtale.essentiallySmall`: the small étale site and the small affine
  étale site are essentially small.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace SmallEtale

/-- The functor from the small étale site of `S` to the category of all étale schemes over `S`. -/
def toEtaleSite : SmallEtale B S hS ⥤ S.Etale where
  obj X := MorphismProperty.Over.mk ⊤ (B.inclusion.map X.obj.hom) X.property
  map {_ _} f := MorphismProperty.Over.homMk (B.inclusion.map f.hom.left)
    ((B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w f.hom)))
  map_id _ := MorphismProperty.Over.Hom.ext (B.inclusion.map_id _)
  map_comp _ _ := MorphismProperty.Over.Hom.ext (B.inclusion.map_comp _ _)

instance : (toEtaleSite B S hS).Faithful where
  map_injective h := InducedCategory.hom_ext <| Over.OverMorphism.ext <|
    B.inclusion.map_injective (congrArg (fun k ↦ k.left) h)

instance : (toEtaleSite B S hS).Full where
  map_surjective f :=
    ⟨InducedCategory.homMk (Over.homMk (InducedCategory.homMk f.left)
      (InducedCategory.hom_ext (MorphismProperty.Over.w f))),
      MorphismProperty.Over.Hom.ext rfl⟩

/-- The small étale site is essentially small. -/
instance essentiallySmall : EssentiallySmall.{u} (SmallEtale B S hS) :=
  have : EssentiallySmall.{u} B.Scheme := essentiallySmall_schemeBelow B.cutoff
  essentiallySmall_of_fully_faithful (inclusion B S hS)

end SmallEtale

/-- The small affine étale site is essentially small. -/
instance SmallAffineEtale.essentiallySmall : EssentiallySmall.{u} (SmallAffineEtale B S hS) :=
  essentiallySmall_of_fully_faithful (inclusion B S hS)

end AlgebraicGeometry

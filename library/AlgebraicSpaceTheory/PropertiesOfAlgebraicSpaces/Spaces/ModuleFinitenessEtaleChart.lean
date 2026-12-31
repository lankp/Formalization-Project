/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFinitenessEtaleChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization

/-!
# Finiteness of a module on an algebraic space is tested on its étale charts

Let `F` be an algebraic space over a scheme `S` contained in a big fppf site `B`.  An
`𝒪_F`-module on the small étale site of `F` is of finite type, respectively of finite
presentation, exactly when its restriction to the slice at one surjective étale chart is, and
exactly when its restriction to the slice at every étale chart is, and exactly when its
restriction to the slice at every étale chart whose underlying scheme is affine is.

This is the clause of Stacks 03DN for finite type and for finite presentation, applied to the
covering families of the small étale site supplied by
`AlgebraicGeometry.Space.SmallEtale.coversTop_of_isSurjective` and
`AlgebraicGeometry.Space.SmallEtale.coversTop_affineCharts`.  It is the finiteness counterpart
of `AlgebraicGeometry.Space.isQuasicoherentOnSite_iff_over_of_isSurjective` and of
`AlgebraicGeometry.Space.isCoherentOnSite_iff_over_of_isSurjective`.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A slice of a slice of the small étale site is essentially small, because a slice of an
essentially small category is. -/
instance SmallEtale.instEssentiallySmallOverOver (U : SmallEtale B S hS F) (V : Over U) :
    EssentiallySmall.{u} (Over V) :=
  inferInstanceAs (EssentiallySmall.{u} (CostructuredArrow (𝟭 (Over U)) V))

section ConcreteSheafification

variable (A : Type v) [Category.{u} A]
  {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

/-- Sheafification with concrete coefficients on each slice of each slice of the small étale
site. -/
instance (priority := low) SmallEtale.instHasSheafifyOverOver
    (U : SmallEtale B S hS F) (V : Over U) :
    HasSheafify (((SmallEtale.topology B S hS F).over U).over V) A :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- The local equivalences of concrete presheaves on a slice of a slice of the small étale site
are exactly the locally bijective morphisms. -/
instance (priority := low) SmallEtale.instWEqualsLocallyBijectiveOverOver
    (U : SmallEtale B S hS F) (V : Over U) :
    (((SmallEtale.topology B S hS F).over U).over V).WEqualsLocallyBijective A :=
  .ofEssentiallySmall.{u} _

end ConcreteSheafification

variable (hF : IsAlgebraicSpace B S hS F)

/-- Every slice of every slice of the small étale ringed site of `F` admits sheafification of
presheaves of abelian groups. -/
instance smallEtaleRingedSite_hasSheafify_over_over :
    ∀ (U : (smallEtaleRingedSite B S hS F hF).C) (V : Over U),
      HasSheafify (((smallEtaleRingedSite B S hS F hF).J.over U).over V)
        AddCommGrpCat.{u} := by
  change ∀ (U : SmallEtale B S hS F) (V : Over U),
    HasSheafify (((SmallEtale.topology B S hS F).over U).over V) AddCommGrpCat.{u}
  infer_instance

/-- The same sheafification, in the weak form that the sheaves-of-modules API consumes. -/
instance smallEtaleRingedSite_hasWeakSheafify_over_over :
    ∀ (U : (smallEtaleRingedSite B S hS F hF).C) (V : Over U),
      HasWeakSheafify (((smallEtaleRingedSite B S hS F hF).J.over U).over V)
        AddCommGrpCat.{u} :=
  fun U V ↦ (smallEtaleRingedSite_hasSheafify_over_over B S hS F hF U V).isRightAdjoint

/-- On every slice of every slice of the small étale ringed site of `F`, the local equivalences
of presheaves of abelian groups are exactly the locally bijective morphisms. -/
instance smallEtaleRingedSite_wEqualsLocallyBijective_over_over :
    ∀ (U : (smallEtaleRingedSite B S hS F hF).C) (V : Over U),
      (((smallEtaleRingedSite B S hS F hF).J.over U).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := by
  change ∀ (U : SmallEtale B S hS F) (V : Over U),
    (((SmallEtale.topology B S hS F).over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u}
  infer_instance

/-- The weak sheafification of the previous instance, in the spelling that reads the slice of
the small étale ringed site as a ringed site in its own right
(`AlgebraicGeometry.RingedSite.over`), which is the shape
`SheafOfModules.IsFiniteType` and `SheafOfModules.IsFinitePresentation` ask for on a slice. -/
instance smallEtaleRingedSite_over_hasWeakSheafify_over :
    ∀ (U : (smallEtaleRingedSite B S hS F hF).C)
      (V : ((smallEtaleRingedSite B S hS F hF).over U).C),
      HasWeakSheafify (((smallEtaleRingedSite B S hS F hF).over U).J.over V)
        AddCommGrpCat.{u} := by
  change ∀ (U : SmallEtale B S hS F) (V : Over U),
    HasWeakSheafify (((SmallEtale.topology B S hS F).over U).over V) AddCommGrpCat.{u}
  infer_instance

/-- The agreement of local equivalences with locally bijective morphisms, in the same
slice-as-a-ringed-site spelling. -/
instance smallEtaleRingedSite_over_wEqualsLocallyBijective_over :
    ∀ (U : (smallEtaleRingedSite B S hS F hF).C)
      (V : ((smallEtaleRingedSite B S hS F hF).over U).C),
      (((smallEtaleRingedSite B S hS F hF).over U).J.over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := by
  change ∀ (U : SmallEtale B S hS F) (V : Over U),
    (((SmallEtale.topology B S hS F).over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u}
  infer_instance

end AlgebraicGeometry.Space

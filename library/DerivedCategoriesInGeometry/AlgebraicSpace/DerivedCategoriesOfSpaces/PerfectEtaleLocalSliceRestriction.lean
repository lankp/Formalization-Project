/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectEtaleLocalSliceRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.ChartCoversTop
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompCocontinuous
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Perfect.PerfectnessAlongACocontinuousFunctor
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# Perfect complexes on an algebraic space are étale local

For an étale morphism `f : Y ⟶ X` and an étale chart `V` of `Y`, the slices of the small étale sites
of `Y` and `X` at `V` are equivalent, and so are the modules on them. So a complex on `X` is perfect
if its restrictions to the members of an étale covering are.

## Main definitions

* `AlgebraicGeometry.Space.etaleSliceRestriction`,
  `AlgebraicGeometry.Space.etaleSliceRestrictionEquivalence`: the equivalence of the modules on the
  slices.

## Main results

* `AlgebraicGeometry.Space.isPerfect_of_isEtaleCovering`: perfectness descends along an étale
  covering.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08HK](https://stacks.math.columbia.edu/tag/08HK)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Slice

variable {X Y : AlgebraicSpaces B S hS}

/-- Let `f` be an étale morphism of algebraic spaces and `V` an étale chart of its source. The
functor from modules on the slice of the site of the target at `V` to modules on the slice of the
site of the source. -/
abbrev etaleSliceRestriction (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O).over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)) ⥤
      SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).over V) :=
  SheafOfModules.pushforward
    (F := (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).functor) (𝟙 _)

/-- The functor `etaleSliceRestriction` as an equivalence. -/
def etaleSliceRestrictionEquivalence (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O).over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)) ≌
      SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).over V) :=
  DCAG.SheafOfModules.reindexEquivalence (J' := (smallEtaleRingedSite B S hS X.1 X.2).J.over V)
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).over
      ((smallEtaleRingedSitePostcomp B S hS f hf).obj V))

/-- The functor `etaleSliceRestriction` is additive. -/
instance etaleSliceRestriction_additive (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (etaleSliceRestriction B S hS f hf V).Additive :=
  inferInstanceAs (SheafOfModules.pushforward
    (F := (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).functor) (𝟙 _)).Additive

/-- The functor `etaleSliceRestriction` is an equivalence. -/
instance etaleSliceRestriction_isEquivalence (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (etaleSliceRestriction B S hS f hf V).IsEquivalence :=
  inferInstanceAs (etaleSliceRestrictionEquivalence B S hS f hf V).functor.IsEquivalence

/-- The functor `etaleSliceRestriction` preserves finite limits. -/
instance etaleSliceRestriction_preservesFiniteLimits (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    PreservesFiniteLimits (etaleSliceRestriction B S hS f hf V) :=
  inferInstance

/-- The functor `etaleSliceRestriction` preserves finite colimits. -/
instance etaleSliceRestriction_preservesFiniteColimits (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    PreservesFiniteColimits (etaleSliceRestriction B S hS f hf V) :=
  inferInstance

/-- The inverse of the equivalence `etaleSliceRestriction`. -/
abbrev etaleSliceExtension (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :=
  (etaleSliceRestrictionEquivalence B S hS f hf V).inverse

/-- The functor `etaleSliceExtension` is additive. -/
instance etaleSliceExtension_additive (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (etaleSliceExtension B S hS f hf V).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The restriction of a module to the slice of the target at `V`, followed by
`etaleSliceRestriction`, is the restriction of its étale pullback to the slice at `V`. -/
def etaleSliceRestrictionSquare (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V) ⋙
      etaleSliceRestriction B S hS f hf V ≅
      etaleModulePullback.{u, u} B S hS f hf ⋙
        SheafOfModules.overFunctor.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) V :=
  Iso.refl _

/-- The functor `etaleSliceRestriction` maps the structure sheaf to the structure sheaf. -/
def etaleSliceRestrictionUnitIso (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (etaleSliceRestriction B S hS f hf V).obj (SheafOfModules.unit _) ≅
      SheafOfModules.unit _ :=
  Iso.refl _

end Slice

/-! ### Restriction along an étale morphism -/

/-- The functor of small étale sites given by composition with an étale morphism is cocontinuous. -/
instance smallEtaleRingedSitePostcomp_isCocontinuous {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (smallEtaleRingedSitePostcomp B S hS f hf).IsCocontinuous
      (smallEtaleRingedSite B S hS X.1 X.2).J (smallEtaleRingedSite B S hS Y.1 Y.2).J :=
  smallEtalePostcomp_isCocontinuous B S hS f hf

/-! ### Descent along an étale covering -/

section Descent

variable {I : Type} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- Let `{f_i : U_i ⟶ X}` be an étale covering of an algebraic space and `E` in `D(𝒪_X)`. If every
restriction `E|_{U_i}` is perfect, then `E` is perfect. -/
theorem isPerfect_of_isEtaleCovering
    (hcov : IsEtaleCovering B S hS (fun i => (Yi i).1) (fun i => (f i).hom))
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : ∀ i, (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).IsPerfect
      ((etaleModulePullback.{u, u} B S hS (f i) (hcov.etale i)).mapDerivedCategory.obj E)) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E := by
  have : ∀ i, (smallEtaleRingedSitePostcomp B S hS (f i) (hcov.etale i)).IsContinuous
      (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).J (smallEtaleRingedSite B S hS X.1 X.2).J :=
    fun i => smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS (f i) (hcov.etale i)
  refine RingedSite.isPerfect_of_forall_isPerfect_mapDerivedCategory
    (Y := fun i => smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2)
    (fun i => smallEtaleRingedSitePostcomp B S hS (f i) (hcov.etale i))
    (fun i => etaleModulePullback.{u, u} B S hS (f i) (hcov.etale i))
    (fun i W => etaleSliceExtension B S hS (f i) (hcov.etale i) W)
    (coversTop_of_isEtaleCovering B S hS Yi f hcov)
    (fun i W => (etaleSliceExtension B S hS (f i) (hcov.etale i) W).mapIso
        (etaleSliceRestrictionUnitIso B S hS (f i) (hcov.etale i) W).symm ≪≫
      ((etaleSliceRestrictionEquivalence B S hS (f i) (hcov.etale i) W).unitIso.app _).symm)
    (fun i W => (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (etaleSliceRestrictionSquare B S hS (f i) (hcov.etale i) W).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        (etaleSliceRestrictionEquivalence B S hS (f i) (hcov.etale i) W).unitIso.symm ≪≫
      Functor.rightUnitor _)
    E hE

end Descent

end AlgebraicGeometry.Space

end

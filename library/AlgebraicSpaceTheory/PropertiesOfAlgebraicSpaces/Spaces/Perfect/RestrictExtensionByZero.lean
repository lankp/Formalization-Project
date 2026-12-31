/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RestrictExtensionByZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Approximation.OpenSubscheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.Categories.Localization.NatTransMapDerivedCategory
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The restriction of an extension by zero

Let `j : U ⟶ X` and `j_V : V ⟶ X` be étale morphisms of algebraic spaces, and `W = V ×_X U` with the
projections `j_W : W ⟶ V` and `p : W ⟶ U`. The base change map `j_{W!}(E|_W) ⟶ (j_! E)|_V` is an
isomorphism, for modules and for objects of the derived category.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryComp`: the derived functor of a composite of exact
  functors is the composite of the derived functors.
* `AlgebraicGeometry.Space.etaleModulePullbackAdjunction`: the restriction of modules along an étale
  morphism is left adjoint to the direct image.
* `AlgebraicGeometry.Space.restrictExtensionByZeroMap`,
  `AlgebraicGeometry.Space.derivedRestrictExtensionByZeroMap`: the base change maps on modules and
  on the derived category.

## Main results

* `AlgebraicGeometry.Space.isIso_restrictExtensionByZeroMap`,
  `AlgebraicGeometry.Space.isIso_derivedRestrictExtensionByZeroMap`: the base change maps are
  isomorphisms.

## Implementation notes

The functors `j_!` and `j_{W!}` are arbitrary left adjoints of the restrictions. The base change map
is the conjugate of the isomorphism `j^* j_{V*} ≅ p_* j_W^*` under the adjunctions.

## References

* [Stacks Project, Tag 08HA](https://stacks.math.columbia.edu/tag/08HA)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

namespace CategoryTheory

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- The composite of the derived functors of two exact functors lifts the functor on complexes that
their composite induces. -/
instance Functor.liftingMapDerivedCategoryComp (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
      G.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ))
      DerivedCategory.Q⟩

/-- The derived functor of a composite of exact functors is the composite of the derived
functors. -/
def Functor.mapDerivedCategoryComp (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (F ⋙ G).mapDerivedCategory (F.mapDerivedCategory ⋙ G.mapDerivedCategory) (Iso.refl _)

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of modules along an étale morphism is left adjoint to the direct image. -/
def etaleModulePullbackAdjunction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    etaleModulePullback.{u, u} B S hS f hf ⊣ modulePushforward B S hS f :=
  (modulePullbackAdjunction B S hS f).ofNatIsoLeft
    (modulePullbackIsoEtaleModulePullback B S hS f hf)

section BaseChange

variable {U X V W : AlgebraicSpaces B S hS} {j : U ⟶ X} {jV : V ⟶ X} {jW : W ⟶ V} {p : W ⟶ U}
  (sq : IsPullback jW p jV j) (hj : IsEtale B S hS j.hom) (hjV : IsEtale B S hS jV.hom)
  {jShriek : Modules.{u, u} B S hS U.1 U.2 ⥤ Modules.{u, u} B S hS X.1 X.2}
  (adj : jShriek ⊣ etaleModulePullback.{u, u} B S hS j hj)
  {jWShriek : Modules.{u, u} B S hS W.1 W.2 ⥤ Modules.{u, u} B S hS V.1 V.2}
  (adjW : jWShriek ⊣ etaleModulePullback.{u, u} B S hS jW
    (isEtale_of_isPullback B S hS p jW j jV sq.flip hj))

/-- The functor `(j_! -)|_V` is left adjoint to `j^* j_{V*}`. -/
def shriekRestrictAdjunction :
    jShriek ⋙ etaleModulePullback.{u, u} B S hS jV hjV ⊣
      modulePushforward B S hS jV ⋙ etaleModulePullback.{u, u} B S hS j hj :=
  adj.comp (etaleModulePullbackAdjunction B S hS jV hjV)

/-- The functor `j_{W!}(-|_W)` is left adjoint to `p_*(-|_W)`. -/
def restrictShriekAdjunction :
    etaleModulePullback.{u, u} B S hS p
          (isEtale_of_isPullback B S hS jW p jV j sq hjV) ⋙ jWShriek ⊣
      etaleModulePullback.{u, u} B S hS jW
          (isEtale_of_isPullback B S hS p jW j jV sq.flip hj) ⋙ modulePushforward B S hS p :=
  (etaleModulePullbackAdjunction B S hS p
    (isEtale_of_isPullback B S hS jW p jV j sq hjV)).comp adjW

/-- The base change map `j_{W!}(F|_W) ⟶ (j_! F)|_V` of modules for a fibre product `W = V ×_X U`
with `j : U ⟶ X` and `j_V : V ⟶ X` étale. -/
def restrictExtensionByZeroMap :
    etaleModulePullback.{u, u} B S hS p
          (isEtale_of_isPullback B S hS jW p jV j sq hjV) ⋙ jWShriek ⟶
      jShriek ⋙ etaleModulePullback.{u, u} B S hS jV hjV :=
  (conjugateEquiv (shriekRestrictAdjunction B S hS hj hjV adj)
      (restrictShriekAdjunction B S hS sq hj hjV adjW)).symm
    (modulePushforwardEtaleBaseChangeIso B S hS jW p jV j sq hj).inv

/-- For `j : U ⟶ X` and `j_V : V ⟶ X` étale and `W = V ×_X U`, the base change map
`j_{W!}(F|_W) ⟶ (j_! F)|_V` is an isomorphism for every `𝒪_U`-module `F`. -/
@[stacks 08HA "on modules"]
theorem isIso_restrictExtensionByZeroMap :
    IsIso (restrictExtensionByZeroMap B S hS sq hj hjV adj adjW) :=
  conjugateEquiv_symm_iso _ _ _

section Derived

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable [HasSheafify (smallEtaleRingedSite B S hS U.1 U.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS U.1 U.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS X.1 X.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS V.1 V.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS V.1 V.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [jShriek.Additive] [PreservesFiniteLimits jShriek] [PreservesFiniteColimits jShriek]
  [jWShriek.Additive] [PreservesFiniteLimits jWShriek] [PreservesFiniteColimits jWShriek]

/-- The base change map `j_{W!}(E|_W) ⟶ (j_! E)|_V` on derived categories. -/
def derivedRestrictExtensionByZeroMap :
    (etaleModulePullback.{u, u} B S hS p
            (isEtale_of_isPullback B S hS jW p jV j sq hjV)).mapDerivedCategory ⋙
          jWShriek.mapDerivedCategory ⟶
      jShriek.mapDerivedCategory ⋙
        (etaleModulePullback.{u, u} B S hS jV hjV).mapDerivedCategory :=
  (Functor.mapDerivedCategoryComp _ jWShriek).inv ≫
    NatTrans.mapDerivedCategory (restrictExtensionByZeroMap B S hS sq hj hjV adj adjW) ≫
      (Functor.mapDerivedCategoryComp jShriek _).hom

/-- For `j : U ⟶ X` and `j_V : V ⟶ X` étale and `W = V ×_X U`, the base change map
`j_{W!}(E|_W) ⟶ (j_! E)|_V` is an isomorphism for every object `E` of `D(𝒪_U)`. -/
@[stacks 08HA]
theorem isIso_derivedRestrictExtensionByZeroMap :
    IsIso (derivedRestrictExtensionByZeroMap B S hS sq hj hjV adj adjW) := by
  have := isIso_restrictExtensionByZeroMap B S hS sq hj hjV adj adjW
  unfold derivedRestrictExtensionByZeroMap
  infer_instance

end Derived

end BaseChange

end AlgebraicGeometry.Space

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurrying
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The derived internal Hom on a ringed space

For objects `L` and `M` of the derived category of a ringed space `(X, O_X)`, the derived internal
Hom `RSheafHom(L, M)` is represented by the internal Hom complex into a K-injective complex. It is
characterized by `Hom(K, RSheafHom(L, M)) = Hom(K ⊗^L L, M)`. The constructions are those of the
ringed site of opens of `X`.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafHom`: the bifunctor `RSheafHom(-, -)`.
* `DCAG.SheafOfModules.derivedTensor`: the bifunctor `- ⊗^L -`.
* `DCAG.SheafOfModules.derivedSheafHomTensorEquiv`: the bijection
  `Hom(K, RSheafHom(L, M)) = Hom(K ⊗^L L, M)`.

## References

* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- The derived internal Hom `RSheafHom(-, -)` of modules on a ringed space, contravariant in the
first variable. It is reducible since it only abbreviates the bifunctor of the ringed site. -/
@[stacks 08DH "the derived internal Hom"]
abbrev derivedSheafHom :
    (DerivedCategory (StructureSheafModules Rc))ᵒᵖ ⥤
      DerivedCategory (StructureSheafModules Rc) ⥤
        DerivedCategory (StructureSheafModules Rc) :=
  RingedSite.derivedSheafHomBifunctor (ringedSite Rc)

/-- The derived tensor product `- ⊗^L -` of modules on a ringed space. It is reducible since it only
abbreviates the bifunctor of the ringed site. -/
abbrev derivedTensor :
    DerivedCategory (StructureSheafModules Rc) ⥤
      DerivedCategory (StructureSheafModules Rc) ⥤
        DerivedCategory (StructureSheafModules Rc) :=
  derivedTensorProductFunctor (ringedSite Rc)

/-- A K-injective target computes the derived internal hom: `RSheafHom(A, I)` is the class of
the internal Hom complex `SheafHom^•(A, I)`. -/
def derivedSheafHomComparison (A I : CochainComplex (StructureSheafModules Rc) ℤ)
    [hI : I.IsKInjective] :
    ((derivedSheafHom Rc).obj (op (DerivedCategory.Q.obj A))).obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (sheafHomComplex Rc A I).obj :=
  @RingedSite.derivedSheafHomComparison (ringedSite Rc) _ A I hI

/-- The derived internal hom of a ringed space, together with its comparison on K-injective
representatives and the naturality of that comparison in both arguments. -/
def derivedInternalHom : RingedSite.DerivedInternalHom (ringedSite Rc) where
  hom := derivedSheafHom Rc
  homComparison A I hI :=
    @RingedSite.derivedSheafHomComparison (ringedSite Rc) _ A I hI
  homComparison_natural f g :=
    RingedSite.derivedSheafHomComparison_naturality (ringedSite Rc) f g

/-- The morphism `RSheafHom(A, B) ⟶ RSheafHom(A', B')` induced by `a : A' ⟶ A` and `b : B ⟶ B'`. It
is reducible since it only abbreviates the one of the ringed site. -/
abbrev derivedSheafHomMap {A A' B B' : DerivedCategory (StructureSheafModules Rc)}
    (a : A' ⟶ A) (b : B ⟶ B') :
    ((derivedSheafHom Rc).obj (op A)).obj B ⟶ ((derivedSheafHom Rc).obj (op A')).obj B' :=
  RingedSite.derivedSheafHomMap (ringedSite Rc) (derivedInternalHom Rc) a b

/-- The morphism `A ⊗^L B ⟶ A' ⊗^L B'` induced by `a : A ⟶ A'` and `b : B ⟶ B'`. It is reducible
since it only abbreviates the one of the ringed site. -/
abbrev derivedTensorMap {A A' B B' : DerivedCategory (StructureSheafModules Rc)}
    (a : A ⟶ A') (b : B ⟶ B') :
    ((derivedTensor Rc).obj A).obj B ⟶ ((derivedTensor Rc).obj A').obj B' :=
  RingedSite.derivedTensorMap (ringedSite Rc) (canonicalDerivedTensorProduct (ringedSite Rc)) a b

/-- For objects `K`, `L`, `M` of `D(O_X)`, the isomorphism of groups
`Hom(K, RSheafHom(L, M)) ≅ Hom(K ⊗^L L, M)`. -/
@[stacks 08DI]
def derivedSheafHomTensorEquiv (K L M : DerivedCategory (StructureSheafModules Rc)) :
    (K ⟶ ((derivedSheafHom Rc).obj (op L)).obj M) ≃+
      (((derivedTensor Rc).obj K).obj L ⟶ M) :=
  RingedSite.derivedCurryHomEquiv (ringedSite Rc) K L M

end DCAG.SheafOfModules

end

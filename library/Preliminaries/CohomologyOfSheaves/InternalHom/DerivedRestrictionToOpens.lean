/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedRestrictionToOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedCategory.CohomologyOnAnOpenSubspace
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategoryHoms
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The derived internal Hom commutes with restriction to an open

Let `K` and `L` be objects of the derived category of a ringed space `(X, O_X)` and let `U` be an
open. Then `RSheafHom(K|_U, L|_U) ≅ RSheafHom(K, L)|_U`. Both are represented by the internal Hom
complex into a K-injective complex, whose restriction is K-injective. The restriction to the slice
site of opens in `U` agrees with the restriction to the open subspace.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafHomRestrictionIso`: the isomorphism.
* `DCAG.SheafOfModules.derivedRestrictToSubspaceIso`: the comparison of the two restrictions.

## References

* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 08BS](https://stacks.math.columbia.edu/tag/08BS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible]
  CategoryTheory.sheafCompose
  CategoryTheory.Functor.sheafPushforwardContinuous
  ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj'
  PresheafOfModules.pushforward
  PresheafOfModules.pushforward₀
  PresheafOfModules.pushforward₀Obj
  PresheafOfModules.presheaf
  PresheafOfModules.toPresheaf
  PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj
  SheafOfModules.pushforward
  SheafOfModules.overFunctor
  SheafOfModules.toSheaf
  SheafOfModules.forget

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X) (U : Opens X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)]

/-- The restriction of `O_X`-modules to the opens in `U` on derived categories. It is reducible
since it only abbreviates the functor of an exact functor. -/
abbrev derivedRestrict :
    DerivedCategory (StructureSheafModules Rc) ⥤
      DerivedCategory (SheafOfModules.{u} ((structureSheaf Rc).over U)) :=
  (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U).mapDerivedCategory

/-- For objects `K`, `L` of `D(O_X)` and an open `U`, the isomorphism of the restriction of
`RSheafHom(K, L)` to `U` with `RSheafHom(K|_U, L|_U)`. -/
@[stacks 08DL]
def derivedSheafHomRestrictionIso (K L : DerivedCategory (StructureSheafModules Rc)) :
    (derivedRestrict Rc U).obj
        (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op K)).obj L) ≅
      ((RingedSite.derivedSheafHomBifunctor ((ringedSite Rc).over U)).obj
          (op ((derivedRestrict Rc U).obj K))).obj ((derivedRestrict Rc U).obj L) := by
  letI : PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} (Tensor.ringSheaf (ringedSite Rc).O) U) :=
    ‹PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)›
  letI : PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} (Tensor.ringSheaf (ringedSite Rc).O) U) :=
    ‹PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)›
  exact RingedSite.derivedHomRestrictionIso (ringedSite Rc) U K L

/-- The restriction functor along the ringed-site structure sheaf preserves finite limits; the two
structure sheaves agree up to commutativity forgetting. -/
private instance preservesFiniteLimits_overFunctor_ringSheaf :
    PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} (Tensor.ringSheaf (ringedSite Rc).O) U) :=
  ‹PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)›

/-- The restriction functor along the ringed-site structure sheaf preserves finite colimits. -/
private instance preservesFiniteColimits_overFunctor_ringSheaf :
    PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} (Tensor.ringSheaf (ringedSite Rc).O) U) :=
  ‹PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)›

/-- The isomorphism `RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U)` is natural in `L`: restricting the
map `RSheafHom(K, L) ⟶ RSheafHom(K, L')` induced by `g : L ⟶ L'` gives the map induced by `g|_U`. -/
@[stacks 08DL "functoriality in the second variable"]
theorem derivedSheafHomRestrictionIso_natural_right
    {K L L' : DerivedCategory (StructureSheafModules Rc)} (g : L ⟶ L') :
    (derivedRestrict Rc U).map
        (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op K)).map g) ≫
        (derivedSheafHomRestrictionIso Rc U K L').hom =
      (derivedSheafHomRestrictionIso Rc U K L).hom ≫
        ((RingedSite.derivedSheafHomBifunctor ((ringedSite Rc).over U)).obj
          (op ((derivedRestrict Rc U).obj K))).map ((derivedRestrict Rc U).map g) := by
  exact RingedSite.derivedHomRestrictionIso_natural_right (ringedSite Rc) U g

section OpenSubspace

open ExtensionByZeroModules DCAG.Cohomology.OpenSubspace

/-- The functor from modules on the slice site of opens in `U` to modules on the open subspace `U`.
It is an equivalence. -/
def sliceToSubspaceFunctor :
    SheafOfModules.{u} ((structureSheaf Rc).over U) ⥤
      SheafOfModules.{u} (resRing U (structureSheaf Rc)) :=
  (U.sheafOfModulesEquivOver (structureSheaf Rc)).functor

/-- Passing between the two models of `O_U`-modules is additive: it is the identity on the
underlying maps of sheaves. -/
instance sliceToSubspaceFunctor_additive : (sliceToSubspaceFunctor Rc U).Additive :=
  inferInstanceAs (U.sheafOfModulesEquivOver (structureSheaf Rc)).functor.Additive

/-- Passing between the two models of `O_U`-modules preserves finite limits, being one half of
an equivalence of categories. -/
instance sliceToSubspaceFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (sliceToSubspaceFunctor Rc U) :=
  inferInstanceAs
    (PreservesFiniteLimits (U.sheafOfModulesEquivOver (structureSheaf Rc)).functor)

/-- Passing between the two models of `O_U`-modules preserves finite colimits, being one half of
an equivalence of categories. -/
instance sliceToSubspaceFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (sliceToSubspaceFunctor Rc U) :=
  inferInstanceAs
    (PreservesFiniteColimits (U.sheafOfModulesEquivOver (structureSheaf Rc)).functor)

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)] in
/-- The restriction to the slice site followed by the equivalence with modules on the open subspace
is the restriction to the open subspace. -/
theorem overFunctor_comp_sliceToSubspaceFunctor :
    SheafOfModules.overFunctor.{u} (structureSheaf Rc) U ⋙ sliceToSubspaceFunctor Rc U =
      jStar U (structureSheaf Rc) :=
  rfl

/-- The derived restriction to the slice site followed by the equivalence with the open subspace is
induced by the restriction on homotopy categories. -/
def derivedRestrictToSubspaceFactorsh :
    DerivedCategory.Qh ⋙ derivedRestrict Rc U ⋙
        (sliceToSubspaceFunctor Rc U).mapDerivedCategory ≅
      homotopyRestriction (structureSheaf Rc) U :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U).mapDerivedCategoryFactorsh
      (sliceToSubspaceFunctor Rc U).mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (sliceToSubspaceFunctor Rc U).mapDerivedCategoryFactorsh ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso
        (eqToIso (overFunctor_comp_sliceToSubspaceFunctor Rc U)) (ComplexShape.up ℤ))
      DerivedCategory.Qh

/-- The restriction to an open has a right derived functor. -/
instance hasRightDerivedFunctor_homotopyRestriction :
    (homotopyRestriction (structureSheaf Rc) U).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheaf Rc))
        (ComplexShape.up ℤ)) :=
  letI := Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheaf Rc)) (ComplexShape.up ℤ))
    (derivedRestrict Rc U ⋙ (sliceToSubspaceFunctor Rc U).mapDerivedCategory)
    (derivedRestrictToSubspaceFactorsh Rc U)
  Functor.HasRightDerivedFunctor.mk'
    (L := DerivedCategory.Qh)
    (RF := derivedRestrict Rc U ⋙ (sliceToSubspaceFunctor Rc U).mapDerivedCategory)
    (α := (derivedRestrictToSubspaceFactorsh Rc U).inv)

/-- The derived restriction to the slice site followed by the equivalence with the open subspace is
the derived restriction to the open subspace. -/
def derivedRestrictToSubspaceIso
    [(homotopyRestriction (structureSheaf Rc) U).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheaf Rc))
        (ComplexShape.up ℤ))] :
    derivedRestrict Rc U ⋙ (sliceToSubspaceFunctor Rc U).mapDerivedCategory ≅
      derivedRestriction (structureSheaf Rc) U :=
  letI := Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheaf Rc)) (ComplexShape.up ℤ))
    (derivedRestrict Rc U ⋙ (sliceToSubspaceFunctor Rc U).mapDerivedCategory)
    (derivedRestrictToSubspaceFactorsh Rc U)
  Functor.rightDerivedNatIso
    (derivedRestrict Rc U ⋙ (sliceToSubspaceFunctor Rc U).mapDerivedCategory)
    (derivedRestriction (structureSheaf Rc) U)
    (derivedRestrictToSubspaceFactorsh Rc U).inv
    ((homotopyRestriction (structureSheaf Rc) U).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheaf Rc)) (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheaf Rc)) (ComplexShape.up ℤ))
    (Iso.refl _)

end OpenSubspace

end DCAG.SheafOfModules

end

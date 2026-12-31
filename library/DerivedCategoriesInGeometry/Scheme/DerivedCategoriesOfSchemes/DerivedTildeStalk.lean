/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedTildeStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars
public import SchemeTheory.Schemes.Modules.TildeExactness

/-!
# The stalks of the sheaf of a module

Let `A` be a commutative ring and `y` a point of `Spec A`.  The stalk at `y` of the sheaf of an
`A`-module `M` is `𝒪_{Spec A, y} ⊗_A M`, naturally in `M`.  See [Stacks, Tag 01HV].

## Main definitions

* `AlgebraicGeometry.specGermRingHom`: the map `A ⟶ 𝒪_{Spec A, y}`.
* `AlgebraicGeometry.tildeModulesStalkIso`: the isomorphism.

## References

* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u w

namespace ModuleCat

/-- Restriction of scalars along the inverse of a ring isomorphism `e` is extension of scalars
along `e`. -/
def restrictScalarsIsoExtendScalarsOfRingEquiv {T O : Type u} [CommRing T] [CommRing O]
    (e : T ≃+* O) :
    ModuleCat.restrictScalars.{u, u, u} e.symm.toRingHom ≅
      ModuleCat.extendScalars.{u, u, u} e.toRingHom :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u} e.symm).toAdjunction.leftAdjointUniq
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} e.toRingHom)

/-- Equal ring maps have isomorphic extensions of scalars. -/
def extendScalarsFunctorCongr {R S : Type u} [CommRing R] [CommRing S] {f g : R →+* S}
    (h : f = g) :
    ModuleCat.extendScalars.{u, u, u} f ≅ ModuleCat.extendScalars.{u, u, u} g :=
  eqToIso (congrArg ModuleCat.extendScalars.{u, u, u} h)

end ModuleCat

namespace AlgebraicGeometry

variable (A : CommRingCat.{u}) (y : (Spec A).carrier)

/-- The map `A ⟶ 𝒪_{Spec A, y}`, the germ at `y` of a global section. -/
def specGermRingHom : A →+* ToType ((Spec A).presheaf.stalk y) :=
  (((Spec A).presheaf.germ ⊤ y trivial).hom).comp (Scheme.ΓSpecIso A).inv.hom

/-- The map from `A` to the stalk of the sheaf of rings, followed by its identification with the
local ring, is `A ⟶ 𝒪_{Spec A, y}`. -/
theorem ringCatStalkRingEquiv_comp_specStalkRingHom :
    letI := DCAG.RingedSpace.structureStalkCommRing (Spec A).toRingedSpace y
    ((ringCatStalkRingEquiv y).toRingHom).comp (DCAG.TildeStalk.specStalkRingHom A y) =
      specGermRingHom A y := by
  ext a
  exact SemilinearStalk.commStalkRingEquiv_germ (Spec A).presheaf y ⊤ trivial _

/-- Extension of scalars to the stalk of the sheaf of rings, read over the local ring, is extension
of scalars along `A ⟶ 𝒪_{Spec A, y}`. -/
def tildeStalkBaseChangeIso :
    letI := DCAG.RingedSpace.structureStalkCommRing (Spec A).toRingedSpace y
    DCAG.TildeStalk.tildeStalkBaseChange A y ⋙
        ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv y).symm.toRingHom ≅
      ModuleCat.extendScalars.{u, u, u} (specGermRingHom A y) :=
  letI := DCAG.RingedSpace.structureStalkCommRing (Spec A).toRingedSpace y
  Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsIsoExtendScalarsOfRingEquiv.{u}
      (ringCatStalkRingEquiv y)) ≪≫
    (ModuleCat.extendScalarsComp.{u, u} (DCAG.TildeStalk.specStalkRingHom A y)
      (ringCatStalkRingEquiv y).toRingHom).symm ≪≫
    ModuleCat.extendScalarsFunctorCongr.{u} (ringCatStalkRingEquiv_comp_specStalkRingHom A y)

/-- The stalk at `y` of the sheaf of an `A`-module `M` is `𝒪_{Spec A, y} ⊗_A M`, naturally in `M`.
-/
def tildeModulesStalkIso :
    tilde.functor A ⋙ DCAG.ModuleSkyscraper.modulesStalkFunctor (Spec A) y ≅
      ModuleCat.extendScalars.{u, u, u} (specGermRingHom A y) :=
  Functor.isoWhiskerLeft (tilde.functor A)
      (AlgebraicGeometry.restrictScalarsStalkFunctorIso (X := Spec A) y).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DCAG.TildeStalk.tildeStalkFunctorIso A y) _ ≪≫
    tildeStalkBaseChangeIso A y

end AlgebraicGeometry

end

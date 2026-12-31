/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/ExtFinitenessLeray.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.HypercohomologyOverABase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.FilteredComplexSpectralSequence.HypercohomologySpectralSequence
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# Derived global sections over a base ring and derived direct images

Let `f : X ⟶ Spec A` be a scheme over a commutative ring `A`.  Then `RΓ(X, -) ≅ RΓ(Spec A, Rf_* -)`
as functors `D(𝒪_X) ⥤ D(A)`.

## Main definitions

* `AlgebraicGeometry.derivedPreimageSectionsBaseIso`: `RΓ(X, -)` over `A` in terms of derived
  sections over `f⁻¹(Spec A)`.
* `AlgebraicGeometry.derivedGlobalSectionsOverPushforwardIso`: the isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.DerivedSectionsLeray
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward)

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-! ### Composites on homotopy categories -/

section Generic

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

/-- Let `P ⋙ G ≅ H` with `G` exact.  The functors `K(C) ⥤ D(E)` induced by `P` followed by `G`, and
by `H`, are isomorphic. -/
def homotopyCompBaseIso (P : C ⥤ D) [P.Additive] (G : D ⥤ E) [G.Additive]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    (H : C ⥤ E) [H.Additive] (e : P ⋙ G ≅ H) :
    (P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙ G.mapDerivedCategory ≅
      H.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (P.mapHomotopyCategory (ComplexShape.up ℤ))
      G.mapDerivedCategoryFactorsh ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)) DerivedCategory.Qh

end Generic

/-! ### Derived sections on the source -/

/-- The derived sections over `f⁻¹(Spec A)`, as a functor to `D(A)`, are `RΓ(X, -)`. -/
def derivedPreimageSectionsBaseIso :
    derivedPreimageSections f.toLRSHom.toShHom ⊤ ⋙
        (ModuleCat.restrictScalars
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategory ≅
      (homotopyBaseSections f).totalRightDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
          (ComplexShape.up ℤ)) := by
  haveI := DCAG.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp
    (homotopyPreimageSections f.toLRSHom.toShHom ⊤)
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategory
  exact Functor.rightDerivedNatIso _ _
    (DCAG.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit
      (homotopyPreimageSections f.toLRSHom.toShHom ⊤)
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategory)
    ((homotopyBaseSections f).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
        (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ))
    (homotopyCompBaseIso (preimageSections f.toLRSHom.toShHom ⊤)
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)
      (baseSections f) (Iso.refl _))

/-! ### Derived sections on the base -/

/-- The derived sections over the whole of `Spec A`, as a functor to `D(A)`, are `RΓ(Spec A, -)`.
-/
def derivedSectionsBaseIso :
    derivedSectionsOverOpen (Spec (CommRingCat.of A)).toRingedSpace ⊤ ⋙
        (ModuleCat.restrictScalars
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategory ≅
      (homotopyBaseSections (𝟙 (Spec (CommRingCat.of A)))).totalRightDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso
          (SheafOfModules.{u} (structureSheafRing (Spec (CommRingCat.of A)).toRingedSpace))
          (ComplexShape.up ℤ)) := by
  haveI := DCAG.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp
    (homotopySectionsOverOpen (Spec (CommRingCat.of A)).toRingedSpace ⊤)
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategory
  exact Functor.rightDerivedNatIso _ _
    (DCAG.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit
      (homotopySectionsOverOpen (Spec (CommRingCat.of A)).toRingedSpace ⊤)
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategory)
    ((homotopyBaseSections (𝟙 (Spec (CommRingCat.of A)))).totalRightDerivedUnit
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (structureSheafRing (Spec (CommRingCat.of A)).toRingedSpace))
        (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso
      (SheafOfModules.{u} (structureSheafRing (Spec (CommRingCat.of A)).toRingedSpace))
      (ComplexShape.up ℤ))
    (homotopyCompBaseIso (sectionsOverOpen (Spec (CommRingCat.of A)).toRingedSpace ⊤)
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)
      (baseSections (𝟙 (Spec (CommRingCat.of A)))) (Iso.refl _))

/-! ### The isomorphism -/

/-- For a scheme `f : X ⟶ Spec A` over `A`, `RΓ(X, -) ≅ RΓ(Spec A, Rf_* -)` as functors `D(𝒪_X) ⥤
D(A)`. -/
def derivedGlobalSectionsOverPushforwardIso :
    derivedGlobalSectionsOver f ≅
      derivedPushforwardModules f ⋙
        derivedGlobalSectionsOver (𝟙 (Spec (CommRingCat.of A))) :=
  (derivedPreimageSectionsBaseIso f).symm ≪≫
    Functor.isoWhiskerRight
      (derivedSectionsPushforwardIso f.toLRSHom.toShHom ⊤).symm
      (ModuleCat.restrictScalars
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (derivedPushforward f.toLRSHom.toShHom)
      (derivedSectionsBaseIso (A := A))

end AlgebraicGeometry

end

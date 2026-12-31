/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/ExtFinitenessAffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DegreeZeroCohomology
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness

/-!
# Finiteness of derived global sections over an affine Noetherian base

Let `A` be a Noetherian ring and `N` an object of `D(𝒪_{Spec A})` with quasi-coherent cohomology
sheaves whose sheaf `H⁰(N)` is coherent. Then `H⁰(RΓ(Spec A, N))` is a finite `A`-module.

## Main results

* `DCAG.AlgebraicGeometry.ProperSupportCoherent.moduleFinite_moduleSpecΓ_of_isCoherent`: the global
  sections of a coherent module on `Spec A` are finite over `A`.
* `DCAG.AlgebraicGeometry.ProperSupportCoherent.moduleFinite_homologyZero_derivedGlobalSections`:
  the statement above.

## Implementation notes

[Stacks, Tag 06Z0] is needed for the standard model of the derived category; the library states it
for the locally small one.

## References

* [Stacks Project, Tag 0D0D](https://stacks.math.columbia.edu/tag/0D0D)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### The degree-zero clause of Stacks 06Z0 at the standard model -/

section Affine

variable (R : CommRingCat.{u})

/-- The functor `E ↦ Γ(Spec R, Hⁿ(E))` on the complexes with quasi-coherent cohomology. -/
private abbrev qcohHomologySections (n : ℤ) :
    (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory ⥤
      ModuleCat.{u} R :=
  (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ⋙
      DerivedCategory.homologyFunctor (Spec R).Modules n ⋙ globalSectionsOver (𝟙 (Spec R))

/-- `Γ(Spec R, Hⁿ(M~)) ≅ Hⁿ(M)`, naturally in the complex `M` of `R`-modules. -/
private def derivedTildeHomologyGlobalSectionsIsoStandardAux (n : ℤ) :
    DerivedCategory.Q ⋙ (derivedTilde R ⋙ qcohHomologySections R n) ≅
      DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} R) n :=
  Functor.isoWhiskerLeft DerivedCategory.Q (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedTildeFactors R)
      (DerivedCategory.homologyFunctor (Spec R).Modules n ⋙ globalSectionsOver (𝟙 (Spec R))) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ))
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors (Spec R).Modules n)
          (globalSectionsOver (𝟙 (Spec R)))) ≪≫
    tildeHomologyGlobalSectionsIso R n ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).symm

/-- `Γ(Spec R, Hⁿ(M~)) ≅ Hⁿ(M)`, naturally in `M ∈ D(R)`. -/
private def derivedTildeHomologyGlobalSectionsIsoStandard (n : ℤ) :
    derivedTilde R ⋙ qcohHomologySections R n ≅
      DerivedCategory.homologyFunctor (ModuleCat.{u} R) n :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ (derivedTilde R ⋙ qcohHomologySections R n))
    (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} R) n) _ _
    (h₁ := Localization.Lifting.compLeft _ _ _) (h₂ := Localization.Lifting.compLeft _ _ _)
    (derivedTildeHomologyGlobalSectionsIsoStandardAux R n)

/-- `Hⁿ(RΓ(Spec R, E)) ≅ Γ(Spec R, Hⁿ(E))`, naturally in `E ∈ D_QCoh(𝒪_{Spec R})` ([Stacks, Tag
06Z0]). -/
private def homologyDerivedGlobalSectionsIsoStandard (n : ℤ) :
    derivedGlobalSectionsQuasicoherent R ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} R) n ≅
      qcohHomologySections R n :=
  Functor.isoWhiskerLeft (derivedGlobalSectionsQuasicoherent R)
      (derivedTildeHomologyGlobalSectionsIsoStandard R n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (asIso (derivedTildeQuasicoherentAdjunction R).counit) _ ≪≫
    Functor.leftUnitor _

end Affine

/-! ### Finiteness over the base ring -/

/-- The global sections of a coherent module on the spectrum of a Noetherian ring `A` are a finite
`A`-module. -/
theorem moduleFinite_moduleSpecΓ_of_isCoherent {A : Type u} [CommRing A] [IsNoetherianRing A]
    (M : (Spec (CommRingCat.of A)).Modules) (hM : M.IsCoherent) :
    Module.Finite A (AlgebraicGeometry.moduleSpecΓFunctor.obj M) := by
  obtain ⟨hqc, hft⟩ := CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M
  exact (AlgebraicGeometry.tilde_isFiniteType_iff
      (AlgebraicGeometry.moduleSpecΓFunctor.obj M)).mp
    (hft.of_iso (asIso M.fromTildeΓ).symm)

/-- Let `A` be a Noetherian ring and `N ∈ D(𝒪_{Spec A})` with quasi-coherent cohomology sheaves. If
`H⁰(N)` is coherent, then `H⁰(RΓ(Spec A, N))` is a finite `A`-module. -/
theorem moduleFinite_homologyZero_derivedGlobalSections
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (N : DerivedCategory (Spec (CommRingCat.of A)).Modules)
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of A)).Modules i).obj
      N).IsQuasicoherent)
    (hcoh : ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of A)).Modules 0).obj
      N).IsCoherent) :
    Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
      ((derivedGlobalSectionsOver (𝟙 (Spec (CommRingCat.of A)))).obj N)) := by
  let E : (DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf)).FullSubcategory :=
    ⟨N, fun i ↦ hqc i⟩
  have hfin : Module.Finite A (AlgebraicGeometry.moduleSpecΓFunctor.obj
      ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of A)).Modules 0).obj
        ((DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
          (SheafOfModules.isQuasicoherent
            (Spec (CommRingCat.of A)).ringCatSheaf)).ι.obj E))) :=
    moduleFinite_moduleSpecΓ_of_isCoherent _ hcoh
  exact Module.Finite.equiv
    (((moduleSpecΓIsoGlobalSectionsOver (CommRingCat.of A)).app _ ≪≫
      ((homologyDerivedGlobalSectionsIsoStandard (CommRingCat.of A) 0).app E).symm).toLinearEquiv)

end DCAG.AlgebraicGeometry.ProperSupportCoherent

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/ModuleStalkOverTorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Comma.Over.EssentiallySmall
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.RingIso
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.EssentiallySmall
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Density
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismCriteria
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Point.ModuleStalkOver
public import Preliminaries.SitesAndSheaves.Point.UniverseChange
public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.SheafSectionEssentiallySmall
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk

/-!
# Tor amplitude of a stalk at a point of a localized site

Let `(C, O)` be a ringed site, `Φ` a point of it, `V` an object of `C` and `q` an element of the
fibre `Φ(V)`. Then `q` defines a point `Φ.over q` of the localized site `C/V`. A complex of
`O`-modules has Tor amplitude in `[a, b]` at `Φ` if and only if its restriction to `C/V` has it at
`Φ.over q`.

## Main results

* `DCAG.TorAmplitude.hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff`: restriction of scalars
  along an isomorphism of rings does not change the Tor amplitude.
* `DCAG.hasTorAmplitudeCanonical_sheafModuleFiber_over_iff`: the statement on stalks.

## References

* [Stacks Project, Tag 04H2](https://stacks.math.columbia.edu/tag/04H2)
* [Stacks Project, Tag 0DJJ](https://stacks.math.columbia.edu/tag/0DJJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w d

namespace DCAG.TorAmplitude

/-- Isomorphic objects of `D(R)` have the same Tor amplitude. -/
theorem hasTorAmplitudeCanonical_iff_of_iso {R : Type u} [CommRing R]
    {E F : letI := HasDerivedCategory.standard (ModuleCat.{u} R); DerivedCategory (ModuleCat.{u} R)}
    (e : letI := HasDerivedCategory.standard (ModuleCat.{u} R); E ≅ F) (a b : ℤ) :
    HasTorAmplitudeCanonical R E a b ↔ HasTorAmplitudeCanonical R F a b :=
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  ⟨BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b,
    BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e.symm a b⟩

/-- Restriction of scalars along the identity of `Λ` does not change the class of a complex in
`D(Λ)`. -/
def restrictScalarsReflMapDerivedCategoryObjIso {Λ : Type u} [CommRing Λ]
    (N : CochainComplex (ModuleCat.{u} Λ) ℤ) :
    letI := HasDerivedCategory.standard (ModuleCat.{u} Λ)
    (ModuleCat.restrictScalars.{u} (RingEquiv.refl Λ).toRingHom).mapDerivedCategory.obj
      (DerivedCategory.Q.obj N) ≅ DerivedCategory.Q.obj N :=
  letI := HasDerivedCategory.standard (ModuleCat.{u} Λ)
  (ModuleCat.restrictScalars.{u} (RingEquiv.refl Λ).toRingHom).mapDerivedCategoryFactors.app N ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ ModuleCat.restrictScalarsId'App (RingEquiv.refl Λ).toRingHom rfl (N.X i))
      (fun i j _ ↦ (ModuleCat.restrictScalarsId'App_hom_naturality
        (RingEquiv.refl Λ).toRingHom rfl (N.d i j)).symm))

/-- Let `e : Λ ≃ R` be an isomorphism of rings. A complex of `R`-modules has Tor amplitude in
`[a, b]` over `R` if and only if it has it over `Λ`. -/
theorem hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff {Λ R : Type u} [CommRing Λ]
    [CommRing R] (e : Λ ≃+* R) (N : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) :
    letI := HasDerivedCategory.standard (ModuleCat.{u} R)
    letI := HasDerivedCategory.standard (ModuleCat.{u} Λ)
    HasTorAmplitudeCanonical R (DerivedCategory.Q.obj N) a b ↔
      HasTorAmplitudeCanonical Λ (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars.{u} e.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj N)) a b := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let := HasDerivedCategory.standard (ModuleCat.{u} Λ)
  let i := (ModuleCat.restrictScalars.{u} e.toRingHom).mapDerivedCategoryFactors.app N
  constructor
  · intro h
    exact hasTorAmplitudeCanonical_of_restrictScalars_iso (RingEquiv.refl Λ) e
      (restrictScalarsReflMapDerivedCategoryObjIso _ ≪≫ i.symm) a b h
  · intro h
    exact hasTorAmplitudeCanonical_of_restrictScalars_iso e (RingEquiv.refl Λ)
      (i ≪≫ (restrictScalarsReflMapDerivedCategoryObjIso _).symm) a b h

end DCAG.TorAmplitude

namespace DCAG

open DCAG.TorAmplitude

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) {V : C} (q : Φ.fiber.obj V) (O : Sheaf J CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over V).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify (J.over V) AddCommGrpCat.{w}] [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The stalk at `Φ.over q` of the restriction to `C/V` of a complex of `O`-modules, as a complex
over the stalk of `O` at `Φ`, is the stalk of the complex at `Φ`. -/
def sheafModuleFiberOverComplexIso
    (M : CochainComplex (SheafOfModules.{w} (commRingSheafToRingSheaf O)) ℤ) :
    ((ModuleCat.restrictScalars.{w} (ringStalkOverEquiv Φ q O).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((sheafModuleFiberOfCommRing (Φ.over q) (O.over V)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) ≅
      ((sheafModuleFiberOfCommRing Φ O).mapHomologicalComplex (ComplexShape.up ℤ)).obj M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (sheafModuleFiberOverIso Φ q O).app (M.X i))
    (fun i j _ ↦ ((sheafModuleFiberOverIso Φ q O).hom.naturality (M.d i j)).symm)

/-- The stalk at `Φ.over q` of the restriction to `C/V` of a complex of `O`-modules has Tor
amplitude in `[a, b]` if and only if the stalk of the complex at `Φ` has it. -/
theorem hasTorAmplitudeCanonical_sheafModuleFiber_over_iff
    (M : CochainComplex (SheafOfModules.{w} (commRingSheafToRingSheaf O)) ℤ) (a b : ℤ) :
    letI := HasDerivedCategory.standard
      (ModuleCat.{w} (((Φ.over q).presheafFiber (A := CommRingCat.{w})).obj (O.over V).obj))
    letI := HasDerivedCategory.standard
      (ModuleCat.{w} ((Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj))
    HasTorAmplitudeCanonical (((Φ.over q).presheafFiber (A := CommRingCat.{w})).obj (O.over V).obj)
        (DerivedCategory.Q.obj
          (((sheafModuleFiberOfCommRing (Φ.over q) (O.over V)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj
            (((SheafOfModules.overFunctor (commRingSheafToRingSheaf O) V).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj M))) a b ↔
      HasTorAmplitudeCanonical ((Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj)
        (DerivedCategory.Q.obj
          (((sheafModuleFiberOfCommRing Φ O).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
        a b := by
  let := HasDerivedCategory.standard
    (ModuleCat.{w} (((Φ.over q).presheafFiber (A := CommRingCat.{w})).obj (O.over V).obj))
  let := HasDerivedCategory.standard
    (ModuleCat.{w} ((Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj))
  exact (hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff (ringStalkOverEquiv Φ q O) _ a
    b).trans
    (hasTorAmplitudeCanonical_iff_of_iso
      (DerivedCategory.Q.mapIso (sheafModuleFiberOverComplexIso Φ q O M)) a b)

end DCAG

end

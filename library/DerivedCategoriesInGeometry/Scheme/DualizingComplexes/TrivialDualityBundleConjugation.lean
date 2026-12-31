/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDualityBundleConjugation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomPerfectTensor
public import Preliminaries.DerivedCategories.PrecompQuotient
public import Preliminaries.DifferentialGradedAlgebra.Dualizing.BaseRingAbsoluteTensorNatural
public import Preliminaries.DifferentialGradedAlgebra.Module.AbsoluteTensorModuleExtTotalBase
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings

/-!
# Tensor products with differential graded bimodules and change of rings

Let `f : R ⟶ A` be a homomorphism of commutative rings and `M` a differential graded
`(R, A)`-bimodule, where `R` and `A` are in degree zero. The functor `K ↦ K ⊗ M : D(R) ⥤ D(A)` of
differential graded modules is the functor `K ↦ K ⊗ L` for the complex `L` of homogeneous components
of `M`.

## Main definitions

* `Dualizing.derivedTensorBimoduleFunctorIsoCanonical`: the isomorphism of the two functors.

## Main results

* `Dualizing.quasiIso_eq_inverseImage_degreeZeroTotal`: a morphism of complexes is a
  quasi-isomorphism if and only if the morphism of differential graded modules is one.

## References

* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.DerivedTensor
open DifferentialGraded DifferentialGradedModule

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace Dualizing

/-! ### Complexes and differential graded modules -/

section Localizer

variable (R : Type u) [CommRing R]

/-- A morphism of complexes of `R`-modules is a quasi-isomorphism if and only if the morphism of
differential graded modules is one. -/
theorem quasiIso_eq_inverseImage_degreeZeroTotal :
    HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ) =
      ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).inverseImage
          (degreeZeroComponentFunctor R R)).inverseImage (degreeZeroTotalFunctor R R) := by
  ext K L φ
  exact ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).arrow_mk_iso_iff
    (Arrow.isoMk (degreeZeroComplexNatIso.app K) (degreeZeroComplexNatIso.app L)
      (degreeZeroComplexNatIso.hom.naturality φ).symm)).symm

/-- The functor from complexes of `R`-modules to differential graded modules over `R` is an
equivalence. -/
instance degreeZeroTotalFunctor_isEquivalence :
    (degreeZeroTotalFunctor R R).IsEquivalence :=
  inferInstanceAs (degreeZeroEquivalence (R := R) (A := R)).inverse.IsEquivalence

/-- The functor from complexes of `R`-modules to differential graded modules over `R` as a morphism
of localizers for the quasi-isomorphisms. -/
def degreeZeroTotalLocalizerMorphism :
    LocalizerMorphism (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
      ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).inverseImage
        (degreeZeroComponentFunctor R R)) :=
  LocalizerMorphism.ofEq (quasiIso_eq_inverseImage_degreeZeroTotal R)

/-- The functor of `degreeZeroTotalLocalizerMorphism R` is an equivalence. -/
instance : (degreeZeroTotalLocalizerMorphism R).functor.IsEquivalence :=
  degreeZeroTotalFunctor_isEquivalence R

/-- The quasi-isomorphisms of complexes are the inverse image of those of differential graded
modules. -/
instance : (degreeZeroTotalLocalizerMorphism R).IsInduced :=
  ⟨(quasiIso_eq_inverseImage_degreeZeroTotal R).symm⟩

/-- The morphism of localizers `degreeZeroTotalLocalizerMorphism R` is a localized equivalence. -/
instance : (degreeZeroTotalLocalizerMorphism R).IsLocalizedEquivalence :=
  LocalizerMorphism.isLocalizedEquivalence_of_isInduced _

end Localizer

/-! ### The tensor product -/

variable {R A : Type u} [CommRing R] [CommRing A]

/-- The counit of the functor `K ↦ K ⊗ M` from the derived category of differential graded modules
over `R` to `D(A)`. -/
def degreeZeroTensorCounit [Algebra R A]
    (M : Bimodule (baseAlgebra R) (DifferentialGradedAlgebra.degreeZero R A)) :
    (toHomotopyCategory (baseAlgebra R) ⋙ (DifferentialGradedModule.quasiIsomorphisms
      (baseAlgebra R)).Q) ⋙
        Bimodule.derivedTensorFunctor M ⋙
          (degreeZeroDerivedEquivalence (R := R) (A := A)).functor ⟶
      toHomotopyCategory (baseAlgebra R) ⋙ Bimodule.tensorFunctorToDerivedCategory M ⋙
        (degreeZeroDerivedEquivalence (R := R) (A := A)).functor :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ ((Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Bimodule.derivedTensorFunctorCounit M) _)

/-- The functor `K ↦ K ⊗ M` on differential graded modules is a left derived functor for the
quasi-isomorphisms of underlying complexes. -/
theorem isLeftDerivedFunctor_degreeZeroTensorCounit [Algebra R A]
    (M : Bimodule (baseAlgebra R) (DifferentialGradedAlgebra.degreeZero R A)) :
    have : (toHomotopyCategory (baseAlgebra R) ⋙
        (DifferentialGradedModule.quasiIsomorphisms (baseAlgebra R)).Q).IsLocalization
          ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).inverseImage
            (degreeZeroComponentFunctor R R)) := degreeZero_localization (R := R) (A := R)
    (Bimodule.derivedTensorFunctor M ⋙
      (degreeZeroDerivedEquivalence (R := R) (A := A)).functor).IsLeftDerivedFunctor
        (degreeZeroTensorCounit M)
        ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).inverseImage
          (degreeZeroComponentFunctor R R)) := by
  have : (toHomotopyCategory (baseAlgebra R) ⋙
      (DifferentialGradedModule.quasiIsomorphisms (baseAlgebra R)).Q).IsLocalization
        ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).inverseImage
          (degreeZeroComponentFunctor R R)) := degreeZero_localization (R := R) (A := R)
  have := Functor.isLeftDerivedFunctor_comp_of_resolutions
    (DifferentialGradedModule.quasiIsomorphisms (baseAlgebra R))
    (Bimodule.derivedTensorFunctorCounit M)
    (degreeZeroDerivedEquivalence (R := R) (A := A)).functor
    (exists_resolution_map_bijective (baseAlgebra R))
  exact Functor.isLeftDerivedFunctor_precomp_whiskering (toHomotopyCategory (baseAlgebra R)) _ _
    (DifferentialGradedModule.quasiIsomorphisms (baseAlgebra R)) _

/-- On complexes of `R`-modules the tensor product with `M` is the tensor product with the complex
of homogeneous components of `M`. -/
def degreeZeroTotalTensorIso (f : R →+* A) :
    letI := f.toAlgebra
    ∀ M : Bimodule (baseAlgebra R) (DifferentialGradedAlgebra.degreeZero R A),
      degreeZeroTotalFunctor R R ⋙ toHomotopyCategory (baseAlgebra R) ⋙
          Bimodule.tensorFunctorToDerivedCategory M ⋙
            (degreeZeroDerivedEquivalence (R := R) (A := A)).functor ≅
        (extendScalarsLarge.{u, u, u} f ⋙
          tensorRightLarge.{u, u} (degreeZeroComplex M.rightModule)) ⋙ DerivedCategory.Q :=
  letI := f.toAlgebra
  fun M ↦ Functor.isoWhiskerLeft (degreeZeroTotalFunctor R R)
      (Functor.isoWhiskerRight (DifferentialGraded.Bimodule.tensorCompFunctorQuotientIso M).symm
          ((DifferentialGradedModule.quasiIsomorphisms (DifferentialGradedAlgebra.degreeZero R A)).Q
            ⋙
            (degreeZeroDerivedEquivalence (R := R) (A := A)).functor) ≪≫
        Functor.isoWhiskerLeft (Bimodule.tensorCompFunctor M) degreeZeroDerivedComponentIso) ≪≫
    Functor.isoWhiskerLeft (degreeZeroTotalFunctor R R)
      (Functor.isoWhiskerRight
        (baseAbsBalanceNatIso (DifferentialGradedAlgebra.degreeZero R A) M)
        (degreeZeroComponentFunctor R A ⋙ DerivedCategory.Q)) ≪≫
    Functor.isoWhiskerRight (absExtTensorRightTotalNatIso f M.rightModule) DerivedCategory.Q

/-- The functor `K ↦ K ⊗ M : D(R) ⥤ D(A)` for a differential graded `(R, A)`-bimodule `M` is the
functor `K ↦ K ⊗ L` for the complex `L` of homogeneous components of `M`. -/
def derivedTensorBimoduleFunctorIsoCanonical (f : R →+* A) :
    letI := f.toAlgebra
    ∀ M : Bimodule (baseAlgebra R) (DifferentialGradedAlgebra.degreeZero R A),
      derivedTensorBimoduleFunctor M ≅
        (canonicalDerivedTensorChangeOfRings.{u, u, u} f
          (degreeZeroComplex M.rightModule)).F := by
  letI := f.toAlgebra
  intro M
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)
  let Φ := degreeZeroTotalLocalizerMorphism R
  let L := toHomotopyCategory (baseAlgebra R) ⋙ (quasiIsomorphisms (baseAlgebra R)).Q
  have : L.IsLocalization (W.inverseImage (degreeZeroComponentFunctor R R)) :=
    degreeZero_localization (R := R) (A := R)
  have := isLeftDerivedFunctor_degreeZeroTensorCounit M
  let iso : Φ.functor ⋙ L ≅ DerivedCategory.Q ⋙
      (degreeZeroDerivedEquivalence (R := R) (A := R)).inverse :=
    (degreeZeroDerivedFactorization (R := R) (A := R)).symm
  let α := Functor.whiskerLeft DerivedCategory.Q (𝟙 (derivedTensorBimoduleFunctor M)) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight iso.inv _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft Φ.functor (degreeZeroTensorCounit M) ≫
    (degreeZeroTotalTensorIso f M).hom
  have : (derivedTensorBimoduleFunctor M).IsLeftDerivedFunctor α W :=
    (Φ.isLeftDerivedFunctor_iff_precomp DerivedCategory.Q L _ iso α (degreeZeroTensorCounit M)
      (degreeZeroTotalTensorIso f M) (Iso.refl _) rfl).mp inferInstance
  let T := canonicalDerivedTensorChangeOfRings.{u, u, u} f (degreeZeroComplex M.rightModule)
  have := Functor.IsLeftDerivedFunctor.isRightKanExtension (derivedTensorBimoduleFunctor M) α W
  have := Functor.IsLeftDerivedFunctor.isRightKanExtension T.F T.directCounit W
  exact Functor.rightKanExtensionUnique _ α T.F T.directCounit

/-- The functors `K ↦ K ⊗ M` and `K ↦ K ⊗ L` of `derivedTensorBimoduleFunctorIsoCanonical` are
isomorphic. -/
theorem nonempty_derivedTensorBimoduleFunctor_iso_canonical (f : R →+* A) :
    letI := f.toAlgebra
    ∀ M : Bimodule (baseAlgebra R) (DifferentialGradedAlgebra.degreeZero R A),
      Nonempty (derivedTensorBimoduleFunctor M ≅
        (canonicalDerivedTensorChangeOfRings.{u, u, u} f
          (degreeZeroComplex M.rightModule)).F) := by
  let := f.toAlgebra
  exact fun M ↦ ⟨derivedTensorBimoduleFunctorIsoCanonical f M⟩

end Dualizing

end

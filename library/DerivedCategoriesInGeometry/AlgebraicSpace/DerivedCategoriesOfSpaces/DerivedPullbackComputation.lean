/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/DerivedPullbackComputation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Computing derived pullbacks of modules on algebraic spaces

The derived pullback `Lf^*` of `𝒪`-modules along a morphism of algebraic spaces ([Stacks, Tag 06YY])
is computed on a representing complex when `f` is étale, and for a morphism of schemes on a K-flat
complex with flat terms.

## Main results

* `AlgebraicGeometry.Space.nonempty_smallEtaleDerivedModulePullback_iso_etaleModulePullback`: along
  an étale morphism `f`, `Lf^*` of the class of a complex `K` is the class of its étale restriction
  `f^*K` ([Stacks, Tag 03LW]).
* `nonempty_smallEtaleDerivedModulePullback_representedAssociatedModule_iso`: let `ε^*` be the
  functor that sends a module on a scheme `T` to the associated module on the small étale site of
  the algebraic space `h_T` represented by `T` ([Stacks, Tag 03DU]).  Along the morphism `h_{T'} ⟶
  h_T` represented by a morphism `g : T' ⟶ T` of the big fppf site, `Lh^*` commutes with `ε^*` on
  K-flat complexes with flat terms.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For an étale `f : Y ⟶ X` and a complex `K` of `𝒪_X`-modules, `Lf^*` of the class of `K` is the
class of the étale restriction `f^*K`. -/
theorem nonempty_smallEtaleDerivedModulePullback_iso_etaleModulePullback
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) :
    Nonempty ((smallEtaleDerivedModulePullback B S hS f).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((etaleModulePullback B S hS f hf).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
  ⟨(smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).app _ ≪≫
    (etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategoryFactors.app K⟩

/-- Let `g : T' ⟶ T` be a morphism of the big fppf site, `h` the morphism of represented algebraic
spaces and `r` the underlying morphism of schemes, and let `K` be a K-flat complex with flat
terms of `𝒪_T`-modules. Then `Lh^*` of the class of `ε^*K` is the class of `ε^*(r^*K)`. -/
theorem nonempty_smallEtaleDerivedModulePullback_representedAssociatedModule_iso
    {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (K : CochainComplex (SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace)) ℤ)
    (hK : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex
      ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace K)
    (hKf : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
      (O := ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace.sheaf) (K.X i)) :
    haveI := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
      (representedSpaceMap B S hS g)
    Nonempty ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj
        (DerivedCategory.Q.obj (((representedAssociatedModule B S hS T
          (isAlgebraicSpace_yoneda B S hS T)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj (((representedAssociatedModule B S hS T'
          (isAlgebraicSpace_yoneda B S hS T')).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((RingedSpaceModuleAdjunction.modulePullback
          ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K))) := by
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
    (representedSpaceMap B S hS g)
  have := modulePullback_representedSpaceMap_preservesZeroMorphisms B S hS g
  have := pullbackModules_representedSpaceMap_preservesZeroMorphisms B S hS g
  let M := ((representedAssociatedModule B S hS T
    (isAlgebraicSpace_yoneda B S hS T)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let e₁ : ((smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)
      ).toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj M ≅
      ((modulePullback B S hS (representedSpaceMap B S hS g)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (pullbackModulesIsoModulePullback B S hS
        (representedSpaceMap B S hS g)).app (M.X i))
      (fun i j _ ↦ ((pullbackModulesIsoModulePullback B S hS
        (representedSpaceMap B S hS g)).hom.naturality (M.d i j)).symm)
  let e₂ : ((Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ≅ (((RingedSpaceModuleAdjunction.modulePullback
        ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (DCAG.ProjectiveBundleQuotients.pullbackIso
        ((BigFppfOver.toScheme B S hS).map g)).app (K.X i))
      (fun i j _ ↦ ((DCAG.ProjectiveBundleQuotients.pullbackIso
        ((BigFppfOver.toScheme B S hS).map g)).hom.naturality (K.d i j)).symm)
  exact ⟨derivedPullbackObjIsoOfIsKFlat B S hS (representedSpaceMap B S hS g) M
      (isKFlat_representedAssociatedModule B S hS T K ⟨hK, hKf⟩) ≪≫
    DerivedCategory.Q.mapIso (e₁ ≪≫ representedAssociatedModulePullbackComplexIso B S hS g K ≪≫
      ((representedAssociatedModule B S hS T'
        (isAlgebraicSpace_yoneda B S hS T')).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e₂)⟩

end AlgebraicGeometry.Space

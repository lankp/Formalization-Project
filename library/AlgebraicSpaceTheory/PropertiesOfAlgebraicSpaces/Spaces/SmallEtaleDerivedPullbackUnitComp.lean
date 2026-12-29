/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackUnitComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffineDerivedBaseChangeCompExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnitComp

/-!
# The derived pullback of the structure sheaf along a composite of algebraic spaces

For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of algebraic spaces, the identifications
`Lφ^*(𝒪[0]) ≅ 𝒪[0]` (`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackUnitIso`) are
compatible with the composition law `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks 0D6D
(`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso`): the two identifications of
`Lf^* Lg^* 𝒪_Z[0]` with `𝒪_X[0]` agree.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp`.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y Z : AlgebraicSpaces B S hS}

/-- **The identifications `L(-)^*(𝒪[0]) ≅ 𝒪[0]` are compatible with composition**: for
`f : X ⟶ Y` and `g : Y ⟶ Z`, the composition law `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks 0D6D at
`𝒪_Z[0]`, followed by `L(f ≫ g)^*(𝒪_Z[0]) ≅ 𝒪_X[0]`, is `Lf^*` of `Lg^*(𝒪_Z[0]) ≅ 𝒪_Y[0]`
followed by `Lf^*(𝒪_Y[0]) ≅ 𝒪_X[0]`. -/
theorem smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallEtaleDerivedModulePullbackCompIso B S hS f g).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z))) ≫
      (smallEtaleDerivedModulePullbackUnitIso (f ≫ g)).hom =
    (smallEtaleDerivedModulePullback B S hS f).map (smallEtaleDerivedModulePullbackUnitIso g).hom ≫
      (smallEtaleDerivedModulePullbackUnitIso f).hom := by
  have key :=
    DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackCompIso_hom_app_unit_comp
      (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g)
      (smallEtaleRingedToposHom B S hS (f ≫ g)) (pullbackModulesCompTransport B S hS f g)
  have he := RingedToposHom.pullbackModulesObjUnitIso_hom_comp_of_eq
    (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g)
    (smallEtaleRingedToposHom B S hS (f ≫ g)) (pushforwardModulesCompAt B S hS f g)
    (smallToposMorphismTypeU_comp B S hS f g).hom
    (fun N => moduleSheafFunctor_map_pushforwardModulesCompAt_hom_app B S hS f g N)
    ((RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)).symm ≪≫ pullbackModulesCompTransport B S hS f g)
    (smallEtaleModulePullbackCompIso_eq_leftAdjointCompIso B S hS f g)
  exact (Category.assoc _ _ _).trans (key he)

end AlgebraicGeometry.Space

end

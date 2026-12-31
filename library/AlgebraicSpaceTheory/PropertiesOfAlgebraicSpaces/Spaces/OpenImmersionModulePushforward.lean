/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionModulePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit

/-!
# The direct image of modules along an open immersion

Let `j : U ⟶ X` be an open immersion of algebraic spaces. The adjunction map `j^*j_*G ⟶ G` (Stacks
03LU) is an isomorphism for every `𝒪_U`-module `G`, and the direct image `j_*` is fully faithful.

## Main definitions

* `AlgebraicGeometry.Space.fullyFaithfulModulePushforwardOfIsOpenImmersion`: `j_*` is fully
  faithful.

## Main results

* `AlgebraicGeometry.Space.isIso_etaleModulePullbackAdjunction_counit`: `j^*j_*G ⟶ G` is an
  isomorphism.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U X : AlgebraicSpaces B S hS}

/-- The direct image of modules along an open immersion of algebraic spaces is fully faithful. -/
def fullyFaithfulModulePushforwardOfIsOpenImmersion (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) : (modulePushforward B S hS j).FullyFaithful :=
  have h := fullyFaithfulSmallEtalePushforwardOfIsOpenImmersion B S hS j hj
  have : (smallEtaleRingedToposHom B S hS j).toToposHom.pushforward.Full := h.full
  have : (smallEtaleRingedToposHom B S hS j).toToposHom.pushforward.Faithful := h.faithful
  have :=
    isIso_fSharpInverseImage_of_isEtale B S hS j (isEtale_of_isOpenImmersion B S hS hj)
  pushforwardModules_eq_modulePushforward B S hS j ▸
    (smallEtaleRingedToposHom B S hS j).fullyFaithfulPushforwardModules

/-- For an open immersion `j : U ⟶ X` and an `𝒪_U`-module `G`, the adjunction map `j^*j_*G ⟶ G` is
an isomorphism. -/
theorem isIso_etaleModulePullbackAdjunction_counit (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) (G : Modules.{u, u} B S hS U.1 U.2) :
    IsIso ((etaleModulePullbackAdjunction B S hS j
      (isEtale_of_isOpenImmersion B S hS hj)).counit.app G) :=
  have := (fullyFaithfulModulePushforwardOfIsOpenImmersion B S hS j hj).full
  have := (fullyFaithfulModulePushforwardOfIsOpenImmersion B S hS j hj).faithful
  inferInstance

end AlgebraicGeometry.Space

end

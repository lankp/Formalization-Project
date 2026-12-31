/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineHigherDirectImage/Vanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative

/-!
# Quasi-coherent modules are acyclic for affine morphisms

* `DCAG.AffineHigherDirectImage.rightAcyclic_pushforward`: a quasi-coherent module is right acyclic
  for the direct image along an affine morphism.

## References

* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.SheafifiedHigherDirectImage
open AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImagePresheaf
open scoped ZeroObject

universe u

namespace DCAG.AffineHigherDirectImage

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance]
  CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryProducts

attribute [local instance] RingedSpaceModuleAdjunction.modulePushforward_isRightAdjoint

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A quasi-coherent module is right acyclic for the direct image along an affine morphism. -/
theorem rightAcyclic_pushforward [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent] :
    (Scheme.Modules.pushforward f).rightAcyclic F :=
  ((Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus
      (Scheme.Modules.pushforward f) F).2 inferInstance).2
    fun i hi ↦ DCAG.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom f F i hi

/-- The `n`-th higher direct image of a quasi-coherent module along an affine morphism vanishes for
`n > 0` ([Stacks, Tag 01XC]).

The affine opens of `S` are a basis, and the preimage of an affine open under an affine morphism is
an affine open, over which a quasi-coherent module has no cohomology in positive degree
(`DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen`); so
`isZero_rightDerivedPlus_pushforward_of_isZero_hgroup_preimage` applies. -/
theorem isZero_rightDerivedPlus_pushforward_nat [IsAffineHom f] (F : X.Modules)
    [F.IsQuasicoherent] (n : ℕ) (hn : 0 < n) :
    IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus (n : ℤ)).obj F) :=
  isZero_rightDerivedPlus_pushforward_of_isZero_hgroup_preimage f F n S.isBasis_affineOpens
    fun V hV ↦ DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F (f ⁻¹ᵁ V)
      (hV.preimage f) n hn

/-- The higher direct images `R^n f_* F`, `n > 0`, of a quasi-coherent module along an affine
morphism vanish ([Stacks, Tag 01XC]), for Mathlib's right derived functors indexed by `ℕ`. -/
theorem isZero_rightDerived_pushforward [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent]
    (n : ℕ) (hn : 0 < n) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived n).obj F) :=
  (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff (Scheme.Modules.pushforward f)
    (rfl : (n : ℤ) = (n : ℤ)) F).1 (isZero_rightDerivedPlus_pushforward_nat f F n hn)

end DCAG.AffineHigherDirectImage

end

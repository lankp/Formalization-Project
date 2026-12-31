/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/Models/PicardTorsionInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.NormalBase
public import Preliminaries.CohomologyOfSheaves.Sheaves.ClosedImmersion.AbelianCohomology
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import Preliminaries.SheavesOfModules.TensorProductSections
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctionsComparison
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout
public import SchemeTheory.MoreOnMorphisms.Pushout.ThickeningPushout
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Schemes.Reduction
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic

/-!
# Nonvanishing loci of inverse images of sections

Let $v \colon Y \to Z$ be a morphism of schemes and $m$ a global section of an
$\mathcal{O}_Z$-module.  The nonvanishing locus of $v^*m$ is the inverse image of the nonvanishing
locus of $m$.  The section $1$ of the structure sheaf vanishes nowhere.

## Main results

* `DCAG.Models.nonvanishingLocus_unit_app_top`: $Y_{v^*m} = v^{-1}(Z_m)$.
* `DCAG.Models.nonvanishingLocus_unit_one`: $Y_1 = Y$.

## References

* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace DCAG.Models

/-- Let $v \colon Y \to Z$ be a morphism and $m$ a global section of an $\mathcal{O}_Z$-module
$\mathcal{M}$.  The image of $m$ under $\mathcal{M} \to v_*v^*\mathcal{M}$ has the nonvanishing
locus $v^{-1}(Z_m)$. -/
theorem nonvanishingLocus_unit_app_top {Y Z : Scheme.{u}} (v : Y ⟶ Z) (M : Z.Modules)
    (m : Γ(M, ⊤)) :
    DCAG.Ample.nonvanishingLocus ((Scheme.Modules.pullback v).obj M)
        (((Scheme.Modules.pullbackPushforwardAdjunction v).unit.app M).app ⊤ m) =
      v.base ⁻¹' DCAG.Ample.nonvanishingLocus M m :=
  (DCAG.NonvanishingPullback.preimage_nonvanishingLocus v M m).symm

/-- The section $1$ of the structure sheaf vanishes nowhere. -/
theorem nonvanishingLocus_unit_one (Y : Scheme.{u}) :
    DCAG.Ample.nonvanishingLocus (SheafOfModules.unit Y.ringCatSheaf)
      (show Γ(SheafOfModules.unit Y.ringCatSheaf, ⊤) from (1 : Γ(Y, ⊤))) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    DCAG.Ample.Γgerm_notMem_maximalSmul_of_eq_one Y x _ rfl

end DCAG.Models

end

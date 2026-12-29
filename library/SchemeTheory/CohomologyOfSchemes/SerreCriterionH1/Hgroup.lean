/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SerreCriterionH1/Hgroup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Compactness.Compact
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CompatibilityWithRestriction
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Serre's criterion for affineness with abelian-group-valued cohomology

`Hgroup R U n` is the right derived functor of the abelian-group-valued sections functor
`secF R U`, which is `SheafOfModules.evaluation R (op U)` followed by the forgetful functor to
abelian groups. By [Stacks, Tag 01F1] part (1), in the form
`DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso`, its value at `ℱ` is the
underlying abelian group of the right derived functor of `SheafOfModules.evaluation R (op U)` at
`ℱ`. Since forgetting the module structure reflects zero objects, vanishing of `Hgroup` gives
vanishing of the module-valued cohomology, and Serre's criterion [Stacks, Tag 01XF] holds with the
hypothesis stated for `Hgroup`.

## Main results

* `DCAG.SerreCriterionH1.isZero_rightDerived_evaluation_of_isZero_hgroup`: vanishing of
  `Hⁿ(U, ℱ)` in the abelian-group spelling gives vanishing in the module spelling.
* `DCAG.SerreCriterionH1.isAffine_of_forall_isZero_hgroup_one_ideal`: [Stacks, Tag 01XF] with
  `Hgroup`. A quasi-compact scheme with `H¹(X, 𝓘) = 0` for every quasi-coherent sheaf of ideals
  is affine.

## References

* [Stacks Project, Tag 01XF](https://stacks.math.columbia.edu/tag/01XF)
* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 01YQ](https://stacks.math.columbia.edu/tag/01YQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SerreCriterionH1

/-- **Forgetting the module structure reflects zero objects**: a module whose underlying additive
group is zero is zero. -/
theorem isZero_of_isZero_forget₂ {S : RingCat.{u}} {M : ModuleCat.{u} S}
    (h : IsZero ((forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).obj M)) : IsZero M :=
  ModuleCat.isZero_iff_subsingleton.2
    (AddCommGrpCat.subsingleton_of_isZero (G := (forget₂ _ AddCommGrpCat.{u}).obj M) h)

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- **Vanishing of `Hgroup` gives vanishing of the module-valued right derived functor**: if
`Hⁿ(U, ℱ)` vanishes as an abelian group, then so does the `n`-th right derived functor of
`SheafOfModules.evaluation R (op U)` at `ℱ`. -/
theorem isZero_rightDerived_evaluation_of_isZero_hgroup
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [EnoughInjectives (SheafOfModules.{u} R)]
    (U : Opens X) (n : ℕ) (F : SheafOfModules.{u} R)
    (h : IsZero (Hgroup R U n F)) :
    IsZero (((SheafOfModules.evaluation R (op U)).rightDerived n).obj F) :=
  isZero_of_isZero_forget₂
    (h.of_iso ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso R U n).app F))

/-- **Serre's criterion for affineness, [Stacks, Tag 01XF], with `Hgroup`.** A quasi-compact
scheme on which `H¹(X, 𝓘)` vanishes for every quasi-coherent sheaf of ideals `𝓘 ⊆ 𝒪_X` is
affine. -/
@[ega "III 1.4.7" "(ii), special case"]
theorem isAffine_of_forall_isZero_hgroup_one_ideal (Y : Scheme.{u}) [CompactSpace Y]
    (hH₁ : ∀ I : Subobject (SheafOfModules.unit Y.ringCatSheaf),
      (Subobject.underlying.obj I).IsQuasicoherent →
        IsZero (Hgroup Y.ringCatSheaf ⊤ 1 (Subobject.underlying.obj I))) :
    IsAffine Y :=
  DCAG.SerreCriterion.isAffine_of_forall_isZero_H1_ideal Y fun I hI ↦
    isZero_rightDerived_evaluation_of_isZero_hgroup Y.ringCatSheaf ⊤ 1 _ (hH₁ I hI)

end DCAG.SerreCriterionH1

end

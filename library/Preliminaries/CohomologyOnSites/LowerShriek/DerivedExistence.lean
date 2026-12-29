/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/LowerShriek/DerivedExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Colimits

/-!
# Existence of the unbounded left derived lower-shriek functor

Let `u : C ⥤ D` be a continuous and cocontinuous functor of sites, let `O_D` be a sheaf of rings
on `D` and let `O_C = g^{-1} O_D` be its restriction along `u`. The lower-shriek functor
`g_! : Mod(O_C) ⥤ Mod(O_D)` is Mathlib's `SheafOfModules.pullback` for the identity map of
`O_C`, the left adjoint of restriction of modules. Stacks 07AC asserts that `g_!` has an
unbounded left derived functor `Lg_! : D(O_C) ⥤ D(O_D)`.

Here `Lg_!` is shown to exist, by the criterion
`CategoryTheory.Functor.hasPointwiseLeftDerivedFunctor_of_acyclic_mapHomologicalComplex` of
[Stacks, Tag 0794] with `P` the class of direct sums of the extensions by zero `j_{U!} O_U` of
the structure sheaves of the slice sites, under the hypothesis that `g_!` carries a bounded above
acyclic complex with terms in `P` to an acyclic complex.

## Main results

* `DCAG.Cohomology.DerivedLowerShriek.isSumOfExtensionByZeroUnits_biprod` and the
  `ObjectProperty.ContainsZero` instance: `P` contains a zero object and is closed under binary
  direct sums.
* `DCAG.Cohomology.DerivedLowerShriek.hasExactColimitsOfShape_nat`,
  `DCAG.Cohomology.DerivedLowerShriek.hasExactColimitsOfShape_nat_presheafOfModules` and
  `DCAG.Cohomology.DerivedLowerShriek.hasExactColimitsOfShape_nat_addCommGrpCat`:
  `ℕ`-indexed colimits are exact in sheaves of modules, in presheaves of modules, and in
  abelian groups, for a site and a sections universe that are unrelated.

## References

* [Stacks Project, Tag 07AC](https://stacks.math.columbia.edu/tag/07AC)
* [Stacks Project, Tag 0794](https://stacks.math.columbia.edu/tag/0794)
* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
* [Stacks Project, Tag 0G1V](https://stacks.math.columbia.edu/tag/0G1V)
* [Stacks Project, Tag 0D6X](https://stacks.math.columbia.edu/tag/0D6X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v₁ u₁ v₂ u₂

namespace DCAG.Cohomology.DerivedLowerShriek

/-- `ℕ`-indexed colimits of abelian groups are exact. -/
theorem hasExactColimitsOfShape_nat_addCommGrpCat :
    HasExactColimitsOfShape ℕ AddCommGrpCat.{w} :=
  have : AB5OfSize.{0, 0} AddCommGrpCat.{w} := AB5OfSize_shrink _
  AB5OfSize.ofShape ℕ

/-- `ℕ`-indexed colimits of presheaves of modules are exact. -/
theorem hasExactColimitsOfShape_nat_presheafOfModules {C : Type u₁} [Category.{v₁} C]
    (S : Cᵒᵖ ⥤ RingCat.{w}) : HasExactColimitsOfShape ℕ (PresheafOfModules.{w} S) :=
  have := hasExactColimitsOfShape_nat_addCommGrpCat.{w}
  ⟨⟨fun _ _ _ => ⟨fun {F} =>
    have : PreservesLimit F (colim (J := ℕ) ⋙ PresheafOfModules.toPresheaf S) :=
      preservesLimit_of_natIso _ (preservesColimitNatIso (PresheafOfModules.toPresheaf S)).symm
    preservesLimit_of_reflects_of_preserves _ (PresheafOfModules.toPresheaf S)⟩⟩⟩

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, (SheafOfModules.pushforward.{w} (F := Over.forget U)
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).IsRightAdjoint]

/- Instance search for coproducts of sheaves of modules times out since the Lean v4.35.0 bump;
these local instances give the direct route. -/
local instance (priority := high) hasColimitsOfShape_discrete_presheafOfModules (K : Type w) :
    HasColimitsOfShape (Discrete K) (PresheafOfModules.{w} R.obj) :=
  PresheafOfModules.hasColimitsOfShape R.obj (Discrete K)

local instance (priority := high) hasCoproducts_sheafOfModules :
    HasCoproducts.{w} (SheafOfModules.{w} R) := fun K =>
  SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf R
    (Discrete K)

section LowerShriek

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K] (O : Sheaf K RingCat.{w})

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
/-- Colimits of `ℕ`-indexed systems of sheaves of modules are exact. -/
lemma hasExactColimitsOfShape_nat {E : Type u₁} [Category.{v₁} E]
    {L : GrothendieckTopology E} (T : Sheaf L RingCat.{w})
    [HasWeakSheafify L AddCommGrpCat.{w}] [L.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify L AddCommGrpCat.{w}] :
    HasExactColimitsOfShape ℕ (SheafOfModules.{w} T) :=
  have := hasExactColimitsOfShape_nat_presheafOfModules (C := E) T.obj
  (PresheafOfModules.sheafificationAdjunction (𝟙 T.obj)).hasExactColimitsOfShape ℕ

end LowerShriek

end DCAG.Cohomology.DerivedLowerShriek

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Extensions/ExtFromStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Preliminaries.CohomologyOfSheaves.Extensions.FirstCohomologyAndExtensions
public import Preliminaries.CohomologyOnSites.Modules.ExtFromUnit
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian

/-!
# Cohomology of a ringed space as extensions of the structure sheaf

Let `(X, O_X)` be a ringed space and `F` a sheaf of `O_X`-modules. For every `n`

$$ \operatorname{Ext}^n(\mathcal O_X, \mathcal F) =
  \operatorname{Hom}_{D(\mathcal O_X)}(\mathcal O_X, \mathcal F[n]) = H^n(X, \mathcal F) . $$

## Main definitions

* `DCAG.Cohomology.SpaceModules.extEquivCohomology`,
  `DCAG.Cohomology.SpaceModules.extEquivModuleCohomology`: `Ext^n(O_X, F)` is `H^n(X, F)`, derived
  from the sections as an abelian group and as a `Γ(X, O_X)`-module.
* `DCAG.Cohomology.SpaceModules.derivedHomEquivCohomology`,
  `DCAG.Cohomology.SpaceModules.derivedHomEquivModuleCohomology`: the same for the morphisms in the
  derived category.

## References

* [Stacks Project, Tag 0B3A](https://stacks.math.columbia.edu/tag/0B3A)
* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.SpaceModules

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] HasExt.standard

variable {X : Type u} [TopologicalSpace X]
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The extension group `Ext^n(O_X, F)` is `H^n(X, F)`. In degree one this is [Stacks, Tag 0B3A]. -/
@[stacks 0B3A "the bijection, for n = 1"]
def extEquivCohomology (M : SheafOfModules.{u} R) (n : ℕ) :
    Abelian.Ext (SheafOfModules.unit R) M n ≃+ Hgroup R ⊤ n M :=
  (SiteModules.extEquivCohomology R M n).trans
    (Iso.addCommGroupIsoToAddEquiv ((cohomologyIsoSiteCohomology R n).app M))

/-- The extension group `Ext^n(O_X, F)` is the additive group of the `Γ(X, O_X)`-module
`H^n(X, F)`. -/
def extEquivModuleCohomology (M : SheafOfModules.{u} R) (n : ℕ) :
    Abelian.Ext (SheafOfModules.unit R) M n ≃+
      ((SheafOfModules.evaluation R (op (⊤ : Opens X))).rightDerived n).obj M :=
  (extEquivCohomology R M n).trans
    (Iso.addCommGroupIsoToAddEquiv
      ((ModuleComparison.rightDerivedEvaluationForgetIso R ⊤ n).app M)).symm

/-- The group of morphisms `O_X[0] ⟶ F[0]⟦n⟧` in the derived category of `O_X`-modules is
`H^n(X, F)`. -/
def derivedHomEquivCohomology (M : SheafOfModules.{u} R) (n : ℕ) :
    Abelian.zExt (SheafOfModules.unit R) M (n : ℤ) ≃+ Hgroup R ⊤ n M :=
  Ext.homAddEquiv.symm.trans (extEquivCohomology R M n)

/-- The group of morphisms `O_X[0] ⟶ F[0]⟦n⟧` in the derived category of `O_X`-modules is the
additive group of the `Γ(X, O_X)`-module `H^n(X, F)`. -/
def derivedHomEquivModuleCohomology (M : SheafOfModules.{u} R) (n : ℕ) :
    Abelian.zExt (SheafOfModules.unit R) M (n : ℤ) ≃+
      ((SheafOfModules.evaluation R (op (⊤ : Opens X))).rightDerived n).obj M :=
  Ext.homAddEquiv.symm.trans (extEquivModuleCohomology R M n)

end DCAG.Cohomology.SpaceModules

end

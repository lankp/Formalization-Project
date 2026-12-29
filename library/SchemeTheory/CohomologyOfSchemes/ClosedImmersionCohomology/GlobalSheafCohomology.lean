/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersionCohomology/GlobalSheafCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.ModuleComparison.GlobalSheafCohomologyComparison
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.Basic

public import Preliminaries.CohomologyOfSheaves.ModuleComparison.VanishingTransfer

/-!
# Cohomology does not change along a closed immersion, in the group-valued spellings

For a closed immersion of schemes `v : Z ⟶ X` and a sheaf of modules `G` on `Z`,

`Hⁿ(Z, G) ≅ Hⁿ(X, v_* G)`

as abelian groups, in both of the library's group-valued models of global cohomology: `Hgroup`,
the right derived functor of sections over `⊤`, and `CategoryTheory.Sheaf.H`, Mathlib's
`Ext`-theoretic sheaf cohomology of the underlying abelian sheaf.

## Main results

* `DCAG.Cohomology.ClosedImmersion.hgroupPushforwardIso` and
  `isZero_hgroup_iff_pushforward`: the isomorphism and its vanishing form for `Hgroup`.

## References

* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace DCAG.Cohomology.ClosedImmersion

universe u

attribute [local instance] HasDerivedCategory.standard

variable {Z X : AlgebraicGeometry.Scheme.{u}} (v : Z ⟶ X)

/-- **Cohomology does not change along a closed immersion**, as abelian groups: for a closed
immersion `v : Z ⟶ X` and any sheaf of modules `G` on `Z`, `Hⁿ(Z, G) ≅ Hⁿ(X, v_* G)`. -/
noncomputable def hgroupPushforwardIso [AlgebraicGeometry.IsClosedImmersion v]
    (G : Z.Modules) (n : ℕ) :
    Hgroup Z.ringCatSheaf ⊤ n G ≅
      Hgroup X.ringCatSheaf ⊤ n
        ((AlgebraicGeometry.Scheme.Modules.pushforward v).obj G) :=
  ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
      Z.ringCatSheaf ⊤ n).app G).symm ≪≫
    (Iso.refl _ : (forget₂ (ModuleCat.{u} Γ(Z, ⊤)) AddCommGrpCat.{u}).obj
        (((DCAG.Cohomology.AffineBase.moduleGlobalSections Z).rightDerived n).obj G) ≅
      (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).obj
        ((ModuleCat.restrictScalars v.appTop.hom).obj
          (((DCAG.Cohomology.AffineBase.moduleGlobalSections Z).rightDerived n).obj G))) ≪≫
    (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).mapIso
      (cohomologyObjIsoPushforward v G n).symm ≪≫
    (DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
      X.ringCatSheaf ⊤ n).app ((AlgebraicGeometry.Scheme.Modules.pushforward v).obj G)

end DCAG.Cohomology.ClosedImmersion

end

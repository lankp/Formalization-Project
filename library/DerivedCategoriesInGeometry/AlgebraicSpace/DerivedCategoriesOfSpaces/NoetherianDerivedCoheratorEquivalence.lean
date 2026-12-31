/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/NoetherianDerivedCoheratorEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QuasicoherentDerivedEquivalenceCriterion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.NoetherianDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.NoetherianExtension
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived category of quasi-coherent modules on a Noetherian algebraic space

## Main results

* `AlgebraicGeometry.Space.derivedPushforwardComputedOnKInjectives_of_isNoetherian`: the derived
  direct image along a morphism of Noetherian algebraic spaces is computed by the direct image on
  K-injective complexes of quasi-coherent modules.
* `AlgebraicGeometry.Space.quasicoherentDerivedComparison_isEquivalence_of_isNoetherian`: for `X`
  Noetherian, `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an equivalence.

## References

* [Stacks Project, Tag 09TN](https://stacks.math.columbia.edu/tag/09TN)
* [Stacks Project, Tag 09TM](https://stacks.math.columbia.edu/tag/09TM)
* [Stacks Project, Tag 09TG](https://stacks.math.columbia.edu/tag/09TG)
* [Stacks Project, Tag 08F1](https://stacks.math.columbia.edu/tag/08F1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_hasDerivedCategory
  DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_isGrothendieckAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The equivalence -/

section Equivalence

attribute [local instance] HasDerivedCategory.standard

variable (X : AlgebraicSpaces B S hS) (hN : IsNoetherian B S hS X.1)

/-- Let `j : V ⟶ W` be a morphism of Noetherian algebraic spaces. Every right derived functor of the
direct image of modules is computed by `j_*` on K-injective complexes of quasi-coherent modules. -/
theorem derivedPushforwardComputedOnKInjectives_of_isNoetherian {V W : AlgebraicSpaces B S hS}
    (hV : IsNoetherian B S hS V.1) (hW : IsNoetherian B S hS W.1) (j : V ⟶ W)
    (Rj : DerivedCategory (Modules.{u, u} B S hS V.1 V.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (βj : (modulePushforward B S hS j).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    (hRj : Rj.IsRightDerivedFunctor βj
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS V.1 V.2) (ComplexShape.up ℤ))) :
    DerivedPushforwardComputedOnKInjectives B S hS j Rj βj := by
  intro I hI
  have h := fun K => NatTrans.isIso_app_iff_of_iso βj
    (((quasicoherentSheavesι B S hS V).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K)
  exact (h I).1 <| isIso_app_quotient_quasicoherentSheaves_of_isKInjective_of_termwise_injective
    B S hS V (Functor.whiskerLeft
      ((quasicoherentSheavesι B S hS V).mapHomotopyCategory (ComplexShape.up ℤ)) βj)
    (fun K hK => (h K).2 (isIso_app_quotient_of_termwise_injective_of_isNoetherian B S hS hV hW
      j Rj βj K hK)) I hI

include hN in
/-- Let `X` be a Noetherian algebraic space. Then `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an equivalence. -/
@[stacks 09TN "equivalence"]
theorem quasicoherentDerivedComparison_isEquivalence_of_isNoetherian :
    (quasicoherentDerivedComparison B S hS X.1 X.2).IsEquivalence :=
  quasicoherentDerivedComparison_isEquivalence_of_forall_affineEtale B S hS X hN.1 hN.2.1
    fun V g hg hV =>
      have := hasRightDerivedFunctor_modulePushforward B S hS g
      ⟨_, Functor.totalRightDerivedUnit _ _ (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)),
        inferInstance,
        derivedPushforwardComputedOnKInjectives_of_isNoetherian B S hS
          (isNoetherian_of_isEtale_of_isAffineSpace B S hS V.2 X.2 g.hom hg hV hN.2.2) hN g _ _
          inferInstance⟩

end Equivalence

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LeraySectionsCollapse/Leray.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.PushforwardOfAnInjective
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.RightAcyclicComposition
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives

/-!
# Cohomology of a sheaf of modules with vanishing higher direct images

Let $f : X \to Y$ be a morphism of ringed spaces.  Then $R\Gamma(X, -) \cong R\Gamma(Y, Rf_*(-))$ on
bounded below complexes of $\mathcal{O}_X$-modules.  If $R^qf_*F = 0$ for $q > 0$, then
$H^p(X, F) \cong H^p(Y, f_*F)$ for every $p$.

## Main definitions

* `DCAG.LeraySections.rightDerivedFunctorPlusCompIso`: $R\Gamma(X, -) \cong R\Gamma(Y, Rf_*(-))$.
* `DCAG.LeraySections.cohomologyIsoOfVanishingHigherDirectImages`: $H^p(X, F) \cong H^p(Y, f_*F)$.
* `DCAG.LeraySections.schemeCohomologyIsoOfVanishingHigherDirectImages`: the same for schemes.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 01F4](https://stacks.math.columbia.edu/tag/01F4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.LeraySections

attribute [local instance] HasDerivedCategory.standard

-- This instance is found before the search that asks for injective terms of an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section RingedSpaces

-- Instance search finds this too slowly for the statements below.
attribute [local instance] _root_.DCAG.Cohomology.PushforwardAcyclic.sheafOfModules_abelian

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The isomorphism $R\Gamma(X, -) \cong R\Gamma(Y, Rf_*(-))$ on bounded below complexes: both sides
are right derived functors of $\Gamma(X, -) = \Gamma(Y, f_*(-))$. -/
def rightDerivedFunctorPlusCompIso :
    (secF (structureSheafRing X) ⊤).rightDerivedFunctorPlus ≅
      (modulePushforward f).rightDerivedFunctorPlus ⋙
        (secF (structureSheafRing Y) ⊤).rightDerivedFunctorPlus :=
  have := Functor.isRightDerivedFunctor_comp_of_rightAcyclic (modulePushforward f)
    (secF (structureSheafRing Y) ⊤)
    fun I hI ↦ rightAcyclic_secF_modulePushforward_obj f ⊤ I hI
  Functor.rightDerivedNatIso _ _
    (secF (structureSheafRing X) (⊤ : Opens X.carrier)).rightDerivedFunctorPlusUnith
    (Functor.rightComparisonUnit (modulePushforward f) (secF (structureSheafRing Y) ⊤))
    (HomotopyCategory.Plus.quasiIso (SheafOfModules.{u} (structureSheafRing X))) (Iso.refl _)

/-- The isomorphism $H^p(X, F) \cong H^p(Y, f_*F)$ for a sheaf of modules that is right acyclic for
$f_*$, in terms of the right derived functors indexed by the integers. -/
def rightDerivedPlusObjPushforwardIso {F : SheafOfModules.{u} (structureSheafRing X)}
    (hF : (modulePushforward f).rightAcyclic F) (p : ℤ) :
    ((secF (structureSheafRing X) ⊤).rightDerivedPlus p).obj F ≅
      ((secF (structureSheafRing Y) ⊤).rightDerivedPlus p).obj ((modulePushforward f).obj F) :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} p).mapIso
    ((rightDerivedFunctorPlusCompIso f).app
        ((DerivedCategory.Plus.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X)) 0).obj F) ≪≫
      (secF (structureSheafRing Y) ⊤).rightDerivedFunctorPlus.mapIso
        ((modulePushforward f).rightDerivedFunctorPlusObjSingleIso hF))

/-- If $R^qf_*F = 0$ for every $q > 0$, then $H^p(X, F) \cong H^p(Y, f_*F)$. -/
@[stacks 01F4 "part (1)", sga "4½ Arcata 2.3.5" "H^p(X,F)=H^p(Y,f_*F)"]
def cohomologyIsoOfVanishingHigherDirectImages
    {F : SheafOfModules.{u} (structureSheafRing X)}
    (hF : ∀ q : ℕ, 0 < q → IsZero (((modulePushforward f).rightDerived q).obj F)) (p : ℕ) :
    (Hfunctor (structureSheafRing X) ⊤ p).obj F ≅
      (Hfunctor (structureSheafRing Y) ⊤ p).obj ((modulePushforward f).obj F) :=
  (DCAG.DerivedIndexing.rightDerivedIso
      (secF (structureSheafRing X) (⊤ : Opens X.carrier)) p).app F ≪≫
    rightDerivedPlusObjPushforwardIso f
        ((DCAG.DerivedIndexing.rightAcyclic_iff_forall_nat _ F).2 hF) p ≪≫
      ((DCAG.DerivedIndexing.rightDerivedIso
        (secF (structureSheafRing Y) (⊤ : Opens Y.carrier)) p).app _).symm

end RingedSpaces

section Schemes

-- Instance search finds these too slowly for the statement below.
attribute [local instance] _root_.DCAG.SchemeCohomology.sheafOfModules_abelian
  _root_.DCAG.Cohomology.enoughInjectives_sheafOfModules_ringCatSheaf

/-- If $f : X \to Y$ is a morphism of schemes and $R^qf_*F = 0$ for every $q > 0$, then
$H^p(X, F) \cong H^p(Y, f_*F)$. -/
def schemeCohomologyIsoOfVanishingHigherDirectImages {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F : X.Modules}
    (hF : ∀ q : ℕ, 0 < q →
      IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj F)) (p : ℕ) :
    (Hfunctor X.ringCatSheaf ⊤ p).obj F ≅
      (Hfunctor Y.ringCatSheaf ⊤ p).obj ((Scheme.Modules.pushforward f).obj F) :=
  cohomologyIsoOfVanishingHigherDirectImages (DCAG.SchemeCohomology.hom f) hF p

end Schemes

end DCAG.LeraySections

end

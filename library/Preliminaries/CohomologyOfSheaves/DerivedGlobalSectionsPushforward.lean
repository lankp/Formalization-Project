/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedGlobalSectionsPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.CohomologyOnAnOpenSubspace
public import SchemeTheory.Schemes.ModuleGlobalSections
import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
import Preliminaries.DerivedCategories.AffineVanishingUnbounded
import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveLocalization
import Preliminaries.ModulesOnSites.GrothendieckAbelian
import Preliminaries.ModulesOnSites.Sheaf.EvaluationOfSubsingleton

/-!
# Derived global sections over a base ring and the derived direct image

For a scheme $f : X \to \operatorname{Spec} A$ there is a map
$$R\Gamma(X, -) \to R\Gamma(\operatorname{Spec} A, Rf_*(-))$$
of functors $D(\mathcal{O}_X) \to D(A)$.  It is an isomorphism if $f^*$ is exact, and if
$\operatorname{Spec} A$ is a point.

## Main definitions

* `AlgebraicGeometry.baseLerayComparison`: the map above.
* `AlgebraicGeometry.derivedGlobalSectionsOverIsoDerivedPushforward`: the isomorphism if $f^*$ is
  exact.
* `AlgebraicGeometry.derivedGlobalSectionsOverIsoDerivedPushforwardOfField`: the isomorphism over a
  field.

## Main results

* `AlgebraicGeometry.isIso_baseLerayComparison_iff`: the map is an isomorphism if and only if
  $\Gamma(\operatorname{Spec} A, f_*I) \to R\Gamma(\operatorname{Spec} A, f_*I)$ is one for every
  K-injective complex $I$.

## Implementation notes

The derived categories are the locally small ones, those of the right adjoint of $Rf_*$ on complexes
with quasi-coherent cohomology.

## References

* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 015F](https://stacks.math.columbia.edu/tag/015F)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.Localization (derivedUnit_isIsoOnKInjective natTrans_isIso_of_kInjectives)

universe u

namespace AlgebraicGeometry

attribute [local instance] ModuleCat.hasDerivedCategory Scheme.Modules.hasDerivedCategory

/-- The map $f_*K \to Rf_*K$ for a morphism of schemes, natural in the complex $K$.  It is reducible
as `DCAG.Duality.derivedPushforward` is. -/
abbrev derivedPushforwardUnit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    DCAG.Duality.homotopyPushforward f ⟶
      DerivedCategory.Qh ⋙ DCAG.Duality.derivedPushforward f :=
  (DCAG.Duality.homotopyPushforward f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The identity $\Gamma(\operatorname{Spec} A, f_*F) = \Gamma(X, F)$ of $A$-modules. -/
def pushforwardGlobalSectionsOverIso :
    Scheme.Modules.pushforward f ⋙ globalSectionsOver (𝟙 (Spec (.of A))) ≅ globalSectionsOver f :=
  Iso.refl _

/-- The map $\Gamma(X, K) \to R\Gamma(\operatorname{Spec} A, Rf_*K)$, natural in the complex $K$. -/
def baseLerayUnit :
    homotopyGlobalSectionsOver f ⟶ DerivedCategory.Qh ⋙
      (DCAG.Duality.derivedPushforward f ⋙ derivedGlobalSectionsOver (𝟙 (Spec (.of A)))) :=
  Functor.whiskerRight
      (Functor.mapHomotopyCategoryCompIso (pushforwardGlobalSectionsOverIso f)
        (ComplexShape.up ℤ)).inv DerivedCategory.Qh ≫
    Functor.whiskerLeft
      ((Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ))
      (derivedGlobalSectionsOverUnit (𝟙 (Spec (.of A)))) ≫
    Functor.whiskerRight (derivedPushforwardUnit f)
      (derivedGlobalSectionsOver (𝟙 (Spec (.of A))))

/-- The map $R\Gamma(X, -) \to R\Gamma(\operatorname{Spec} A, Rf_*(-))$ induced by `baseLerayUnit`.
-/
def baseLerayComparison :
    derivedGlobalSectionsOver f ⟶
      DCAG.Duality.derivedPushforward f ⋙ derivedGlobalSectionsOver (𝟙 (Spec (.of A))) :=
  (derivedGlobalSectionsOver f).rightDerivedDesc (derivedGlobalSectionsOverUnit f)
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) _ (baseLerayUnit f)

/-- The map `baseLerayComparison` after $\Gamma(X, K) \to R\Gamma(X, K)$ is `baseLerayUnit`. -/
theorem baseLerayComparison_fac :
    derivedGlobalSectionsOverUnit f ≫
        Functor.whiskerLeft DerivedCategory.Qh (baseLerayComparison f) =
      baseLerayUnit f :=
  (derivedGlobalSectionsOver f).rightDerived_fac (derivedGlobalSectionsOverUnit f)
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) _ (baseLerayUnit f)

/-- For a K-injective complex $I$, the map `baseLerayUnit` is an isomorphism at $I$ if and only if
$\Gamma(\operatorname{Spec} A, f_*I) \to R\Gamma(\operatorname{Spec} A, f_*I)$ is one. -/
theorem isIso_baseLerayUnit_app_iff (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    IsIso ((baseLerayUnit f).app
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I)) ↔
      IsIso ((derivedGlobalSectionsOverUnit (𝟙 (Spec (.of A)))).app
        (((Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I))) := by
  have hunit := derivedUnit_isIsoOnKInjective (DCAG.Duality.homotopyPushforward f)
    (DCAG.Duality.derivedPushforward f) (derivedPushforwardUnit f) I
  have hmap : IsIso ((derivedGlobalSectionsOver (𝟙 (Spec (.of A)))).map
    ((derivedPushforwardUnit f).app
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I))) := inferInstance
  dsimp only [baseLerayUnit, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [isIso_comp_left_iff, isIso_comp_right_iff]

/-- The map $R\Gamma(X, -) \to R\Gamma(\operatorname{Spec} A, Rf_*(-))$ is an isomorphism if and
only if $\Gamma(\operatorname{Spec} A, f_*I) \to R\Gamma(\operatorname{Spec} A, f_*I)$ is one for
every K-injective complex $I$ of $\mathcal{O}_X$-modules. -/
theorem isIso_baseLerayComparison_iff :
    IsIso (baseLerayComparison f) ↔
      ∀ (I : CochainComplex X.Modules ℤ) [I.IsKInjective],
        IsIso ((derivedGlobalSectionsOverUnit (𝟙 (Spec (.of A)))).app
          (((Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ)).obj
            ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I))) := by
  have key : ∀ (I : CochainComplex X.Modules ℤ) [I.IsKInjective],
      IsIso ((baseLerayComparison f).app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I))) ↔
        IsIso ((baseLerayUnit f).app
          ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I)) := by
    intro I _
    have := derivedUnit_isIsoOnKInjective (homotopyGlobalSectionsOver f)
      (derivedGlobalSectionsOver f) (derivedGlobalSectionsOverUnit f) I
    have heq : (derivedGlobalSectionsOverUnit f).app
          ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I) ≫
        (baseLerayComparison f).app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I)) =
          (baseLerayUnit f).app
            ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I) := by
      simpa using NatTrans.congr_app (baseLerayComparison_fac f)
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I)
    rw [← heq, isIso_comp_left_iff]
  refine ⟨fun _ I _ ↦ ?_, fun h ↦ natTrans_isIso_of_kInjectives _ fun I _ ↦ ?_⟩
  · exact (isIso_baseLerayUnit_app_iff f I).1 ((key I).1 inferInstance)
  · exact (key I).2 ((isIso_baseLerayUnit_app_iff f I).2 (h I))

section ExactPullback

variable [PreservesFiniteLimits (Scheme.Modules.pullback f)]

/-- If $f^*$ is exact, then $R\Gamma(X, -) \to R\Gamma(\operatorname{Spec} A, Rf_*(-))$ is an
isomorphism, since $f_*$ preserves K-injective complexes. -/
theorem isIso_baseLerayComparison_of_preservesFiniteLimits_pullback :
    IsIso (baseLerayComparison f) := by
  rw [isIso_baseLerayComparison_iff]
  intro I _
  have := CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _
    (Scheme.Modules.pullbackPushforwardAdjunction f) I
  exact derivedUnit_isIsoOnKInjective (homotopyGlobalSectionsOver (𝟙 (Spec (.of A))))
    (derivedGlobalSectionsOver (𝟙 (Spec (.of A))))
    (derivedGlobalSectionsOverUnit (𝟙 (Spec (.of A))))
    (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

/-- If $f^*$ is exact, then $R\Gamma(X, -) \cong R\Gamma(\operatorname{Spec} A, Rf_*(-))$. -/
def derivedGlobalSectionsOverIsoDerivedPushforward :
    derivedGlobalSectionsOver f ≅
      DCAG.Duality.derivedPushforward f ⋙ derivedGlobalSectionsOver (𝟙 (Spec (.of A))) :=
  have := isIso_baseLerayComparison_of_preservesFiniteLimits_pullback f
  asIso (baseLerayComparison f)

end ExactPullback

/-- Global sections with values in $A$-modules are exact if $\operatorname{Spec} A$ is a point. -/
theorem preservesFiniteColimits_globalSectionsOver_id [Subsingleton (Spec (.of A))]
    [Nonempty (Spec (.of A))] :
    PreservesFiniteColimits (globalSectionsOver (𝟙 (Spec (.of A)))) := by
  have : Subsingleton ↥(⊤ : Opens ↑(Spec (.of A))) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have : Nonempty ↥(⊤ : Opens ↑(Spec (.of A))) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  let E := SheafOfModules.evaluation (Spec (.of A)).ringCatSheaf (op ⊤)
  have : E.PreservesEpimorphisms :=
    DCAG.SheafOfModules.preservesEpimorphisms_evaluation_of_subsingleton _ _
  have : E.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact @comp_preservesFiniteColimits _ _ _ _ _ _ _ _
    (Functor.preservesFiniteColimits_of_preservesHomology E)
    (DCAG.PseudoCoherence.restrictScalars_preservesFiniteColimits _)

section ExactSections

variable [PreservesFiniteColimits (globalSectionsOver (𝟙 (Spec (.of A))))]

/-- If global sections on $\operatorname{Spec} A$ are exact, then
$\Gamma(\operatorname{Spec} A, K) \to R\Gamma(\operatorname{Spec} A, K)$ is an isomorphism for every
complex $K$. -/
theorem isIso_derivedGlobalSectionsOverUnit_app_of_exact
    (K : HomotopyCategory (Spec (.of A)).Modules (ComplexShape.up ℤ)) :
    IsIso ((derivedGlobalSectionsOverUnit (𝟙 (Spec (.of A)))).app K) := by
  have hRD := (CategoryTheory.Functor.hasPointwiseRightDerivedFunctor_and_isRightDerivedFunctor
    (globalSectionsOver (𝟙 (Spec (.of A))))).2
  have hdesc : IsIso ((derivedGlobalSectionsOver (𝟙 (Spec (.of A)))).rightDerivedDesc
      (derivedGlobalSectionsOverUnit (𝟙 (Spec (.of A))))
      (HomotopyCategory.quasiIso (Spec (.of A)).Modules (ComplexShape.up ℤ)) _
      (globalSectionsOver (𝟙 (Spec (.of A)))).mapDerivedCategoryFactorsh.inv) :=
    (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).1 hRD
  have hfac := (derivedGlobalSectionsOver (𝟙 (Spec (.of A)))).rightDerived_fac_app
    (derivedGlobalSectionsOverUnit (𝟙 (Spec (.of A))))
    (HomotopyCategory.quasiIso (Spec (.of A)).Modules (ComplexShape.up ℤ)) _
    (globalSectionsOver (𝟙 (Spec (.of A)))).mapDerivedCategoryFactorsh.inv K
  have hcan : IsIso
      ((globalSectionsOver (𝟙 (Spec (.of A)))).mapDerivedCategoryFactorsh.inv.app K) := by
    have : IsIso (globalSectionsOver (𝟙 (Spec (.of A)))).mapDerivedCategoryFactorsh.inv :=
      @Iso.isIso_inv _ _ _ _
        (globalSectionsOver (𝟙 (Spec (.of A)))).mapDerivedCategoryFactorsh
    infer_instance
  have := hdesc
  exact (isIso_comp_right_iff _ _).mp (hfac ▸ hcan)

/-- If global sections on $\operatorname{Spec} A$ are exact, then
$R\Gamma(X, -) \to R\Gamma(\operatorname{Spec} A, Rf_*(-))$ is an isomorphism. -/
theorem isIso_baseLerayComparison_of_exact : IsIso (baseLerayComparison f) :=
  (isIso_baseLerayComparison_iff f).2 fun _ _ ↦
    isIso_derivedGlobalSectionsOverUnit_app_of_exact _

/-- If global sections on $\operatorname{Spec} A$ are exact, then
$R\Gamma(X, -) \cong R\Gamma(\operatorname{Spec} A, Rf_*(-))$. -/
def derivedGlobalSectionsOverIsoDerivedPushforwardOfExact :
    derivedGlobalSectionsOver f ≅
      DCAG.Duality.derivedPushforward f ⋙ derivedGlobalSectionsOver (𝟙 (Spec (.of A))) :=
  have := isIso_baseLerayComparison_of_exact f
  asIso (baseLerayComparison f)

end ExactSections

/-- For a scheme $g : X \to \operatorname{Spec} k$ over a field,
$R\Gamma(X, -) \cong R\Gamma(\operatorname{Spec} k, Rg_*(-))$. -/
def derivedGlobalSectionsOverIsoDerivedPushforwardOfField (k : Type u) [Field k]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of k)) :
    derivedGlobalSectionsOver g ≅
      DCAG.Duality.derivedPushforward g ⋙ derivedGlobalSectionsOver (𝟙 (Spec (.of k))) :=
  have : PreservesFiniteColimits (globalSectionsOver (𝟙 (Spec (.of k)))) :=
    preservesFiniteColimits_globalSectionsOver_id
  derivedGlobalSectionsOverIsoDerivedPushforwardOfExact g

end AlgebraicGeometry

end

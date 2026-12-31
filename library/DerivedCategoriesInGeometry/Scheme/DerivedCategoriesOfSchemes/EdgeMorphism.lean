/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Cohomology.HypercohomologySpectralSequence.Convergence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedGlobalSectionsToSpecGamma
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeEquivalence.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.HomologyComparisonCriteria
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.DerivedCategories.DerivedCategory.SerreNatTransDevissage
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.Functors.RightDerivedPlusAdditive
public import Preliminaries.HomologicalAlgebra.AbutsToVanishing
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.Schemes.ModuleGlobalSections

/-!
# The edge morphism of the hypercohomology of a scheme

For a scheme $X$ and $K \in D(X)$, the edge morphism $H^n(R\Gamma(X, K)) \to
\Gamma(X, \mathcal{H}^n(K))$ of $\Gamma(X, \mathcal{O}_X)$-modules sends a hypercohomology class
to the global section of the cohomology sheaf which it defines.  It is an isomorphism when the
hypercohomology spectral sequence of $K$ has only its column $p = 0$ non-zero.

## Main definitions

* `AlgebraicGeometry.homologyRightDerivedGlobalSectionsEdge`: the edge morphism, natural in $K$.

## Main results

* `AlgebraicGeometry.nonempty_iso_page_two_hypercohomologySpectralSequence`: the second page of the
  hypercohomology spectral sequence is $E_2^{p,q} \cong H^p(X, \mathcal{H}^q(K))$, by right derived
  functors of global sections.
* `AlgebraicGeometry.isIso_homologyComparison_of_isIso_homologyRightDerivedGlobalSectionsEdge`: the
  edge morphism at a K-injective complex, on cocycles of global sections.
* `AlgebraicGeometry.isIso_homologyRightDerivedGlobalSectionsEdge_app`: the edge morphism is an
  isomorphism when $X$ is quasi-compact and quasi-separated, $K$ has quasi-coherent cohomology and
  $H^p(X, \mathcal{H}^q(K)) = 0$ for all $q$ and all $p > 0$.

## Implementation notes

The functor $R\Gamma$ is any right derived functor of
`AlgebraicGeometry.Scheme.Modules.globalSections`, for instance that of the hypercohomology
spectral sequence of AxiomMath.  The edge morphism is
`DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.derivedHomologyComparison` for global
sections ([Stacks, Tag 0BKZ]).  AxiomMath's convergence of the spectral sequence
([Stacks, Tag 0G9Q]) is the existence of a filtration of $H^n(R\Gamma(X, K))$, which names no
morphism.  The kernel and the cokernel of the edge morphism are therefore controlled by the terms
$E_2^{p,q}$ with $q < n$ and $p + q \in \{n, n + 1\}$ in this way: these are the terms of the
spectral sequence of $\tau_{\le n - 1} K$, which computes $H^n$ and $H^{n+1}$ of
$R\Gamma(X, \tau_{\le n - 1} K)$.

## References

* [Stacks, Tags 0BKM, 0BKZ, 0G9Q]

## Tags

scheme, hypercohomology, spectral sequence, edge morphism
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite TopologicalSpace
open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison DCAG.Cohomology.FilteredComplex

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

variable (X : Scheme.{u})
/-- The terms $E_2^{p,q} \cong H^p(X, \mathcal{H}^q(K))$, $p \ge 0$, of the hypercohomology spectral
sequence of $K \in D(X)$, the cohomology being the right derived functors of global sections
([Stacks, Tag 0BKM]). -/
theorem nonempty_iso_page_two_hypercohomologySpectralSequence (K : DerivedCategory X.Modules)
    (p : ℕ) (q : ℤ) :
    Nonempty (((hypercohomologySpectralSequence X.toRingedSpace K).spectralSequence.page 2).X
        (p, q) ≅ ((Scheme.Modules.globalSections X).rightDerived p).obj
        ((DerivedCategory.homologyFunctor X.Modules q).obj K)) := by
  obtain ⟨e⟩ := hypercohomologySpectralSequence_e₂ X.toRingedSpace K p q
  let T := (hypercohomologySpectralSequence X.toRingedSpace K).truncation
  have := T.isRightDerived
  exact ⟨e ≪≫ (DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived
    (SheafOfModules.evaluation (structureSheafRing X.toRingedSpace) (op ⊤)) T.RΓ T.α
      (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _) p).app
        ((DerivedCategory.homologyFunctor X.Modules q).obj K)⟩

variable (RΓ : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, ⊤)))
  (α : (Scheme.Modules.globalSections X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RΓ)
  (hα : RΓ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))

/-- For a scheme $X$ and a right derived functor $R\Gamma$ of global sections, the edge morphism
$H^n(R\Gamma(X, K)) \to \Gamma(X, \mathcal{H}^n(K))$ of $\Gamma(X, \mathcal{O}_X)$-modules,
natural in $K \in D(X)$. -/
def homologyRightDerivedGlobalSectionsEdge (n : ℤ) :
    RΓ ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) n ⟶
      DerivedCategory.homologyFunctor X.Modules n ⋙ Scheme.Modules.globalSections X :=
  derivedHomologyComparison (Scheme.Modules.globalSections X) RΓ α
    (exists_quasiIso_isKInjective_sheafOfModules X.ringCatSheaf) n

/-- If the edge morphism $H^n(R\Gamma(X, K)) \to \Gamma(X, \mathcal{H}^n(K))$ is an isomorphism for
a K-injective complex $K$, so is the comparison $H^n(\Gamma(X, K)) \to \Gamma(X, \mathcal{H}^n(K))$,
which sends the class of a cocycle of global sections to the section which it defines. -/
theorem isIso_homologyComparison_of_isIso_homologyRightDerivedGlobalSectionsEdge (n : ℤ)
    (K : CochainComplex X.Modules ℤ) (hK : K.IsKInjective)
    (h : IsIso ((homologyRightDerivedGlobalSectionsEdge X RΓ α hα n).app
      (DerivedCategory.Q.obj K))) :
    IsIso (homologyComparison (Scheme.Modules.globalSections X) K n) :=
  isIso_homologyComparison_of_isIso_derivedHomologyComparison_app
    (Scheme.Modules.globalSections X) RΓ α
    (exists_quasiIso_isKInjective_sheafOfModules X.ringCatSheaf) n K hK
      ((NatTrans.isIso_app_iff_of_iso _ ((DerivedCategory.quotientCompQhIso X.Modules).app K)).2 h)

variable [CompactSpace X] [QuasiSeparatedSpace X] (K : DerivedCategory X.Modules)
  (hK : ∀ q : ℤ, ((DerivedCategory.homologyFunctor X.Modules q).obj K).IsQuasicoherent)
  (hz : ∀ (q : ℤ) (p : ℕ), 0 < p → IsZero (((Scheme.Modules.globalSections X).rightDerived p).obj
    ((DerivedCategory.homologyFunctor X.Modules q).obj K)))

include hα hK hz in
/-- Let $X$ be a quasi-compact and quasi-separated scheme and $K \in D(X)$ whose cohomology sheaves
are quasi-coherent and vanish in degrees $> n$.  If $H^p(X, \mathcal{H}^q(K)) = 0$ for all $q$ and
all $p > 0$, then $H^m(R\Gamma(X, K)) = 0$ for $m > n$: in total degree $m$ every term $E_2^{p,q}
\cong H^p(X, \mathcal{H}^q(K))$ of the hypercohomology spectral sequence vanishes. -/
theorem isZero_homology_rightDerivedGlobalSections_of_isLE (n m : ℤ) [K.IsLE n] (hnm : n < m) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) m).obj (RΓ.obj K)) := by
  let T := (hypercohomologySpectralSequence X.toRingedSpace K).truncation
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ m).mapIso
    ((rightDerivedGlobalSectionsIsoDerivedGlobalSectionsOver X RΓ α hα ≪≫
      (canonicalTruncationRΓIsoDerivedGlobalSectionsOver X _ T).symm).app K))
  refine (hypercohomologySpectralSequence_abutsTo X ⟨K, hK⟩).isZero_of_isZero_page le_rfl m
    fun p q hpq ↦ ?_
  rcases lt_or_ge n q with hq | hq
  · obtain ⟨e⟩ := hypercohomologySpectralSequence_e₂ X.toRingedSpace K p q
    have h0 := (derivedGlobalSectionsOver (A := Γ(X, ⊤)) X.toSpecΓ).map_isZero
      ((DerivedCategory.singleFunctor X.Modules 0).map_isZero (K.isZero_of_isLE n q hq))
    exact ((DerivedCategory.homologyFunctor _ p).map_isZero (h0.of_iso
      ((canonicalTruncationRΓIsoDerivedGlobalSectionsOver X _ T).app _))).of_iso e
  · lift p to ℕ using by lia
    obtain ⟨e⟩ := nonempty_iso_page_two_hypercohomologySpectralSequence X K p q
    exact (hz q p (by lia)).of_iso e

include hK hz in
/-- Let $X$ be a quasi-compact and quasi-separated scheme and $K \in D(X)$ with quasi-coherent
cohomology sheaves.  If $H^p(X, \mathcal{H}^q(K)) = 0$ for all $q$ and all $p > 0$, that is, if the
hypercohomology spectral sequence $E_2^{p,q} = H^p(X, \mathcal{H}^q(K)) \Longrightarrow
H^{p+q}(R\Gamma(X, K))$ has only its column $p = 0$ non-zero, then the edge morphism
$H^n(R\Gamma(X, K)) \to \Gamma(X, \mathcal{H}^n(K)) = E_2^{0,n}$ is an isomorphism for every
$n$. -/
theorem isIso_homologyRightDerivedGlobalSectionsEdge_app (n : ℤ) :
    IsIso ((homologyRightDerivedGlobalSectionsEdge X RΓ α hα n).app K) := by
  obtain ⟨Y, Z, hY, hZ, f, g, h, hT⟩ :=
    DerivedCategory.TStructure.t.exists_triangle K (n - 1) n (by lia)
  have hY' : Y.IsLE (n - 1) := ⟨hY⟩
  have hZ' : Z.IsGE n := ⟨hZ⟩
  have iso (q : ℤ) (hq : q < n) : Nonempty ((DerivedCategory.homologyFunctor X.Modules q).obj Y ≅
      (DerivedCategory.homologyFunctor X.Modules q).obj K) :=
    have : IsIso ((DerivedCategory.homologyFunctor X.Modules q).map f) :=
      DerivedCategory.isIso_homologyMap_mor₁_of_isGE₃ _ hT q n hZ' hq
    ⟨asIso ((DerivedCategory.homologyFunctor X.Modules q).map f)⟩
  have hYq (q : ℤ) : ((DerivedCategory.homologyFunctor X.Modules q).obj Y).IsQuasicoherent := by
    rcases lt_or_ge q n with hq | hq
    · obtain ⟨e⟩ := iso q hq
      exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm (hK q)
    · obtain ⟨O, hO, hO'⟩ := (containsZero_isQuasicoherent X).exists_zero
      exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        (hO.iso (Y.isZero_of_isLE (n - 1) q (by lia))) hO'
  have hYz (q : ℤ) (p : ℕ) (hp : 0 < p) :
      IsZero (((Scheme.Modules.globalSections X).rightDerived p).obj
        ((DerivedCategory.homologyFunctor X.Modules q).obj Y)) := by
    rcases lt_or_ge q n with hq | hq
    · obtain ⟨e⟩ := iso q hq
      exact (hz q p hp).of_iso (((Scheme.Modules.globalSections X).rightDerived p).mapIso e)
    · exact (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff _ p _).2
        (((Scheme.Modules.globalSections X).rightDerivedPlus p).map_isZero
          (Y.isZero_of_isLE (n - 1) q (by lia)))
  have : (Triangle.mk f g h).obj₁.IsLE (n - 1) := hY'
  have : (Triangle.mk f g h).obj₃.IsGE n := hZ'
  exact isIso_derivedHomologyComparison_app_of_distinguished _ RΓ α _ (Triangle.mk f g h) hT n
    (isZero_homology_rightDerivedGlobalSections_of_isLE X RΓ α hα Y hYq hYz (n - 1) n (by lia))
    (isZero_homology_rightDerivedGlobalSections_of_isLE X RΓ α hα Y hYq hYz (n - 1) (n + 1)
      (by lia))

end AlgebraicGeometry

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectDirectImage
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.LocallyBoundedBelow
public import Preliminaries.Categories.Adjunction.CounitHomExt
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaBaseChange
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedSheafHom

/-!
# The support of the derived sheaf Hom of bounded coherent complexes

For a Noetherian scheme $X$ and $E, F \in D^b_{\mathrm{coh}}(X)$, the support of
$R\mathcal{H}om(E, F)$ is contained in $\operatorname{Supp}(E) \cap \operatorname{Supp}(F)$
([Lan26l, §2.6]).

## Main definitions

* `DCAG.CompleteIntersection.derivedPullbackFromSpecStalkDerivedSheafHomIso`: the
  isomorphism $Lt_p^*R\mathcal{H}om(E, F) \cong R\mathcal{H}om(Lt_p^*E, Lt_p^*F)$ for the canonical
  morphism $t_p \colon \operatorname{Spec}(\mathcal{O}_{X,p}) \to X$.

## Main results

* `DCAG.CompleteIntersection.derivedSupp_derivedSheafHom_subset`:
  $\operatorname{Supp}(R\mathcal{H}om(E, F)) \subseteq
  \operatorname{Supp}(E) \cap \operatorname{Supp}(F)$.

## Implementation notes

The derived categories are the standard model.

## References

* [Lan26l], §2.6
* [GW23, Proposition 22.70]
* [Stacks, Tags 0GM7, 056J]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

open DCAG.AlgebraicGeometry.ProperSupportCoherent

variable {X : Scheme.{u}} [IsNoetherian X] (E F : DerivedCategory X.Modules)
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

/-- **[Lan26l, §2.6]**: for a Noetherian scheme $X$, $E, F \in D^b_{\mathrm{coh}}(X)$ and a point
$p$ of $X$, with $t_p \colon \operatorname{Spec}(\mathcal{O}_{X,p}) \to X$ the canonical morphism,
the isomorphism $Lt_p^*R\mathcal{H}om(E, F) \cong R\mathcal{H}om(Lt_p^*E, Lt_p^*F)$ ([GW23,
Proposition 22.70], `AlgebraicGeometry.Scheme.Modules.derivedPullbackDerivedSheafHomIso`): $E$ is
pseudo-coherent, $F$ is bounded below and $t_p$ is flat.

Source statement: $\mathbf{L}(t_p)^\ast \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E,F)
\cong \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(\mathbf{L}(t_p)^\ast E,\mathbf{L}(t_p)^\ast
F)$. -/
def derivedPullbackFromSpecStalkDerivedSheafHomIso (p : X) :
    (Scheme.Modules.derivedPullbackModules (X.fromSpecStalk p)).obj
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F) ≅
      ((DCAG.SheafOfModules.derivedSheafHom (Spec (X.presheaf.stalk p)).sheaf).obj
        (op ((Scheme.Modules.derivedPullbackModules (X.fromSpecStalk p)).obj E))).obj
          ((Scheme.Modules.derivedPullbackModules (X.fromSpecStalk p)).obj F) :=
  have := flat_fromSpecStalk X p
  Scheme.Modules.derivedPullbackDerivedSheafHomIso (X.fromSpecStalk p) E F
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent X E hE)
    (RingedSpace.isLocallyBoundedBelow_of_isBoundedBelow (X := X.toRingedSpace) F hF.1.1)

include hE hF in
/-- **[Lan26l, §2.6]**: for a Noetherian scheme $X$ and $E, F \in D^b_{\mathrm{coh}}(X)$, the
support of $R\mathcal{H}om(E, F)$ is contained in
$\operatorname{Supp}(E) \cap \operatorname{Supp}(F)$.

Source statement: the support of $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E,F)$ is
contained in $\operatorname{Supp}(E) \cap \operatorname{Supp}(F)$.

It follows from `derivedPullbackFromSpecStalkDerivedSheafHomIso`: if $p \notin
\operatorname{Supp}(E) \cap \operatorname{Supp}(F)$, then $Lt_p^*E = 0$ or $Lt_p^*F = 0$. -/
theorem derivedSupp_derivedSheafHom_subset :
    Scheme.Modules.derivedSupp
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F) ⊆
      Scheme.Modules.derivedSupp E ∩ Scheme.Modules.derivedSupp F := by
  intro p hp
  by_contra h
  refine (Scheme.Modules.isZero_derivedPullback_fromSpecStalk_iff _ (fun j ↦
    (isCoherent_homology_derivedSheafHom_of_bounded E F hE hF j).isFiniteType) p).1 ?_ hp
  refine IsZero.of_iso ?_ (derivedPullbackFromSpecStalkDerivedSheafHomIso E F hE hF p)
  rcases not_and_or.1 h with h | h
  · have := RingedSite.additive_derivedSheafHom_flip_obj
      (DCAG.SheafOfModules.ringedSite (Spec (X.presheaf.stalk p)).sheaf)
      ((Scheme.Modules.derivedPullbackModules (X.fromSpecStalk p)).obj F)
    exact Functor.map_isZero ((RingedSite.derivedSheafHomBifunctor
        (DCAG.SheafOfModules.ringedSite (Spec (X.presheaf.stalk p)).sheaf)).flip.obj
          ((Scheme.Modules.derivedPullbackModules (X.fromSpecStalk p)).obj F))
      ((Scheme.Modules.isZero_derivedPullback_fromSpecStalk_iff E
        (fun j ↦ (hE.2 j).isFiniteType) p).2 h).op
  · have := RingedSite.additive_derivedSheafHom_obj
      (X := DCAG.SheafOfModules.ringedSite (Spec (X.presheaf.stalk p)).sheaf)
      ((Scheme.Modules.derivedPullbackModules (X.fromSpecStalk p)).obj E)
    exact Functor.map_isZero ((RingedSite.derivedSheafHomBifunctor
        (DCAG.SheafOfModules.ringedSite (Spec (X.presheaf.stalk p)).sheaf)).obj
          (op ((Scheme.Modules.derivedPullbackModules (X.fromSpecStalk p)).obj E)))
      ((Scheme.Modules.isZero_derivedPullback_fromSpecStalk_iff F
        (fun j ↦ (hF.2 j).isFiniteType) p).2 h)

end DCAG.CompleteIntersection

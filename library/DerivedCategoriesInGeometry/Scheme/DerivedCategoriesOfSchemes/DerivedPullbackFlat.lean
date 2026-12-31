/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackFlatPseudoCoherent
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Derived pullback along a flat morphism of schemes

Let $f \colon Y \to X$ be a flat morphism of schemes.  The derived pullback $Lf^*$ commutes with
the cohomology sheaves and with $R\mathcal{H}om(E, F)$ for $E$ pseudo-coherent and $F$ locally
bounded below ([GW23, Proposition 22.70]), and
$\operatorname{Supp}(Lf^*E) = f^{-1}(\operatorname{Supp}(E))$ when the cohomology sheaves of $E$ are
of finite type.  For the morphism $t_p \colon \operatorname{Spec}(\mathcal{O}_{X,p}) \to X$ it
follows that $Lt_p^*E = 0$ if and only if $p \notin \operatorname{Supp}(E)$.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedPullbackModules`: the functor $Lf^* \colon D(X) \to
  D(Y)$.
* `AlgebraicGeometry.Scheme.Modules.homologyDerivedPullbackIso`: the isomorphism
  $\mathcal{H}^j(Lf^*E) \cong f^*\mathcal{H}^j(E)$.
* `AlgebraicGeometry.Scheme.Modules.derivedPullbackDerivedSheafHomIso`: the isomorphism
  $Lf^*R\mathcal{H}om(E, F) \cong R\mathcal{H}om(Lf^*E, Lf^*F)$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback`:
  $\operatorname{Supp}(Lf^*E) = f^{-1}(\operatorname{Supp}(E))$.
* `AlgebraicGeometry.Scheme.Modules.isZero_derivedPullback_fromSpecStalk_iff`: $Lt_p^*E = 0$ if and
  only if $p \notin \operatorname{Supp}(E)$.

## Implementation notes

The derived categories are the standard model, at which the results of AxiomMath used here are
stated.  The derived pullback is AxiomMath's, stated for the categories of modules on schemes.

## References

* [GW23] U. Görtz, T. Wedhorn, *Algebraic geometry II: cohomology of schemes*, Proposition 22.70
* [Stacks, Tags 079W, 0GM7, 056J]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The derived pullback $Lf^* \colon D(X) \to D(Y)$ along a morphism of schemes
$f \colon Y \to X$, namely
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback` ([Stacks, Tag 079W]) at the
standard model of the derived categories of modules on schemes. -/
def derivedPullbackModules : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom

/-- For a flat morphism of schemes $f \colon Y \to X$, the isomorphisms $\mathcal{H}^j(Lf^*E) \cong
f^*\mathcal{H}^j(E)$, natural in $E$. -/
def homologyDerivedPullbackIso [Flat f] (j : ℤ) :
    derivedPullbackModules f ⋙ DerivedCategory.homologyFunctor Y.Modules j ≅
      DerivedCategory.homologyFunctor X.Modules j ⋙ Scheme.Modules.pullback f :=
  homologyDerivedPullbackIsoOfIsFlat
    f.toLRSHom.toShHom (fun x ↦ Flat.stalkMap f x) j

/-- **[GW23, Proposition 22.70]**, for a flat morphism of schemes
$f \colon Y \to X$: if $E$ is pseudo-coherent and $F$ is locally bounded below, the natural morphism
$Lf^*R\mathcal{H}om(E, F) \to R\mathcal{H}om(Lf^*E, Lf^*F)$ is an isomorphism.  This is
`DCAG.Cohomology.DerivedInternalHomPullback.isIso_derivedPullbackSheafHomMap_of_isPseudoCoherent`
([Stacks, Tag 0GM7] (2)). -/
def derivedPullbackDerivedSheafHomIso [Flat f] (E F : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E)
    (hF : RingedSpace.IsLocallyBoundedBelow X.toRingedSpace F) :
    (derivedPullbackModules f).obj
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F) ≅
      ((DCAG.SheafOfModules.derivedSheafHom Y.sheaf).obj
        (op ((derivedPullbackModules f).obj E))).obj ((derivedPullbackModules f).obj F) :=
  @asIso _ _ _ _ _
    (isIso_derivedPullbackSheafHomMap_of_isPseudoCoherent f.toLRSHom.toShHom
      (fun x ↦ Flat.stalkMap f x) E hE F hF)

/-- For a flat morphism of schemes $f \colon Y \to X$ and an object $E$ of $D(X)$ whose cohomology
sheaves are of finite type, $\operatorname{Supp}(Lf^*E) = f^{-1}(\operatorname{Supp}(E))$
([Stacks, Tag 056J]). -/
theorem derivedSupp_derivedPullback [Flat f] (E : DerivedCategory X.Modules)
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsFiniteType) :
    derivedSupp ((derivedPullbackModules f).obj E) = f ⁻¹' derivedSupp E := by
  rw [derivedSupp_eq_iUnion, derivedSupp_eq_iUnion, Set.preimage_iUnion]
  refine Set.iUnion_congr fun j ↦ ?_
  have := hE j
  exact (SheafOfModules.supp_eq_of_iso ((homologyDerivedPullbackIso f j).app E)).trans
    (DCAG.Modules.supp_pullback f _)

/-- For a point $p$ of a scheme $X$, the morphism $t_p \colon \operatorname{Spec}(\mathcal{O}_{X,p})
\to X$ and an object $E$ of $D(X)$ whose cohomology sheaves are of finite type, $Lt_p^*E = 0$ if and
only if $p \notin \operatorname{Supp}(E)$: the image of $t_p$ consists of the points which
specialize to $p$, and the supports of the cohomology sheaves are closed. -/
theorem isZero_derivedPullback_fromSpecStalk_iff (E : DerivedCategory X.Modules)
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsFiniteType) (p : X) :
    IsZero ((derivedPullbackModules (X.fromSpecStalk p)).obj E) ↔ p ∉ derivedSupp E := by
  have := flat_fromSpecStalk X p
  rw [isZero_iff_derivedSupp_eq_empty, derivedSupp_derivedPullback _ _ hE,
    Set.preimage_eq_empty_iff, Scheme.range_fromSpecStalk]
  refine ⟨fun h hp ↦ Set.disjoint_left.1 h hp specializes_rfl, fun h ↦ Set.disjoint_left.2
    fun q hq hqp ↦ h ?_⟩
  obtain ⟨j, hj⟩ := (mem_derivedSupp_iff E q).1 hq
  have := hE j
  exact (mem_derivedSupp_iff E p).2 ⟨j, hqp.mem_closed (SheafOfModules.isClosed_supp _) hj⟩

end AlgebraicGeometry.Scheme.Modules

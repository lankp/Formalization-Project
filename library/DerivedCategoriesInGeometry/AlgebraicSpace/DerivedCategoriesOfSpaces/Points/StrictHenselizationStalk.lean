/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.DirectImageStalkStrictHenselization
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.ConnectedFibres
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.CanonicalMorphism
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSup
import Preliminaries.Tags.Attribute

/-!
# Support and strict henselizations

The support of an object of the derived category, read off its pullbacks to the strict
henselizations of the local rings.

## Main results

* `AlgebraicSpace.forall_isZero_geometricModuleStalk_iff`: the stalks at a geometric point `x` of
  all cohomology sheaves of an object `E` of `D_qc(X)` vanish if and only if the image of `x` is not
  in the support of `E` ([Stacks, Tag 07TZ]).
* `AlgebraicSpace.isZero_pull_strictHenselizationSpaceHom_iff`: the pullback of an object `E` of
  `D_qc(X)` along the canonical morphism `Spec 𝒪_{X,x} ⟶ X` is zero if and only if the stalks at `x`
  of all its cohomology sheaves are.
* `AlgebraicSpace.supp_subset_tfae`: Lemma 2.18 (4) of [Lan26m]: when the support of an object of
  `D_qc(X)` lies in a set of points `T`.

## References

* [Lan26m] Lank, *Bondal–Orlov localization for klt type singularities*
* [Stacks Project](https://stacks.math.columbia.edu)
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing
open scoped TensorProduct

universe u v

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

namespace DCAG.AlgebraicSpace

/-- The stalks at a geometric point `x` of all cohomology sheaves of an object `E` of `D_qc(X)`
vanish if and only if the image of `x` is not in the support of `E` ([Stacks, Tag 07TZ]). -/
theorem forall_isZero_geometricModuleStalk_iff (x : GeometricPoint B S hS X.1)
    {E : D B S hS X} (hE : Dqc X E) :
    (∀ i : ℤ, Limits.IsZero (geometricModuleStalk B S hS X x
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E))) ↔
      x.image ∉ supp X E := by
  rw [mem_supp_iff_nonempty_cohomologyDegrees, Set.not_nonempty_iff_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun i ↦ ?_
  have : ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2)
    i).obj E).IsQuasicoherentOnSite := hE i
  exact ModuleCat.isZero_iff_subsingleton.trans (not_nontrivial_iff_subsingleton.symm.trans
    (not_congr (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk_of_liesOver B S hS X _ x
      x.image rfl).symm))

/-- The pullback of an object `E` of `D_qc(X)` along the canonical morphism `Spec 𝒪_{X,x} ⟶ X` is
zero if and only if the stalks at `x` of all its cohomology sheaves are. -/
theorem isZero_pull_strictHenselizationSpaceHom_iff (x : GeometricPoint B S hS X.1)
    {E : D B S hS X} (hE : Dqc X E) :
    Limits.IsZero ((pull (strictHenselizationSpaceHom X x)).obj E) ↔ ∀ i : ℤ,
      Limits.IsZero (geometricModuleStalk B S hS X x
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)) := by
  have h (i : ℤ) := (homologyPullIsoOfIsFlat _ (isFlatHom_strictHenselizationSpaceHom x) i
    E).isZero_iff.trans (isZero_modulePullback_strictHenselizationSpaceHom_iff x _ (hE i))
  refine ⟨fun h₀ i ↦ (h i).1 (Functor.map_isZero _ h₀), fun h₀ ↦ ?_⟩
  by_contra h₁
  obtain ⟨i, hi⟩ := DerivedCategory.exists_not_isZero_homology h₁
  exact hi ((h i).2 (h₀ i))

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (4): let `E` be an object of `D_qc(X)`
and `T` a set of points of `X`, closed or not. The following are equivalent: `E` is supported in
`T`; the stalks of all cohomology sheaves of `E` vanish at every geometric point over a point
outside `T`; they vanish at one geometric point over each such point; the pullback of `E` along the
canonical morphism `Spec 𝒪_{X,x} ⟶ X` is zero for every such geometric point `x`; it is zero for one
geometric point over each such point.

Source statement: "Let $T \subseteq |X|$ be a closed subset and $E \in D_{\operatorname{qc}}(X)$.
Then $E$ is supported in $T$ if, and only if, the following condition holds: for every point
$x^\prime \in |X| \setminus T$ and one, equivalently every, geometric point $\overline{x}^\prime$
lying over $x^\prime$, the stalks $\mathcal{H}^i(E)_{\overline{x}^\prime}$ vanish for all $i$. This
holds if, and only if, for all these $x^\prime$, the pullback of $E$ along the morphism $c$ of [(2)]
for $\overline{x}^\prime$ is zero." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-support"]
theorem supp_subset_tfae {E : D B S hS X} (hE : Dqc X E) (T : Set (Pts X)) :
    List.TFAE [supp X E ⊆ T,
      ∀ x : GeometricPoint B S hS X.1, x.image ∉ T → ∀ i : ℤ,
        Limits.IsZero (geometricModuleStalk B S hS X x
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)),
      ∀ p ∉ T, ∃ x : GeometricPoint B S hS X.1, x.image = p ∧ ∀ i : ℤ,
        Limits.IsZero (geometricModuleStalk B S hS X x
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)),
      ∀ x : GeometricPoint B S hS X.1, x.image ∉ T →
        Limits.IsZero ((pull (strictHenselizationSpaceHom X x)).obj E),
      ∀ p ∉ T, ∃ x : GeometricPoint B S hS X.1, x.image = p ∧
        Limits.IsZero ((pull (strictHenselizationSpaceHom X x)).obj E)] := by
  simp only [isZero_pull_strictHenselizationSpaceHom_iff _ hE,
    forall_isZero_geometricModuleStalk_iff _ hE]
  have hex (p : Pts X) : ∃ x : GeometricPoint B S hS X.1, x.image = p :=
    exists_geometricRepresentative B S hS _ p
  have h₁ : (∀ x : GeometricPoint B S hS X.1, x.image ∉ T → x.image ∉ supp X E) ↔
      supp X E ⊆ T :=
    ⟨fun h p hp ↦ by
      obtain ⟨x, rfl⟩ := hex p
      exact by_contra fun hT ↦ h x hT hp, fun h x hT hx ↦ hT (h hx)⟩
  have h₂ : (∀ p ∉ T, ∃ x : GeometricPoint B S hS X.1, x.image = p ∧ x.image ∉ supp X E) ↔
      supp X E ⊆ T :=
    ⟨fun h p hp ↦ by_contra fun hT ↦ by
      obtain ⟨x, rfl, hx⟩ := h p hT
      exact hx hp, fun h p hT ↦ by
      obtain ⟨x, rfl⟩ := hex p
      exact ⟨x, rfl, fun hx ↦ hT (h hx)⟩⟩
  refine List.tfae_of_forall (b := supp X E ⊆ T) ?_
  simp only [h₁, h₂, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_self]

end DCAG.AlgebraicSpace

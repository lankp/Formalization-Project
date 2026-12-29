/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.CoheratorIndependence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedDualExactPairing
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineChartwiseBaseChangeTensorRight
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeIsomorphisms
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.MorphismOfAdjoints
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.DualQuasiPerfect

/-!
# GL26 Proposition 5.12

For `f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`
`f`-quasi-perfect, the canonical morphism `𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` is an
isomorphism, natural in `G` and `B`.

## Main results

* `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect`: **Proposition 5.12**
  (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), from
  `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom` (`UpperShriekPullback.lean`)
  and `tensorComparisonQc_naturality_left` (`UpperShriekPullbackPerfect.lean`).

## References

* [GL26, Proposition 5.12]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace DCAG.Duality DCAG.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open MonoidalCategory in
/-- **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), as stated: let
`f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`
`f`-quasi-perfect.  For `G, B ∈ D_qc(X)` the canonical morphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` is an isomorphism, natural in `B` (it is the
component of a natural transformation in `B`) and in `G`.  A corollary of
`isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom` and
`tensorComparisonQc_naturality_left`.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect, then for all $G,B\in
D_{\operatorname{qc}}(X)$ the canonical morphism
$\mathbf{R}\mathcal{H}om(E,f^\times G)\otimes^{\mathbf{L}}\mathbf{L}f^\ast B\to
\mathbf{R}\mathcal{H}om(E,f^\times(G\otimes^{\mathbf{L}} B))$, which is natural in $G$ and $B$,
is an isomorphism. -/
@[paper GL26 "prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor"]
theorem isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    {Q : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory} (adjY : (AlgebraicSpace.Dqc Y).ι ⊣ Q)
    {QX : D B S hS X ⥤ (AlgebraicSpace.Dqc X).FullSubcategory}
    (adjX : (AlgebraicSpace.Dqc X).ι ⊣ QX)
    (E : (AlgebraicSpace.Dqc Y).FullSubcategory) (hE : RelativelyPerfect.IsQuasiPerfect f E.obj) :
    (∀ G : (AlgebraicSpace.Dqc X).FullSubcategory,
      IsIso (tensorComparisonQcNatTrans f
        ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hXqs
          hYqc f.hom,
          isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2 hYqs
            f.hom⟩
        adjY E G)) ∧
    ∀ {G G' : (AlgebraicSpace.Dqc X).FullSubcategory} (g : G ⟶ G')
      (K : (AlgebraicSpace.Dqc X).FullSubcategory),
      letI := monoidalDqc X
      letI := monoidalDqc Y
      (qcHom adjY E).map ((Duality.upperTimes f
          ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2
            hXqs hYqc f.hom,
            isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2
              hYqs f.hom⟩).map
            g) ▷ (AlgebraicSpace.pullQc f).obj K ≫
          tensorComparisonQc f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2
              hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2
                hYqs f.hom⟩
            adjY E G' K =
        tensorComparisonQc f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2
              hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2
                hYqs f.hom⟩
            adjY E G K ≫
          (qcHom adjY E).map ((Duality.upperTimes f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2
              hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2
                hYqs
                f.hom⟩).map (g ▷ K)) :=
  ⟨fun G ↦ isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom f _ hXqc adjY adjX E
      hE G,
    fun g K ↦ tensorComparisonQc_naturality_left f _ adjY E g K⟩

end DCAG.RelativelyQuasiPerfect

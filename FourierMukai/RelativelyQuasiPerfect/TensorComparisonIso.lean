/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.InternalHom.CoheratorIndependence
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
import FourierMukai.BaseChange.CubeIsomorphisms
import FourierMukai.BaseChange.MorphismOfAdjoints
import FourierMukai.Duality.NonVacuity
import FourierMukai.Mates.Qcqs
import FourierMukai.Perfectness.Characterization
import FourierMukai.RelativelyQuasiPerfect.DualQuasiPerfect
import FourierMukai.Statements.NonVacuity
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartwiseBaseChangeTensorRight
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedDualExactPairing

/-!
# Perfect complexes are dualizable; `Lf^*` braided; GL26 Proposition 5.12 (I)

The results of `FourierMukai/Mates/BraidedPull.lean`, `FourierMukai/Mates/Dualizable.lean` and
`FourierMukai/RelativelyQuasiPerfect/UpperShriekPullbackPerfect.lean`:

* `Mates.exactPairingDqc`: a perfect `E ∈ D_qc(X)` is dualizable with dual
  `R𝓗om(E, 𝒪_X)` (Stacks 0FPU);
* `Mates.pullQcBraided`: `Lg^* : D_qc(X) ⥤ D_qc(X')` is a braided functor;
* `isIso_tensorComparisonQc_of_perf`: GL26 **Proposition 5.12**
  (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), part (I) of its
  proof, for perfect `B` (as in `RelativelyQuasiPerfect.isIso_tensorComparisonQc_of_perf`, for every
  `E ∈ D_qc(Y)`);
* `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom`: GL26 **Proposition 5.12**
  (`RelativelyQuasiPerfect.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom`; the
  canonical morphism is natural in `G` and `B`:
  `RelativelyQuasiPerfect.tensorComparisonQc_naturality_left`,
  `RelativelyQuasiPerfect.tensorComparisonQcNatTrans`).

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`: Stacks 0FPT for `Lg^*`.
* `AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`: Stacks 0E4Q (1).
* `Mates.exactPairingDqc`: A perfect object of `D_qc(X)` is dualizable (Stacks 0FPU).
* `Mates.pullQcBraided`: `Lg^* : D_qc(X) ⥤ D_qc(X')` is braided.
* `isIso_tensorComparisonQc_of_perf`: Proposition 5.12 for perfect `B` …
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS}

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
theorem isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    {Q : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory} (adjY : (AlgebraicSpace.Dqc Y).ι ⊣ Q)
    {QX : D B S hS X ⥤ (AlgebraicSpace.Dqc X).FullSubcategory}
    (adjX : (AlgebraicSpace.Dqc X).ι ⊣ QX)
    (E : (AlgebraicSpace.Dqc Y).FullSubcategory) (hE : RelativelyPerfect.IsQuasiPerfect f E.obj) :
    (∀ G : (AlgebraicSpace.Dqc X).FullSubcategory,
      IsIso (tensorComparisonQcNatTrans f
        ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
          isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩
        adjY E G)) ∧
    ∀ {G G' : (AlgebraicSpace.Dqc X).FullSubcategory} (g : G ⟶ G')
      (K : (AlgebraicSpace.Dqc X).FullSubcategory),
      letI := monoidalDqc X
      letI := monoidalDqc Y
      (qcHom adjY E).map ((Duality.upperTimes f
          ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
            isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩).map
            g) ▷ (AlgebraicSpace.pullQc f).obj K ≫
          tensorComparisonQc f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩
            adjY E G' K =
        tensorComparisonQc f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩
            adjY E G K ≫
          (qcHom adjY E).map ((Duality.upperTimes f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs
                f.hom⟩).map (g ▷ K)) :=
  ⟨fun G ↦ isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom f _ hXqc adjY adjX E
      hE G,
    fun g K ↦ tensorComparisonQc_naturality_left f _ adjY E g K⟩

end FourierMukai.RelativelyQuasiPerfect

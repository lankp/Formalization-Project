/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellentJ2
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.Perfectness.ClassicalGenerators

/-!
# Classical generators over a quasi-excellent base

Let `f : Y ⟶ S'` be a proper morphism to a Noetherian quasi-excellent algebraic space.  Then `Y` is
J-2, and `D^b_coh(Y)` has a classical generator.

## Main results

* `DCAG.SingularityCategory.exists_triangEnvelope_singleton_eq_of_isProperHom` (Setup 4.2).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Setup 4.2, Corollary 3.10,
  Remark 3.13.

## Tags

classical generator, quasi-excellent, J-2, proper morphism
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open AlgebraicSpace DCAG.BaseChange DCAG.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Setup 4.2** (`setup:relatively_perfect_adjoint_pair`), the classical generators: for a proper
morphism `f : Y ⟶ S'` to a Noetherian quasi-excellent algebraic space, `D^b_coh(Y)` has a classical
generator.

Source statement: "By \Cref{cor:classical_generator_for_J2}, each $D^b_{\operatorname{coh}}(Y_i)$
admits a classical generator $G_i$. Indeed, $f_i$ is proper, and hence, finitely presented. Since
$S$ is quasi-excellent, \Cref{rmk:quasi-excellet_is_j-2} says $S$ is $J\textrm{-}2$, and so each
$Y_i$ is $J\textrm{-}2$."  A quasi-compact quasi-separated quasi-excellent algebraic space is
Noetherian (`IsQuasiExcellentSpace.isNoetherianSpace`). -/
@[paper Lan26g "setup:relatively_perfect_adjoint_pair" "(classical generators)"]
theorem exists_triangEnvelope_singleton_eq_of_isProperHom {S' Y : AlgebraicSpaces B S hS}
    (hS' : IsNoetherianSpace S') (hqe : IsQuasiExcellentSpace S') (f : Y ⟶ S')
    (hf : IsProperHom f) :
    ∃ G : D B S hS Y, (ObjectProperty.singleton G).triangEnvelope = DbCoh Y := by
  have hY := isNoetherianSpace_of_isProperHom f hS' hf
  have hfp := isFinitePresentation_of_isFiniteType B S hS Y.2 S'.2 f.hom hS'.2.2 hf.2.1
    (DCAG.IntegralTransform.isQuasiSeparated_of_isProper hf)
  exact exists_triangEnvelope_singleton_eq_of_isJ2 hY.1 hY.2.1 hY.2.2
    (isJ2_of_isLocallyOfFinitePresentationHom (hqe.isJ2 hS'.1 hS'.2.1) f hfp.1)

end DCAG.SingularityCategory

/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukaiSpaces
import FourierMukai.AlgebraicSpace.Conservative.Flat
import FourierMukai.AlgebraicSpace.Conservative.NonVacuity
import FourierMukai.AlgebraicSpace.Conservative.QuasiAffine
import FourierMukai.BaseChange.BoundedCoherent.NonVacuity
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.BaseChange.Properness.Inputs
import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare
import FourierMukai.AlgebraicSpace.Supported.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Separated
import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageSpecFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackFlatExact
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackFlatReflection
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineCanonicalFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardAffineConservative
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothFlat

/-!
# Conservativity over algebraic spaces, unconditional: GL26 Lemmas 2.14, 2.15, 2.18, 3.2

Guisado Villalgordo–Lank (GL26).  The results of `FourierMukai/AlgebraicSpace/Conservative/` use
AxiomMath's theorems directly (in `AlgebraicGeometry.Space`:
`preservesFiniteLimits_modulePullback_of_isFlat_hom`, Stacks 05VQ, 03LU;
`supportOfSheaf_modulePullback_eq_of_isFlat`, 07TZ (3), 03MK; `isFlat_of_isSmooth`, 04TA;
`isZero_of_isZero_derivedModulePushforward_of_isAffineHom`, GL26 cites 0E4R).  Here are their
headline results with the remaining inputs proved:

* **Lemma 2.14** (`lem:faithfully_flat_is_conservative`):
  `Spaces.Conservative.isZero_of_isZero_pull_of_isFlat_of_isSurjective`,
  `Spaces.Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`;
* **Lemma 2.15** (`lem:zero_object_via_covers`): `Spaces.Conservative.tfae_isZero_pull`,
  `Spaces.Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective`;
* **Lemma 3.2** (`lem:quasi-affine_is_conservative`) **as stated in GL26**, for every
  quasi-affine morphism with `Y` quasi-compact quasi-separated and `X` quasi-separated:
  `Spaces.Conservative.isZero_of_isZero_push_of_isQuasiAffineHom`
  (`FourierMukai/AlgebraicSpace/Conservative/QuasiAffine.lean`).

Lemma 3.2: the quasi-compactness of `X` is not a hypothesis (recorded at
`RelativeFM.Spaces.Conservative.isZero_of_isZero_push_of_isQuasiAffineHom`); the statement
is otherwise GL26's.

Non-vacuity: `isZero_of_isZero_push_of_isQuasiAffineHom_nonVacuity` (the identity of an affine
space, which is
quasi-compact and quasi-separated); for Lemmas 2.14 and 2.15,
`Spaces.Conservative.nonVacuity_faithfullyFlat`.

## Main results

* `Spaces.Conservative.isZero_of_isZero_pull_of_isFlat_of_isSurjective`: Lemma 2.14
  (`lem:faithfully_flat_is_conservative`).
* `Spaces.Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`: Lemma 2.14
  (`lem:faithfully_flat_is_conservative`).
* `Spaces.Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective`: Lemma
  2.15, last clause (`lem:zero_object_via_covers`).
* `Spaces.Conservative.tfae_isZero_pull`: Lemma 2.15 (`lem:zero_object_via_covers`).
* `Spaces.Conservative.isZero_of_isZero_push_of_factorization`: Lemma 3.2 for a given factorization.
* `Spaces.Conservative.isZero_of_isZero_push_of_isQuasiAffineHom`: Lemma 3.2
  (`lem:quasi-affine_is_conservative`).
* `isZero_of_isZero_push_of_isQuasiAffineHom_nonVacuity`: Non-vacuity of Lemma 3.2.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Non-vacuity -/

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.2**, unconditional: for an affine object `T₀` of the site, the
represented algebraic space is quasi-compact and quasi-separated, its identity is quasi-affine,
and `D_qc` contains `0`; so `Spaces.Conservative.isZero_of_isZero_push_of_isQuasiAffineHom` applies
to `𝟙`. -/
theorem isZero_of_isZero_push_of_isQuasiAffineHom_nonVacuity (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    Statements.IsQuasiAffineHom (𝟙 (Space.representedSpace T₀)) ∧
      IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS B.contains_terminal (Space.representedSpace T₀).1 ∧
      Spaces.Dqc (Space.representedSpace T₀) (0 : D B S hS (Space.representedSpace T₀)) :=
  have h := Supported.nonVacuity_affine_univ
    B.contains_terminal T₀ hT₀
  ⟨Statements.isQuasiAffineHom_id _, h.1, h.2.1, Dqc_of_isZero (isZero_zero _)⟩

end RelativeFM.SpacesVerified

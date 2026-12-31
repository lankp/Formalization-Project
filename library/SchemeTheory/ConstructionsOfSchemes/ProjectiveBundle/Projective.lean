/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumExists
public import SchemeTheory.ConstructionsOfSchemes.SymmetricSituation.DegreeOneGeneration
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Proper.LocallyProjective
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymSurjective

/-!
# The projective bundle of a module of finite type is projective

For a quasi-coherent module $V$ of finite type on a scheme $X$, the projection
$\operatorname{Proj}_X(\operatorname{Sym}(V)) \to X$ is projective, hence proper.

## Main results

* `DCAG.RelativeProj.isProjective_projectiveBundleToBase`: the projection is projective.

## References

* [Lan26l], the proof of Theorem 5.5 (`thm:global_growth`)
* [Stacks, Tags 01W8, 0B3U]

## Tags

projective bundle, projective morphism
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} (V : X.Modules) [V.IsQuasicoherent]

/-- For a quasi-coherent module $V$ of finite type on a scheme $X$, the projection
$\operatorname{Proj}_X(\operatorname{Sym}(V)) \to X$ is projective: $\operatorname{Sym}(V)$ is
generated in degree one by the module $V$ of finite type
(`AlgebraicGeometry.isProjective_relativeProj_toBase`, [Stacks, Tag 0B3U]). -/
theorem isProjective_projectiveBundleToBase [V.IsFiniteType] :
    IsProjective (projectiveBundleToBase X V) := by
  have hqc := DCAG.SymGraded.isQuasicoherentPieces_of_isQuasicoherent V
  have hfin : ((DCAG.SymGraded.schemeSheafGradedAlgebra V hqc).piece 1).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso (Scheme.Modules.symmetricAlgebraGenIso X V)
  rw [← bundlePresentationIso_inv_comp_toBase V]
  exact IsProjective.comp_iso (bundlePresentationIso V).symm
    (isProjective_relativeProj_toBase (DCAG.SymGraded.schemeSheafGradedAlgebra V hqc)
      (DCAG.SymGraded.isGeneratedInDegreeOne_schemeSheafGradedAlgebra V) hfin)

end DCAG.RelativeProj

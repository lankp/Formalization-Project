/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.Projective
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
import SchemeTheory.MorphismsOfSchemes.HProjective.AmpleBase
import SchemeTheory.MorphismsOfSchemes.Projective.AffineBase
import SchemeTheory.MorphismsOfSchemes.Projective.ProjectiveSchemes
import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjectiveOverAmpleBase

/-!
# Projective bundles on projective bundles

A projective bundle on a projective bundle over an affine scheme $S$ has a closed immersion into
some $\mathbf{P}^n_S$.

## Main results

* `DCAG.RelativeProj.isHProjective_projectiveBundleToBase_comp`
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

/-- A projective bundle on a projective bundle over an affine scheme $S$ is a closed subscheme of
some $\mathbf{P}^n_S$. -/
theorem isHProjective_projectiveBundleToBase_comp {S : Scheme.{u}} [IsAffine S] (F : S.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (Q : (projectiveBundle S F).Modules) [Q.IsQuasicoherent]
    [Q.IsFiniteType] :
    AlgebraicGeometry.IsProjectiveMorphism
      (projectiveBundleToBase _ Q ≫ projectiveBundleToBase S F) := by
  obtain ⟨M, hM, hM'⟩ := DCAG.HProjective.exists_isAmple_of_isAffine S
  exact isProjectiveMorphism_of_isProjective _ M hM' (isProjective_comp_of_hasAmpleInvertibleSheaf
    _ _ ((hasAmpleInvertibleSheaf_iff S).mpr ⟨M, hM, hM'⟩)
      (isProjective_projectiveBundleToBase F) (isProjective_projectiveBundleToBase Q))

end DCAG.RelativeProj

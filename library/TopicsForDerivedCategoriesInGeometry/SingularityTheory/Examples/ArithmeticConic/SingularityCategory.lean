/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.Points
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.RegularTotalSpaces
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleGerm

/-!
# The singularity category of the conic `xy = 25z²` over `ℤ[√-3]`

Let `R = ℤ[√-3]` and let `f : Y ⟶ Spec R` be the conic `xy = 25z²`.  For every étale germ `(U, u)`
of `Spec R` at the point `(5)`, where `Spec R` is regular, the singularity category of
`Y ×_R Spec 𝒪_{U,u}` is not zero.

## Main results

* `DCAG.Examples.ArithmeticConic.isNoetherianSpace_base`: the base is Noetherian.
* `DCAG.Examples.ArithmeticConic.exists_not_isZero_dsg_conic`: the singularity category.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicSpace DCAG.SingularityCategory DCAG.BaseChange

universe u

namespace DCAG.Examples.ArithmeticConic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u})

/-- `Spec ℤ[√-3]` lies in every big fppf site. -/
local notation "hR" => Space.contains_spec_of_countable B BaseRing

/-- The base `Spec R` is a Noetherian algebraic space. -/
theorem isNoetherianSpace_base : IsNoetherianSpace (base hR) :=
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B _ hR).obj (baseObject hR)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec (.of BaseRing.{u})))
  DCAG.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian (baseObject hR)

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the singularity category over `(5)` is not zero:
for every étale germ `(U, u)` of `Spec R` at `(5)`, the category `D_sg(Y ×_R Spec 𝒪_{U,u})` has a
nonzero object.

Source statement: "As $Y\times_S T$ contains $v$, it is not regular, and so
$D_{\operatorname{sg}}(Y\times_S T)$ is nontrivial." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(nontrivial over 5)"]
theorem exists_not_isZero_dsg_conic (s : EtaleGerm (base hR) (pointFive B)) :
    ∃ A : Dsg (pullback (conic hR) s.localHom), ¬ IsZero A := by
  by_contra h
  push Not at h
  have hreg := (isRegularSpace_iff_forall_isZero_dsg (isNoetherianSpace_of_isProperHom
    _ (s.isNoetherianSpace_localSpace (isNoetherianSpace_base B))
    (isProperHom_snd (isProperHom_conic B)))).2 h
  obtain ⟨y, hy, hy5⟩ := pointFive_mem_image_compl_regularLocus B
  exact hy ((s.isRegularSpace_pullback_localHom_iff (isNoetherianSpace_base B)
    (isProperHom_conic B)).1 hreg y hy5)

end DCAG.Examples.ArithmeticConic

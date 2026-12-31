/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/KInjectiveOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.HomComplexAlgebraOpenSubspace

/-!
# The restriction of a K-injective complex to an open subspace

## Main results

* `DCAG.SheafOfModules.isKInjective_openSubspaceRestrictComplex`: the restriction of a K-injective
  complex of modules on a ringed space to an open subspace is K-injective.

## References

* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe v u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-- The forward functor of the open-subspace equivalence is additive: it is the pushforward along
the structure map of the equivalence of ringed sites
(`DCAG.SheafOfModules.pushforward_openSubspacePhi`), which is additive. -/
instance additive_openSubspaceEquiv_functor : (openSubspaceEquiv U).functor.Additive :=
  inferInstanceAs (_root_.SheafOfModules.pushforward.{u} (openSubspacePhi U)).Additive

/-- The complex on the open subspace `U` that corresponds to a K-injective complex on the slice site
over `U` is K-injective. -/
theorem isKInjective_openSubspacePushComplex
    (I : CochainComplex
      (_root_.SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite X.sheaf).over U).O)) ℤ)
    (hI : I.IsKInjective) :
    ((openSubspacePushComplex U).obj I).IsKInjective :=
  let I' : CochainComplex (_root_.SheafOfModules.{u} ((structureSheafRing X).over U)) ℤ := I
  let : I'.IsKInjective := hI
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact (openSubspaceEquiv U).functor
    (openSubspaceEquiv U).inverse (openSubspaceEquiv U).symm.toAdjunction I'

/-- The restriction of a K-injective complex of `O_X`-modules to an open subspace is K-injective. -/
theorem isKInjective_openSubspaceRestrictComplex
    (Q : CochainComplex (_root_.SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (hQ : Q.IsKInjective) :
    (openSubspaceRestrictComplex U Q).IsKInjective :=
  let : Q.IsKInjective := hQ
  isKInjective_openSubspacePushComplex U _
    (DCAG.Cohomology.Localization.isKInjective_over _ _ U Q)

end DCAG.SheafOfModules

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleRingedComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleMorphismsOfSchemes.SmallEtalePostcompose

/-!
# The localization of the small étale site as a ringed site

Let `U` be an object of the small étale site of a scheme `S`, with underlying scheme `Y`. The
localization `S_étale/U` is the small étale site of `Y`, and the structure sheaves agree. Hence the
sheaves of modules on `S_étale/U` are the sheaves of modules on `Y_étale`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.objScheme`: the underlying scheme of an object of the small étale
  site.
* `AlgebraicGeometry.SmallEtale.objRestrictEquivalence`: the equivalence
  `Mod(S_étale/U, 𝒪) ≌ Mod(Y_étale, 𝒪)`.
* `AlgebraicGeometry.SmallEtale.objRestrict`: the restriction of sheaves of modules from `S_étale`
  to `Y_étale`.

## Main results

* `AlgebraicGeometry.SmallEtale.isDenseSubsite_localizationEquivalence_inverse`: the topologies of
  `S_étale/U` and `Y_étale` correspond.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The scheme underlying an object of the small étale site of `S`. -/
abbrev objScheme (U : SmallEtale B S hS) : Scheme.{u} := U.obj.left.obj

/-- The underlying scheme of an object of the small étale site of `S` belongs to the big étale
site. -/
theorem contains_objScheme (U : SmallEtale B S hS) : B.Contains (objScheme B S hS U) :=
  U.obj.left.property

section Object

variable (U : SmallEtale B S hS)

/-- The topologies correspond under the equivalence of the localization of the small étale site
of `S` at `U` with the small étale site of the scheme of `U`. -/
instance isDenseSubsite_localizationEquivalence_inverse :
    (localizationEquivalence B S hS U).inverse.IsDenseSubsite
      ((topology B S hS).over U)
      (topology B (objScheme B S hS U) (contains_objScheme B S hS U)) := by
  rw [← localizationEquivalence_topology B S hS U]
  exact inferInstanceAs ((localizationEquivalence B S hS U).symm.functor.IsDenseSubsite _
    ((localizationEquivalence B S hS U).symm.inverse.inducedTopology _))

/-- The functor from the sheaves of modules on the localization of the small étale site of `S` at
`U` to those on the small étale site of the scheme of `U`. -/
noncomputable abbrev objRestrictFunctor :
    SheafOfModules.{u} ((structureSheaf B S hS).over U) ⥤
      SheafOfModules.{u} (structureSheaf B (objScheme B S hS U) (contains_objScheme B S hS U)) :=
  SheafOfModules.pushforward.{u}
    (𝟙 (DCAG.SheafOfModules.reindexRing
      (topology B (objScheme B S hS U) (contains_objScheme B S hS U))
      (localizationEquivalence B S hS U) ((structureSheaf B S hS).over U)))

/-- The equivalence between the sheaves of modules on the localization of the small étale site of
`S` at `U` and those on the small étale site of the scheme of `U`. -/
noncomputable def objRestrictEquivalence :
    SheafOfModules.{u} ((structureSheaf B S hS).over U) ≌
      SheafOfModules.{u} (structureSheaf B (objScheme B S hS U) (contains_objScheme B S hS U)) :=
  DCAG.SheafOfModules.reindexEquivalence (localizationEquivalence B S hS U)
    ((structureSheaf B S hS).over U)

/-- The restriction of sheaves of modules from the small étale site of `S` to the small étale
site of the scheme of an object `U`. -/
noncomputable abbrev objRestrict :
    SheafOfModules.{u} (structureSheaf B S hS) ⥤
      SheafOfModules.{u} (structureSheaf B (objScheme B S hS U) (contains_objScheme B S hS U)) :=
  SheafOfModules.overFunctor.{u} (structureSheaf B S hS) U ⋙ objRestrictFunctor B S hS U

end Object

end AlgebraicGeometry.SmallEtale

end

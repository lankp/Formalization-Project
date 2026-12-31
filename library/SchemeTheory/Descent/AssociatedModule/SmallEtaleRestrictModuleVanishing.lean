/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleRestrictModuleVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CompactSubset.RestrictionUnivLE
public import Preliminaries.CohomologyOnSites.HigherDirectImage.PushforwardVanishingOnACover
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExactness
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffineAcyclic
public import SchemeTheory.EtaleCohomology.CechComparison.SmallEtaleHigherDirectImageVanishing
public import SchemeTheory.EtaleCohomology.FppfEtaleComparison.ModuleHigherVanishing
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection

/-!
# Higher direct images from the small étale site to the small Zariski site

Let `ε : (S_étale, 𝒪) ⟶ (S_Zar, 𝒪_S)` be the morphism of ringed sites of a scheme `S`. If `𝓜` is a
quasi-coherent module on the small étale site, then `Rᵖ ε_* 𝓜 = 0` for `p > 0`.

## Main results

* `AlgebraicGeometry.SmallEtale.isZero_rightDerived_restrictModule`: the vanishing.

## References

* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
* [Stacks Project, Tag 03P2](https://stacks.math.columbia.edu/tag/03P2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image of sheaves of modules along `ε` is additive. -/
instance pushforward_structureMap_additive :
    (SheafOfModules.pushforward.{u} (structureMap B S hS)).Additive :=
  DCAG.SheafOfModules.pushforward_additive _

/-- The restriction of sheaves of modules to the small Zariski site is additive. -/
instance restrictModule_additive :
    (restrictModule B S hS).Additive :=
  DCAG.SheafOfModules.pushforward_additive _

/-- If `𝓜` is a quasi-coherent module on the small étale site of `S`, then `Rᵖ ε_* 𝓜 = 0` for
`p > 0`. -/
theorem isZero_rightDerived_restrictModule
    (𝓜 : SheafOfModules.{u} (structureSheaf B S hS)) (h𝓜 : 𝓜.IsQuasicoherentOnSite)
    (p : ℕ) (hp : 0 < p) :
    IsZero (((restrictModule B S hS).rightDerived p).obj 𝓜) := by
  refine DCAG.Cohomology.ModuleDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve
    (opensToSmallEtale B S hS) _ _ (structureMap B S hS) p 𝓜 fun V ↦ ?_
  exact ⟨affineOpensPresieve S V, generate_affineOpensPresieve_mem S V, fun W g hg ↦
    isZero_rightDerived_evaluation_of_isAffine B S hS 𝓜 h𝓜 ((opensToSmallEtale B S hS).obj W) hg
      p hp⟩

end AlgebraicGeometry.SmallEtale

end

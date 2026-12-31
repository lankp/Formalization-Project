/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleQuasicoherentTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit

/-!
# Quasi-coherent modules on the small étale site as associated modules

A quasi-coherent module on the small étale site of a scheme `S` is the associated module of its
restriction to the small Zariski site, by the counit of the adjunction.

## Main definitions

* `AlgebraicGeometry.SmallEtale.counitIso`: the counit at a quasi-coherent module, as an
  isomorphism.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The counit at a quasi-coherent module -/

/-- The counit of the adjunction between the associated module and the restriction to the small
Zariski site is an isomorphism at every quasi-coherent module on the small étale site. -/
theorem isIso_counit' (G : SheafOfModules.{u} (structureSheaf B S hS))
    (hG : G.IsQuasicoherentOnSite) :
    IsIso ((associatedModuleAdjunction B S hS).counit.app G) :=
  isIso_counit B S hS G hG (isQuasicoherent_restrictModule B S hS G hG)

/-- A quasi-coherent module on the small étale site of `S` is isomorphic to the associated module
of its restriction to the small Zariski site, by the counit. -/
noncomputable def counitIso (G : SheafOfModules.{u} (structureSheaf B S hS))
    (hG : G.IsQuasicoherentOnSite) :
    (associatedModule B S hS).obj ((restrictModule B S hS).obj G) ≅ G :=
  haveI := isIso_counit' B S hS G hG
  asIso ((associatedModuleAdjunction B S hS).counit.app G)

/-- The isomorphism `counitIso` is given by the counit. -/
@[simp]
theorem counitIso_hom (G : SheafOfModules.{u} (structureSheaf B S hS))
    (hG : G.IsQuasicoherentOnSite) :
    (counitIso B S hS G hG).hom = (associatedModuleAdjunction B S hS).counit.app G :=
  rfl

end AlgebraicGeometry.SmallEtale

end

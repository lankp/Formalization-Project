/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/EquivalenceOfIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineComparisonTransport

/-!
# Quasi-coherent modules on isomorphic schemes

## Main definitions

* `AlgebraicGeometry.quasicoherentModulesEquivOfSchemeIso`: an isomorphism `e : X ≅ Y` gives an
  equivalence `QCoh(𝒪_X) ≌ QCoh(𝒪_Y)`, the restriction along `e.inv`, which is the direct image.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The equivalence of categories of quasi-coherent modules of an isomorphism `e` of schemes: the
restriction along `e.inv`, with inverse the restriction along `e.hom`. -/
noncomputable def quasicoherentModulesEquivOfSchemeIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ≌
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory :=
  have hinv : IsOpenImmersion e.inv := IsOpenImmersion.of_isIso e.inv
  have hhom : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
  DCAG.DerivedQCoh.liftObjectPropertyEquivalence
    (DCAG.DerivedQCoh.modulesRestrictionEquivalence e) _ _
    (fun M hM ↦ @Scheme.Modules.isQuasicoherent_restrictFunctor Y X e.inv hinv M hM)
    (fun N hN ↦ @Scheme.Modules.isQuasicoherent_restrictFunctor X Y e.hom hhom N hN)

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeCoefficients
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral

/-!
# Cohomology and base change for proper morphisms of finite presentation

For `f : X ⟶ Y` proper and of finite presentation, Stacks 0CTM: (1) if `f` is flat and `E` is a
perfect object of `D(𝒪_X)`, then `Rf_*E` is perfect and its formation commutes with arbitrary
base change; (2) if `𝒢` is an `𝒪_X`-module of finite presentation, flat over `Y`, then `Rf_*𝒢`
is perfect and its formation commutes with arbitrary base change. Both are instances of
Stacks 0A1P and 0A1K. With Stacks 0D20 this gives Stacks 0E6A.

## Main results

All names are in the namespace `AlgebraicGeometry.Space`.

* `isPerfect_derivedModulePushforward_and_isIso_baseChange_of_isFlat`: Stacks 0CTM, part (1).

## Implementation notes

The source's part (2) asks `𝒢` to be flat over the base scheme `S`. That reading is false: for
`f` the identity of a nodal curve over a field `k = S` and `𝒢` the skyscraper at the node,
`𝒢` is flat over `S` but `Rf_*𝒢 = 𝒢` is not perfect (the declaration docstring gives the affine
form of this example). The proof (through Stacks 0A1P) uses flatness over `Y`, which is what
part (2) states here.

In part (2) the base change is to `Rf'_*((g')^*𝒢)` with the underived pullback `(g')^*𝒢`, the
form of Stacks 0A1K: since `f` need not be flat, `L(g')^*𝒢` and `(g')^*𝒢` differ in general.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
-- global `HasDerivedCategory` instances in scope here (`Homology/DerivedCategory/LocallySmall` and
-- others) compete with the standard model in which the derived functors used here are stated
attribute [-instance] AlgebraicGeometry.RingedSpace.hasDerivedCategoryOXMod
  DCAG.ModulesOnACategory.QuasiCoherentEquivalence.derivedPresheafCategory
  AlgebraicGeometry.SmallEtale.hasDerivedCategory_smallEtaleRingedSite
  DCAG.DerivedQCoh.hasDerivedCategoryQuasicoherent
attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **Stacks 0CTM, part (1).** Let `f : X ⟶ Y` be proper, flat and of finite presentation, and
let `E ∈ D(𝒪_X)` be perfect. Then `Rf_*E` is perfect, and its formation commutes with arbitrary
base change: for every cartesian square the base change map `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is an
isomorphism. -/
@[stacks 0CTM "(1)"]
theorem isPerfect_derivedModulePushforward_and_isIso_baseChange_of_isFlat (f : X ⟶ Y)
    (hfp : IsProper B S hS f.hom) (hfl : IsFlat B S hS f.hom)
    (hf : IsFinitePresentation B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2)
        ((derivedModulePushforward B S hS f).obj E) ∧
      ∀ {X' Y' : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
        (sq : IsPullback g' f' f g),
        IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
  refine ⟨?_, fun g f' g' sq =>
    isIso_smallEtaleDerivedBaseChangeMap_of_isFlat sq hf.2.1 hf.2.2 hfl E
      (qcohDerived_of_isPerfect_derivedCategoryB X E hE)⟩
  have h := isPerfect_derivedModulePushforward_derivedTensor_single f hf E hE
    (structureSheafModule B S hS X) inferInstance
    (isFlatOver_structureSheafModule B S hS f hfl)
    (hasProperSupport_structureSheafModule B S hS f hfp _)
  exact isPerfect_of_iso B S hS h ((derivedModulePushforward B S hS f).mapIso
    ((smallEtaleDerivedTensorProduct B S hS X).unitNatIso.app E))

end AlgebraicGeometry.Space

end

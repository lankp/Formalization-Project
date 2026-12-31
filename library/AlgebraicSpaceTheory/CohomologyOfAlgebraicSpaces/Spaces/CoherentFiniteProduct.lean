/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentFiniteProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules

/-!
# Finite direct sums of coherent modules

## Main results

* `isCoherentOnSite_pi`, `isCoherentOnSite_biproduct`: a finite product, or biproduct, of coherent
  sheaves of modules on a site is coherent.
* `isCoherent_biproduct`: a finite biproduct of coherent modules on an algebraic space is coherent.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01BY, 03DL, 07UA
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w t

namespace DCAG.SheafOfModules

variable {C : Type t} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A product of finitely many coherent sheaves of modules on a site is coherent. -/
theorem isCoherentOnSite_pi {I : Type*} [Finite I] (M : I → SheafOfModules.{w} R)
    [HasProduct M] (hM : ∀ i, SheafOfModules.IsCoherentOnSite (M i)) :
    SheafOfModules.IsCoherentOnSite (∏ᶜ M) :=
  have : HasBiproduct M := HasBiproduct.of_hasProduct M
  isCoherentOnSite_of_iso (biproduct.isoProduct M)
    (isCoherentOnSite_of_iso (biproduct.isoCoproduct M).symm (isCoherentOnSite_sigma M hM))

/-- A biproduct of finitely many coherent sheaves of modules on a site is coherent. -/
theorem isCoherentOnSite_biproduct {I : Type*} [Finite I] (M : I → SheafOfModules.{w} R)
    [HasBiproduct M] (hM : ∀ i, SheafOfModules.IsCoherentOnSite (M i)) :
    SheafOfModules.IsCoherentOnSite (⨁ M) :=
  isCoherentOnSite_of_iso (biproduct.isoProduct M).symm (isCoherentOnSite_pi M hM)

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- A finite biproduct of coherent modules on an algebraic space is coherent. -/
theorem isCoherent_biproduct {I : Type*} [Finite I] (M : I → Modules.{u, u} B S hS F hF)
    [HasBiproduct M] (hM : ∀ i, IsCoherent B S hS F hF (M i)) :
    IsCoherent B S hS F hF (⨁ M) :=
  have : SheafOfModules.IsCoherentOnSite (⨁ M) :=
    DCAG.SheafOfModules.isCoherentOnSite_biproduct M fun i ↦ (hM i).toIsCoherentOnSite
  isCoherent_of_isCoherentOnSite B S hS F hF (⨁ M)

/-- A finite direct sum of copies of a coherent module on an algebraic space is coherent. -/
theorem isCoherent_biproductConst (M : Modules.{u, u} B S hS F hF)
    (hM : IsCoherent B S hS F hF M) (n : ℕ) :
    IsCoherent B S hS F hF (⨁ fun _ : Fin n ↦ M) :=
  isCoherent_biproduct B S hS F hF (fun _ : Fin n ↦ M) fun _ ↦ hM

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/RegularSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Flat.Localization
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison

/-!
# Regular sections of a sheaf of modules

## Main definitions

* `AlgebraicGeometry.IsRegularSection`: a global section of a sheaf of modules by which
  multiplication is injective.

## References

* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 01WZ](https://stacks.math.columbia.edu/tag/01WZ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe v u w

/-! ### Nonzerodivisors and ring maps -/

namespace AlgebraicGeometry

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A global section is regular when multiplication by it gives a monomorphism
from the structure sheaf to its module sheaf. -/
@[stacks 01WY,
  stacks 0843]
noncomputable abbrev IsRegularSection
    {L : SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
    (s : L.sections) : Prop :=
  Mono (L.unitHomEquiv.symm s)

/-- A regular element of the ring of sections on an affine open has regular germs. -/
theorem isSMulRegular_germ_of_isAffineOpen
    (X : Scheme.{u}) {U : X.Opens} (hU : IsAffineOpen U)
    {s : Γ(X, U)} (hs : IsSMulRegular Γ(X, U) s) (x : U) :
    IsSMulRegular (X.presheaf.stalk x) (X.presheaf.germ U x x.property s) := by
  have := hU.isLocalization_stalk x
  exact hs.of_isLocalization (X.presheaf.stalk x) (hU.primeIdealOf x).asIdeal.primeCompl

end AlgebraicGeometry

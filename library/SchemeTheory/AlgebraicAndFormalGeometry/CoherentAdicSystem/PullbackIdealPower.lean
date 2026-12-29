/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/PullbackIdealPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent

/-!
# Pullback and ideal-power multiples

Let `f : X ⟶ Y` be a morphism of schemes, `𝒥` a quasi-coherent sheaf of ideals on `Y` and
`ℐ = f^{-1}𝒥 𝒪_X` its inverse image, which is `AlgebraicGeometry.Scheme.IdealSheafData.comap`.
For an `𝒪_Y`-module `M` the two subsheaves of `f^*M`

* the image of `f^*(𝒥 ⁿ M) ⟶ f^*M`, and
* `ℐ ⁿ (f^*M)`

agree. The statement proved here is the form in which that agreement is used: a morphism out of
`f^*M` kills the first exactly when it kills the second.

Both directions are affine-local, and `DCAG.IdealSheaf.ideal_comap_appLE` supplies the
affine-local description of `ℐ`: over an affine open `V` of `X` inside the preimage of an affine
open `U` of `Y`, the ideal of `ℐ` on `V` is the image of the ideal of `𝒥` on `U`. One direction
then needs only that the unit of `f^* ⊣ f_*` is `𝒪_Y`-linear; the other needs that the germs of
the unit images generate the stalks of `f^*M`, which is
`DCAG.Algebraization.smul_stalkMap_eq_zero`.

## References

* [Stacks Project, Tag 0887](https://stacks.math.columbia.edu/tag/0887)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.ModuleSkyscraper
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

variable {X Y : Scheme.{u}}

/-- The zero morphism out of the sheaf of modules underlying a subsheaf. Instance search does not
see through `AlgebraicGeometry.Scheme.Modules`, a semireducible definition, to find the zero
morphisms of `X.Modules` for a source presented as a bare `SheafOfModules X.ringCatSheaf`. -/
local instance zeroHomOfSheafOfModules
    (A : SheafOfModules.{u} X.ringCatSheaf) (B : X.Modules) : Zero (A ⟶ B) :=
  HasZeroMorphisms.zero (C := X.Modules) A B

end DCAG.Algebraization

end

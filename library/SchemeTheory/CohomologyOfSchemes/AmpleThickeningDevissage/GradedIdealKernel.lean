/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleThickeningDevissage/GradedIdealKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushPullUnit
public import SchemeTheory.AlgebraicAndFormalGeometry.ClosedPushforward.IdealMultipleKernel
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Pullback
public import SchemeTheory.ConstructionsOfSchemes.DeRham.LineBundle.TotalSpace
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent

/-!
# The kernel of `A ⟶ i_* i^* A` is `ℐ · A` in every degree

Let `v : V ⟶ X` be a closed immersion of schemes and `A` a sheaf of graded `𝒪_X`-algebras. The
canonical homomorphism of sheaves of graded algebras `A ⟶ v_* v^* A` is the unit of
`DCAG.PushforwardGradedAlgebra.pullbackPushforwardGradedAlgebraAdjunction`
(`DCAG.PushforwardGradedAlgebra.gradedUnit`), and its degree-`n` component is the unit of
`f^* ⊣ f_*` on sheaves of modules at `A_n`
(`DCAG.PushforwardGradedAlgebra.pullbackPushforwardGradedAlgebraAdjunction_unit_app_app`).

This file reads the sectionwise kernel off that.
`DCAG.Algebraization.kernelSubmodule_unit_app_eq_idealMultiple` computes the kernel of
the module-level unit at a quasi-coherent module as the subsheaf cut out by the ideal sheaf of
`v`, over *every* open and with no quasi-compactness or affineness; so the graded unit has
sectionwise kernel `ℐ · A_n` in degree `n`, which is the realization of
`⨁_n ℐ ⊗ A_n` as the kernel of `⨁_n A_n ⟶ ⨁_n v_* v^* A_n` that the graded arguments of
[Stacks Project, Tag 09MS] use.

**The two adjunctions are the same adjunction.** The degreewise kernel result is stated over
Mathlib's `AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction` for a morphism of
schemes, and the graded one over
`RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction` for a morphism of ringed spaces.
No bridge is needed: the two are **definitionally equal** at `v.toLRSHom.toShHom`
(`DCAG.AmpleThickeningDevissage.schemeAdjunction_eq_ringedSpaceAdjunction` below, proved by
`rfl`), exactly as `AlgebraicGeometry.Scheme.Modules.pullback` and
`RingedSpaceModuleAdjunction.modulePullback` are
(`AlgebraicGeometry.pullback_scheme_eq`,
`../DerivedAcyclic/Pushforward.lean:101`), and `X.ringCatSheaf` is `structureRingSheaf` of the
underlying ringed space on the nose.

## Main results

* `DCAG.AmpleThickeningDevissage.schemeAdjunction_eq_ringedSpaceAdjunction`: the scheme-level and
  ringed-space-level adjunctions `v^* ⊣ v_*` on sheaves of modules are equal.

## Scope

**No `stacks` attribute is attached.** The statements are about the pieces of a graded algebra,
which is the spelling the twisted Čech argument of
`StacksFrontier/AlgebraicGeometry/TwistedThickeningLift/` runs in. For a closed immersion the
degree-`n` component of the graded unit is moreover an epimorphism with no hypothesis on the piece
(`DCAG.AmpleThickeningDevissage.epi_gradedUnit_app_of_isClosedImmersion`,
`GradedUnitClosedSurjective.lean`).

## References

* [Stacks Project, Tag 09MS](https://stacks.math.columbia.edu/tag/09MS)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 0EL1](https://stacks.math.columbia.edu/tag/0EL1)
* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open RingedSpaceModuleAdjunction DCAG.RingedSpace
open DCAG.Algebraization (idealPowerMultiple kernelSubmodule)

universe u

namespace DCAG.AmpleThickeningDevissage

/-! ### The scheme-level and ringed-space-level adjunctions coincide -/

/-- **`v^* ⊣ v_*` on sheaves of modules has one value under two names.** Mathlib's
`AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction` for a morphism of schemes and
`RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction` for the underlying morphism of
ringed spaces are the same adjunction, both being
`CategoryTheory.SheafOfModules.pullbackPushforwardAdjunction` at the same morphism of sheaves of
rings. This is the module-level counterpart of `AlgebraicGeometry.pullback_scheme_eq`
(`../DerivedAcyclic/Pushforward.lean:101`). -/
theorem schemeAdjunction_eq_ringedSpaceAdjunction {V X : Scheme.{u}} (v : V ⟶ X) :
    Scheme.Modules.pullbackPushforwardAdjunction v =
      modulePullbackPushforwardAdjunction v.toLRSHom.toShHom :=
  rfl

end DCAG.AmpleThickeningDevissage

end

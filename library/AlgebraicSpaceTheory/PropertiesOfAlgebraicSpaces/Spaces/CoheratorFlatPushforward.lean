/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoheratorFlatPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
public import Preliminaries.Tags.StacksAttribute

/-!
# The inclusion of the quasi-coherent modules and the flat inverse image on an algebraic space

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`.  This file
records the exactness inputs of [Stacks, Tag 08GZ]: the inclusion
`ι : QCoh(𝒪_X) ⥤ Mod(𝒪_X)` is exact, and along a flat morphism `f : X ⟶ Y` the inverse image on
quasi-coherent modules is exact.  The comparison `RQ_Y ∘ Rf_* = Φ ∘ RQ_X` of Stacks 08GZ itself is
`AlgebraicGeometry.Space.derivedModulePushforwardCompDerivedCoheratorIso`, in
`StacksFrontier.AlgebraicGeometry.Spaces.CoheratorFlatPushforwardQcqs`, with every input of the
source's proof a result of the development.

## Main results

* `AlgebraicGeometry.Space.abelian_quasicoherentSheaves_algebraicSpace`: the quasi-coherent
  modules on an algebraic space form an abelian category (Stacks 077V, part (1)).
* `AlgebraicGeometry.Space.preservesFiniteLimits_quasicoherentSheavesι` and
  `AlgebraicGeometry.Space.preservesFiniteColimits_quasicoherentSheavesι`: the inclusion of the
  quasi-coherent modules on an algebraic space is exact.

## Implementation notes

Flatness enters in the ringed-topos form `(smallEtaleRingedToposHom B S hS f).IsFlat`, which is
the form in which Stacks 04JC delivers exactness of the inverse image and the form that
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat` consumes; it is
equivalent to flatness of `f` by Stacks 073C,
`AlgebraicGeometry.Space.isFlat_iff_smallEtaleRingedToposHom_isFlat`.

## References

* [Stacks Project, Tag 08GZ](https://stacks.math.columbia.edu/tag/08GZ)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inclusion of the quasi-coherent modules -/

/-- The inclusion `ι : QCoh(𝒪_Z) ⥤ Mod(𝒪_Z)` of the quasi-coherent modules on an algebraic
space into all modules on its small étale ringed site. -/
noncomputable abbrev quasicoherentSheavesι (Z : AlgebraicSpaces B S hS) :
    QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2 ⥤ Modules.{u, u} B S hS Z.1 Z.2 :=
  (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))).ι

/-- **The cokernel clause of Stacks 03M1, part (3), for an algebraic space, unconditionally**:
quasi-coherence of `𝒪_Z`-modules is closed under cokernels.

This is `AlgebraicGeometry.Space.isClosedUnderCokernels_quasicoherentSheaves`, which carries no
hypothesis; registering it as an instance is what lets the abelian structure on `QCoh(𝒪_Z)` be
an instance too. -/
instance isClosedUnderCokernels_quasicoherentSheaves_algebraicSpace
    (Z : AlgebraicSpaces B S hS) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Z.1 Z.2).O))).IsClosedUnderCokernels :=
  isClosedUnderCokernels_quasicoherentSheaves B S hS Z.1 Z.2

/-- **Stacks 077V, part (1), abelian structure, unconditionally on an algebraic space.**  The
quasi-coherent `𝒪_Z`-modules form an abelian category.

This is `AlgebraicGeometry.Space.quasicoherentSheaves_abelian_of_closure` with its three closure
hypotheses discharged: under kernels by
`AlgebraicGeometry.Space.isClosedUnderKernels_quasicoherentSheaves_algebraicSpace`, under
cokernels by
`AlgebraicGeometry.Space.isClosedUnderCokernels_quasicoherentSheaves_algebraicSpace`, and under
finite products by `SheafOfModules.isQuasicoherentOnSite_isClosedUnderFiniteProducts`. -/
noncomputable instance abelian_quasicoherentSheaves_algebraicSpace
    (Z : AlgebraicSpaces B S hS) :
    Abelian (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) :=
  quasicoherentSheaves_abelian_of_closure B S hS Z.1 Z.2

/-- **The inclusion of the quasi-coherent modules on an algebraic space is left exact.**
Quasi-coherence is closed under kernels, so the inclusion creates them, and a functor between
preadditive categories preserving kernels preserves all finite limits. -/
instance preservesFiniteLimits_quasicoherentSheavesι (Z : AlgebraicSpaces B S hS) :
    PreservesFiniteLimits (quasicoherentSheavesι B S hS Z) :=
  SheafOfModules.preservesFiniteLimits_ι_isQuasicoherentOnSite _

/-- **The inclusion of the quasi-coherent modules on an algebraic space is right exact.**
Quasi-coherence is closed under cokernels, so the inclusion creates them, and a functor between
preadditive categories preserving cokernels preserves all finite colimits. -/
instance preservesFiniteColimits_quasicoherentSheavesι (Z : AlgebraicSpaces B S hS) :
    PreservesFiniteColimits (quasicoherentSheavesι B S hS Z) :=
  have : ∀ ⦃A C : QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2⦄ (a : A ⟶ C),
      PreservesColimit (parallelPair a 0) (quasicoherentSheavesι B S hS Z) :=
    fun {_ _} a ↦ ObjectProperty.preservesCokernels_ι _ a
  have : HasFiniteColimits (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) :=
    Abelian.hasFiniteColimits
  have : HasFiniteCoproducts (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) :=
    hasFiniteCoproducts_of_hasFiniteColimits _
  have : HasCoequalizers (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) :=
    hasColimitsOfShape_of_hasFiniteColimits _ _
  Functor.preservesFiniteColimits_of_preservesCokernels _

/-! ### Exactness of the inverse image -/

variable {X Y : AlgebraicSpaces B S hS}

/-- The inverse image of `𝒪`-modules along a morphism of algebraic spaces is right exact, being
a left adjoint. -/
theorem preservesFiniteColimits_modulePullback_smallEtale (f : X ⟶ Y) :
    PreservesFiniteColimits (modulePullback B S hS f) :=
  have : PreservesColimitsOfSize.{0, 0} (modulePullback B S hS f) :=
    (modulePullbackAdjunction B S hS f).leftAdjoint_preservesColimits
  inferInstance

/-- The direct image on quasi-coherent modules is additive, being the corestriction of the
additive direct image of all modules. -/
instance quasicoherentPushforward_additive (f : X ⟶ Y)
    (hpush : PushforwardPreservesQuasicoherence B S hS f) :
    (quasicoherentPushforward B S hS f hpush).Additive :=
  have : (quasicoherentPushforward B S hS f hpush ⋙ quasicoherentSheavesι B S hS Y).Additive :=
    Functor.additive_of_iso
      (F := quasicoherentSheavesι B S hS X ⋙ modulePushforward B S hS f)
      (ObjectProperty.liftCompιIso _ _ _).symm
  Functor.additive_of_comp_faithful _ (quasicoherentSheavesι B S hS Y)

end AlgebraicGeometry.Space

end

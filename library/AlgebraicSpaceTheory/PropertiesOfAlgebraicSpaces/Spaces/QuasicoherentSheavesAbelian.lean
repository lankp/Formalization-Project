/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoheratorFlatPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# The abelian category of quasi-coherent modules on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentSheavesι`: the inclusion of the quasi-coherent modules into
  all modules.
* `AlgebraicGeometry.Space.abelian_quasicoherentSheaves_algebraicSpace`: the quasi-coherent modules
  form an abelian category.

## Main results

* `AlgebraicGeometry.Space.preservesFiniteLimits_quasicoherentSheavesι` and
  `AlgebraicGeometry.Space.preservesFiniteColimits_quasicoherentSheavesι`: the inclusion is exact.
* `AlgebraicGeometry.Space.preservesFiniteColimits_modulePullback_smallEtale`: the pullback of
  modules is right exact.
* `AlgebraicGeometry.Space.quasicoherentPushforward_additive`: the direct image of quasi-coherent
  modules is additive.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inclusion of the quasi-coherent modules -/

/-- The inclusion of the quasi-coherent modules on an algebraic space into all modules. -/
noncomputable abbrev quasicoherentSheavesι (Z : AlgebraicSpaces B S hS) :
    QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2 ⥤ Modules.{u, u} B S hS Z.1 Z.2 :=
  (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))).ι

/-- The cokernel of a morphism of quasi-coherent modules on an algebraic space is quasi-coherent
([Stacks, Tag 03M1] (3)). -/
instance isClosedUnderCokernels_quasicoherentSheaves_algebraicSpace
    (Z : AlgebraicSpaces B S hS) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Z.1 Z.2).O))).IsClosedUnderCokernels :=
  isClosedUnderCokernels_quasicoherentSheaves B S hS Z.1 Z.2

/-- The quasi-coherent modules on an algebraic space form an abelian category ([Stacks, Tag 077V]
(1)). -/
noncomputable instance abelian_quasicoherentSheaves_algebraicSpace
    (Z : AlgebraicSpaces B S hS) :
    Abelian (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) :=
  quasicoherentSheavesAbelianOfClosure B S hS Z.1 Z.2

/-- The inclusion of the quasi-coherent modules into all modules is left exact. -/
instance preservesFiniteLimits_quasicoherentSheavesι (Z : AlgebraicSpaces B S hS) :
    PreservesFiniteLimits (quasicoherentSheavesι B S hS Z) :=
  SheafOfModules.preservesFiniteLimits_ι_isQuasicoherentOnSite _

/-- The inclusion of the quasi-coherent modules into all modules is right exact. -/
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

/-- The pullback of modules along a morphism of algebraic spaces is right exact. -/
theorem preservesFiniteColimits_modulePullback_smallEtale (f : X ⟶ Y) :
    PreservesFiniteColimits (modulePullback B S hS f) :=
  have : PreservesColimitsOfSize.{0, 0} (modulePullback B S hS f) :=
    (modulePullbackAdjunction B S hS f).leftAdjoint_preservesColimits
  inferInstance

/-- The direct image of quasi-coherent modules is additive. -/
instance quasicoherentPushforward_additive (f : X ⟶ Y)
    (hpush : PushforwardPreservesQuasicoherence B S hS f) :
    (quasicoherentPushforward B S hS f hpush).Additive :=
  have : (quasicoherentPushforward B S hS f hpush ⋙ quasicoherentSheavesι B S hS Y).Additive :=
    Functor.additive_of_iso
      (F := quasicoherentSheavesι B S hS X ⋙ modulePushforward B S hS f)
      (ObjectProperty.liftCompιIso _ _ _).symm
  Functor.additive_of_comp_faithful _ (quasicoherentSheavesι B S hS Y)

end AlgebraicGeometry.Space

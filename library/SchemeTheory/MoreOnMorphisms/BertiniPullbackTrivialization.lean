/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniPullbackTrivialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.Factorization
public import SchemeTheory.Divisors.ZeroSchemeProperties

/-!
# Trivializing a pulled-back invertible module

A trivialization `M ≅ 𝒪_Y` of a module on `Y` pulls back to a trivialization of `f^* M` on `X`,
and under it the pullback `f^* s` of a section is represented by the pullback `f^# a` of the
function representing `s`. This is the step that turns the universal section of the Bertini
situation ([Stacks, Tag 0G47]) into the universal linear form on a chart.

## Implementation notes

The equivalence is the composite of `(f^* e)` with the comparison `f^* 𝒪_Y ⟶ 𝒪_X`, both of
which are isomorphisms — the second because the preimage functor on opens is final. Its value
on a pulled-back section is `DCAG.Divisors.pullbackGlobalSections_frame_appTop`.

## References

* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 0G47](https://stacks.math.columbia.edu/tag/0G47)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.Divisors

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
  (e : M ≅ SheafOfModules.unit Y.ringCatSheaf)

section Frame

/-- The pushforward of sheaves of modules along a morphism of schemes is a right adjoint. -/
instance isRightAdjoint_pushforward :
    (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint

/-- The preimage functor on opens along `f` is final. -/
instance final_opensMap_base : (TopologicalSpace.Opens.map f.base).Final :=
  DCAG.Topology.final_opensMap f.base

/-- The comparison `f^* 𝒪_Y ⟶ 𝒪_X`, which is an isomorphism. -/
def unitComparison : (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
    SheafOfModules.unit X.ringCatSheaf :=
  SheafOfModules.pullbackObjUnitToUnit.{u} f.toRingCatSheafHom

/-- The comparison `f^* 𝒪_Y ⟶ 𝒪_X` is an isomorphism. -/
instance isIso_unitComparison : IsIso (unitComparison f) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal f.toRingCatSheafHom

end Frame

end DCAG.Divisors

end

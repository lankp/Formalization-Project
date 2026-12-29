/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/UnitsSheafInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.LocallyRingedSites.InverseImageLocalUnit
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget

/-!
# The units subsheaf of an inverse-image ringed topos

Let `f : Sh(C, J) ⟶ Sh(D, K)` be a morphism of topoi and `Y = (Sh(D, K), O_Y)` a ringed topos.
The source topos carries the inverse-image structure sheaf `f⁻¹O_Y`, and
`AlgebraicGeometry.inverseImageRingedToposHom` is the resulting canonical morphism of ringed
topoi. Stacks 04KR asserts that this morphism is a morphism of *locally* ringed topoi, which by
Stacks 04HA means that its square of units subsheaves is cartesian.

The units subsheaf of a ringed topos is defined sectionwise, as the sheaf of units of the
structure sheaf, and the sections of an inverse image are not describable; so the assertion
cannot be proved from that description. What this file supplies instead is the *categorical*
description: the units subsheaf, paired with the inverse, is the fibre product of the
multiplication of the structure sheaf over its unit section
(`AlgebraicGeometry.RingedTopos.unitsPair_isPullback`). An inverse image is left exact, so it
carries that cartesian square to a cartesian square, which the comparison of products and of
terminal objects identifies with the corresponding square of the inverse-image structure sheaf.
Two cartesian squares over one cospan have canonically isomorphic apexes, and that isomorphism
is the comparison of units subsheaves.

## Main results

* `DCAG.Sheaves.LocalRingedness.pullbackRingSqIso_hom_comp_ringMulHom` and
  `.terminalFrom_comp_ringOneHom_pullback`: the multiplication and the unit section of an
  inverse-image sheaf of rings are the inverse images of the multiplication and the unit
  section.

## Implementation notes

The underlying sheaf of sets of the structure sheaf has two definitionally equal spellings —
`CategoryTheory.Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf O)`, in which the ring
operations are
stated, and `AlgebraicGeometry.RingedTopos.forgetRing.obj O`, in which the units subsheaf is
stated — and likewise the underlying sheaf of sets of an inverse-image structure sheaf is the
inverse image of the underlying sheaf of sets on the nose. Rewriting across such a spelling
makes the target ill-typed at the `implicit` transparency level that `rw` uses, after which no
further rewrite fires, so each statement here names its endpoints: `unitsIncl`,
`inverseImageForgetIso` and `inverseImageUnitsInclComparison` are morphisms carrying the
identification in their result type, and the remaining identifications are discharged by
`exact`, which works at the default transparency level.

`CategoryTheory.IsPullback.compIso` is the transport of a cartesian square along isomorphisms of
the two objects over the base corner; it is what identifies the inverse image of the units
square of `Y` with the units square of the inverse-image structure sheaf.

## References

* [Stacks Project, Tag 04KR](https://stacks.math.columbia.edu/tag/04KR)
* [Stacks Project, Tag 04HA](https://stacks.math.columbia.edu/tag/04HA)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.LocalRingedness

attribute [-instance]
  CategoryTheory.Limits.instHasBinaryProductObjOfPreservesLimitDiscreteWalkingPairPair

namespace AlgebraicGeometry.RingedTopos

universe w v u

variable (X : RingedTopos.{v, u, w}) [X.J.HasSheafCompose (forget RingCat.{w})]

/-- Binary products of sheaves of sets, created by the inclusion into presheaves. Stated
directly: instance search for them otherwise wanders into limits of presheaves of rings and
times out. -/
noncomputable local instance (priority := high) hasBinaryProduct_sheaf_type
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (A B : Sheaf J (Type w)) :
    HasBinaryProduct A B :=
  haveI : HasLimitsOfShape (Discrete WalkingPair) (Sheaf J (Type w)) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (sheafToPresheaf J (Type w))
  HasLimitsOfShape.has_limit _

end AlgebraicGeometry.RingedTopos

/-! ### The ring operations of an inverse-image sheaf of rings -/

namespace DCAG.Sheaves.LocalRingedness

universe w w' v u v' u'

section Pullback

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  (Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w)) [PreservesFiniteProducts Φ]
  (R : Sheaf K RingCat.{w'})

/-- **The inverse image of the unit section.** The unit section of an inverse-image sheaf of
rings is the inverse image of the unit section, read through the comparison of terminal
objects. -/
theorem terminalFrom_comp_ringOneHom_pullback :
    terminal.from (Φ.obj (⊤_ (Sheaf K (Type w')))) ≫
        Sheaf.ringOneHom (pullbackRingSheaf J Φ R) =
      Φ.map (Sheaf.ringOneHom R) := by
  refine Sheaf.hom_ext_sections fun Z t ↦ ?_
  rw [Functor.map_comp_apply, Functor.map_terminalFrom_apply]
  refine (ringOneObj_pullback J Φ R Z).trans ?_
  exact congrArg ((Φ ⋙ Sheaf.sectionsFunctor J Z).map (Sheaf.ringOneHom R))
    (Subsingleton.elim (α := (Φ ⋙ Sheaf.sectionsFunctor J Z).obj
      (⊤_ (Sheaf K (Type w')))) default t)

end Pullback

end DCAG.Sheaves.LocalRingedness

end

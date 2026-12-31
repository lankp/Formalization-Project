/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pushout/SchemePushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Pushout.AffineGluing

/-!
# Pushouts of affine schemes along a closed immersion

## Main results

* `DCAG.Pushout.isPushout_spec_map_of_isPullback_of_surjective`: the spectrum of a fibre product of
  rings `B ×_A A'` with `A' ⟶ A` surjective is a pushout of schemes.
* `DCAG.Pushout.isPushout_specLocallyRingedSpaceMap_of_isPullback`: it is a pushout of locally
  ringed spaces.

## References

* [Stacks Project, Tag 0ET0](https://stacks.math.columbia.edu/tag/0ET0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Pushout

/-- Let `p : A' ⟶ A` be surjective.  Then `Spec` maps a cartesian square of rings on `p` and `q : B
⟶ A` to a pushout of locally ringed spaces. -/
theorem isPushout_specLocallyRingedSpaceMap_of_isPullback
    {A A' B B' : CommRingCat.{u}} (p : A' ⟶ A) (q : B ⟶ A)
    (p' : B' ⟶ B) (q' : B' ⟶ A') (h : IsPullback p' q' q p)
    (hp : Function.Surjective p) :
    IsPushout (Spec.locallyRingedSpaceMap p) (Spec.locallyRingedSpaceMap q)
      (Spec.locallyRingedSpaceMap q') (Spec.locallyRingedSpaceMap p') := by
  have : ReflectsColimitsOfShape WalkingSpan LocallyRingedSpace.forgetToSheafedSpace.{u} :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine IsPushout.flip ?_
  exact IsPushout.of_map_of_faithful LocallyRingedSpace.forgetToSheafedSpace
    (isPushout_specSheafedSpaceMap_of_isPullback p q p' q' h hp)

/-- Let `p : A' ⟶ A` be surjective.  Then `Spec` maps a cartesian square of rings on `p` and `q : B
⟶ A` to a pushout of schemes. -/
@[stacks 0ET0]
theorem isPushout_spec_map_of_isPullback_of_surjective
    {A A' B B' : CommRingCat.{u}} (p : A' ⟶ A) (q : B ⟶ A)
    (p' : B' ⟶ B) (q' : B' ⟶ A') (h : IsPullback p' q' q p)
    (hp : Function.Surjective p) :
    IsPushout (Spec.map p) (Spec.map q) (Spec.map q') (Spec.map p') :=
  IsPushout.of_map_of_faithful Scheme.forgetToLocallyRingedSpace
    (isPushout_specLocallyRingedSpaceMap_of_isPullback p q p' q' h hp)

end DCAG.Pushout

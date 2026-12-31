/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRestrictionAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange

/-!
# Restriction along an étale morphism is left adjoint to the direct image

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction`: for sheaves of sets, restriction
  along an étale morphism is left adjoint to the direct image.

## Main results

* `AlgebraicGeometry.Space.toSpaces_map_spacesEtalePostcompBaseChangeAdjunction_counit`: the counit
  of the adjunction of composition with `h` and base change along `h` is the projection.
* `AlgebraicGeometry.Space.spacesEtalePostcompSheafAdjunction_unit_app`: the unit of the adjunction
  of restriction and direct image on étale spaces is restriction along the projection.

## References

* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U V : AlgebraicSpaces B S hS}

/-! ### The unit of the spaces-étale adjunction -/

/-- The counit of the adjunction of composition with `h` and base change along `h` is the
projection. -/
theorem toSpaces_map_spacesEtalePostcompBaseChangeAdjunction_counit (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) (W : SpacesEtale B S hS V) :
    (SpacesEtale.toSpaces B S hS V).map
        ((spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app W) =
      (spacesBaseChange B S hS h).projection.app W := by
  have key := Adjunction.map_restrictFullyFaithful_counit_app (Over.mapPullbackAdj h)
    (ObjectProperty.fullyFaithfulι (IsEtaleOver B S hS U))
    (ObjectProperty.fullyFaithfulι (IsEtaleOver B S hS V))
    (L := spacesEtalePostcomp B S hS h hh)
    (R := (spacesBaseChange B S hS h).functor)
    (comm1 := (ObjectProperty.liftCompιIso _ _ _).symm)
    (comm2 := (ObjectProperty.liftCompιIso _ _ _).symm) W
  have h2 := congrArg (fun m : (SpacesEtale.inclusion B S hS V).obj
      ((spacesEtalePostcomp B S hS h hh).obj ((spacesBaseChange B S hS h).functor.obj W)) ⟶
      (SpacesEtale.inclusion B S hS V).obj W ↦ m.left) key
  simp only [ObjectProperty.liftCompιIso, Iso.symm_inv, Iso.refl_hom, NatTrans.id_app,
    Over.mapPullbackAdj_counit_app] at h2
  exact h2

/-- The unit of the adjunction of restriction and direct image on étale spaces is restriction along
the projection. -/
theorem spacesEtalePostcompSheafAdjunction_unit_app (h : U ⟶ V) (hh : IsEtale B S hS h.hom)
    (P : Sheaf (SpacesEtale.topology B S hS V) (Type u)) (W : SpacesEtale B S hS V)
    (x : P.obj.obj (op W)) :
    ((spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh).unit.app P).hom.app (op W) x =
      P.obj.map ((spacesEtalePostcompBaseChangeAdjunction B S hS h hh).counit.app W).op x := rfl

/-! ### The adjunction on the small étale sites -/

/-- For sheaves of sets, restriction along an étale morphism is left adjoint to the direct image. -/
noncomputable def smallEtaleSetRestrictionAdjunction (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    smallEtaleSetRestriction B S hS h hh ⊣ smallEtaleDirectImage B S hS h :=
  Adjunction.ofNatIsoLeft
    (((smallEtaleComparisonRestriction B S hS V).asEquivalence.symm.toAdjunction.comp
        (spacesEtalePostcompSheafAdjunction B S hS (Type u) h hh)).comp
      (smallEtaleComparisonRestriction B S hS U).asEquivalence.toAdjunction)
    (smallEtaleSetRestrictionConjIso B S hS h hh).symm

end AlgebraicGeometry.Space

end

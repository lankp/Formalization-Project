/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/StrongSplittingEtaleScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleLocalizationStrongSplitting
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.Splittings
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleLocalizationArrowContainment.StrongSplitting
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeDerealization.SpaceRestriction
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeDerealization.RestrictionIdentityInverse
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeDerealization.RestrictionCompRealization
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.WithSectionScheme

/-!
# A strong splitting on a separated étale neighbourhood which is a scheme

Let `(U, R, s, t, c)` be a groupoid scheme over `S` in the strong splitting situation of
Stacks 04RL at a point `u ∈ U`, and suppose in addition that `s` is flat and locally of finite
presentation.  Then the étale neighbourhood `U' = (R_s/U, e)_{fin}` of Stacks 03FM is a *scheme*
and its projection `g : U' ⟶ U` is *separated* as well as étale, while `R' = R|_{U'}` is still
strongly split over the point of `U'` above `u` whose residue field is `κ(u)`.  This is
**Stacks 04RX**.

The neighbourhood, its point and the splitting are those of Stacks 03FM, available as
`AlgebraicGeometry.Space.exists_stronglySplit_of_strongSplittingSituation`; what Stacks 04RX adds
is that `U'` is a scheme and that `g` is separated.  Both come from the identification of `U'`
with the finite part containing the unit, recorded by
`AlgebraicGeometry.Space.FinitePartUniversalOpen.objectsEquiv` and
`AlgebraicGeometry.Space.FinitePartUniversalOpen.objectProjection_spec`: the finite part of a
separated, flat morphism locally of finite presentation over a scheme is a scheme by
Stacks 04RI part (2) and Stacks 04RR part (4), and its projection is separated by Stacks 04RI
part (1) together with Stacks 04RR part (1).

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_retraction`: if the residue field map
  of a morphism of schemes at a point admits a retraction, it is an isomorphism.  This is why a
  `Spec κ(u)`-valued point of `U'` lying over `u` is a point `u'` of `U'` with `κ(u) = κ(u')`.

## Implementation notes

The neighbourhood is produced as an algebraic space asserted to be representable, and the
splitting is the one of Stacks 04RK read for the restriction of the *realization* of the
groupoid scheme, exactly as in
`AlgebraicGeometry.Space.exists_stronglySplit_of_strongSplittingSituation` for Stacks 03FM and
in `DCAG.Groupoids.GroupoidScheme.exists_etale_separated_scheme_quasiSplitting` for
Stacks 04RY.  The scheme-level notion
`DCAG.Groupoids.GroupoidScheme.StrongSplitting` is not used: a groupoid in algebraic spaces
carries its groupoid structure as a pointwise condition rather than as structure morphisms, so
the composition of the restriction of a realization is not comparable to the composition
supplied by `AlgebraicGeometry.GroupoidScheme.restrict` — the comparison of the two
compositions is the one piece the de-realization of
`StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeDerealization` leaves open, its
arrow spaces being already identified by
`DCAG.Groupoids.GroupoidScheme.restrictionArrowsRealizationIso`.

The point of `U'` above `u` is recorded as Stacks 03FM records it, as a section over
`Spec κ(u)` whose image under `g` is the canonical morphism `Spec κ(u) ⟶ U`.  For a
representable `U'` such a section is a morphism of schemes `Spec κ(u) ⟶ U'`, hence by
`AlgebraicGeometry.Scheme.SpecToEquivOfField` a point `u'` of `U'` above `u` together with a
retraction `κ(u') ⟶ κ(u)` of the residue field map of `g` at `u'`; a retraction of a
homomorphism of fields forces it to be an isomorphism, which is the residue-field clause
`κ(u) = κ(u')` of the tag.

Only flatness and local finite presentation of the *source* are assumed; the tag asks them of
the target as well, so the hypotheses here are weaker than the tag's.  Separatedness and local
finiteness of type of the source and of the target, the finiteness of the stabilizer of `u` and
the quasi-finiteness of `s` along it are the standing hypotheses of Situation 04RL, carried by
`AlgebraicGeometry.Space.StrongSplittingSituation`.  The containments `hS`, `hU`, `hR`, `hP` and
`hK` say that the big fppf site contains the base, object, arrow and composable-pair schemes and
`Spec κ(u)`, which is this library's standing ambient requirement.

## References

* [Stacks Project, Tag 03FM](https://stacks.math.columbia.edu/tag/03FM)
* [Stacks Project, Tag 04RI](https://stacks.math.columbia.edu/tag/04RI)
* [Stacks Project, Tag 04RK](https://stacks.math.columbia.edu/tag/04RK)
* [Stacks Project, Tag 04RL](https://stacks.math.columbia.edu/tag/04RL)
* [Stacks Project, Tag 04RR](https://stacks.math.columbia.edu/tag/04RR)
* [Stacks Project, Tag 04RU](https://stacks.math.columbia.edu/tag/04RU)
* [Stacks Project, Tag 04RX](https://stacks.math.columbia.edu/tag/04RX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- If the residue field map of a morphism of schemes at a point admits a retraction, then it is
an isomorphism.

The retraction is surjective because it is a retraction, and injective because its source is a
field; hence it is bijective, so an isomorphism, and the map it retracts is its inverse. -/
theorem isIso_residueFieldMap_of_retraction {X Y : Scheme.{u}} (f : X ⟶ Y) (p : X)
    (σ : X.residueField p ⟶ Y.residueField (f.base p))
    (hσ : f.residueFieldMap p ≫ σ = 𝟙 (Y.residueField (f.base p))) :
    IsIso (f.residueFieldMap p) := by
  have hinj : Function.Injective σ := RingHom.injective (CommRingCat.Hom.hom σ)
  have hsurj : Function.Surjective σ := by
    have h : Function.Surjective fun x : Y.residueField (f.base p) =>
        σ (f.residueFieldMap p x) := by
      refine fun x => ⟨x, ?_⟩
      have h' := congrArg
        (fun k : Y.residueField (f.base p) ⟶ Y.residueField (f.base p) => k x) hσ
      simpa using h'
    exact Function.Surjective.of_comp h
  have hiso : IsIso σ := (ConcreteCategory.isIso_iff_bijective σ).2 ⟨hinj, hsurj⟩
  have : IsIso (f.residueFieldMap p ≫ σ) := by
    rw [hσ]
    infer_instance
  exact IsIso.of_isIso_comp_right (f.residueFieldMap p) σ

end AlgebraicGeometry.Scheme.Hom

end

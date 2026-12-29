/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorDimensionStalkBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalks
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectThickening
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.StalkMap
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import Preliminaries.SheavesOfModules.StalkRestrictScalars

/-!
# The coefficient stalk of `f^{-1}𝒪_S` and the local ring of the base

Let `f : X ⟶ S` be a morphism of schemes. Condition (2) of Stacks 069C reads `𝒪_X` as a sheaf of
modules over `f^{-1}𝒪_S` on the inverse-image ringed space `(X, f^{-1}𝒪_S)`, and the stalkwise
criterion of Stacks 09U9 turns that into a condition at the stalk ring `(f^{-1}𝒪_S)_x`. Condition
(3) reads the same thing over the local ring `𝒪_{S, f x}` along the stalk map of `f`. This file
identifies the two: at a point `x` of `X` the stalk of
`AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction f` of `𝒪_X[0]`, over `(f^{-1}𝒪_S)_x`, is
`𝒪_{X, x}` placed in degree zero over `𝒪_{S, f x}`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.inverseImageStalkRingEquiv`: the comparison
  `(f^{-1}𝒪_S)_x ≃+* 𝒪_{S, f x}`, read at the `RingCat`-valued stalk the module API uses.

## Main results

* `AlgebraicGeometry.Scheme.Hom.commStalkRingEquiv_comp_ringStalkMap`: the square behind it — the
  stalk of the structural map `f^{-1}𝒪_S ⟶ 𝒪_X`, read through the two comparisons with the
  `CommRingCat`-valued stalks, is the stalk map of `f`.
* `AlgebraicGeometry.Scheme.Hom.isGenuineRelativeTensorFamily_canonical`: the canonical family of
  certificates is pinned to the genuine tensor product, so condition (2) of Stacks 069C is not
  vacuous; `forall_locallyHasFiniteRelativeTorDimension_iff_exists` is the resulting equivalence
  of its universal and existential readings.

## Implementation notes

**Three stalk rings, and the two comparisons between them.** The module API of a ringed space
takes its modules over the `RingCat`-valued stalk of `𝒪 ⋙ forget₂ CommRingCat RingCat`, whereas
`AlgebraicGeometry.Scheme.Hom.stalkMap` and the local rings of a scheme live at the
`CommRingCat`-valued stalk. `SemilinearStalk.commStalkRingEquiv` compares the two, and
`DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso` compares `(f^{-1}𝒪_S)_x` with
`𝒪_{S, f x}`. Composing them is `inverseImageStalkRingEquiv`, and the compatibility of that
composite with the structural map is `commStalkRingEquiv_comp_ringStalkMap`, proved on germs:
each of `SemilinearStalk.ringStalkMap_germ`, `SemilinearStalk.commStalkRingEquiv_germ` and
`DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso_hom_comp_stalkMap` computes one factor
there, and germs are jointly surjective.

**Instance search cannot cross `StrictlyPerfect.structureSheafOfRings`.** That spelling of the
sheaf of rings is a plain `def`, so a `Module` or a `CommRing` instance proved for the stalk of a
variable sheaf of rings is not *found* at it, even though the two are the same structure at
default transparency. The three exactness instances of the stalk functor and the commutativity of
the stalk ring are therefore re-seated here as `local instance`s keyed at the inverse-image ringed
space, and `stalkObjRingIso` — where a `Module` instance on the carrier of a restriction of
scalars is unavoidable — is stated for a *variable* sheaf of rings and instantiated afterwards, so
that every instance in it is synthesised where synthesis succeeds. Writing the same construction
directly at `structureSheafOfRings` fails: the `Semiring` the goal carries comes from
`DCAG.StalkTensor.commRing_stalk` while the one the module category carries comes from
`RingCat`, and the two are interchangeable only at default transparency.

**The object is a single complex, which is what keeps the derived-category work small.** The
object condition (2) is about is `𝒪_X` placed in degree zero, so the two functors it is pushed
through are commuted with `DerivedCategory.singleFunctor` by
`CategoryTheory.Functor.mapDerivedCategorySingleFunctor` and the whole identification happens in
the category of modules; no comparison of composites of derived functors is needed.

`hasTorAmplitudeCanonical_restrictScalars_ringEquiv_obj_iff` duplicates the `private`
`hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff'` of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectThickening`, derived
here from the same
public biconditional on complexes and in the same way; it is a dedup target, and the private copy
should be deleted in favour of this one.

`DCAG.IdealTorsion.unitStalkAddEquiv` of
`Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree` is reused rather than
rebuilt,
and
is the reason that file is imported here; `DCAG.IdealTorsion.Eta.unitStalkAddEquiv` of
`library/Preliminaries/CohomologyOfSheaves/Category/ModuleCat/Sheaf/EtaSheaf.lean` is a second copy
of it and is a
dedup target.

## References

* [Stacks Project, Lemma 36.19.9 (Tag 069C)](https://stacks.math.columbia.edu/tag/069C)
* [Stacks Project, Lemma 20.48.8 (Tag 09U9)](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks Project, Definition 20.48.1 (Tag 08CG)](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance 10000] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

/-- The stalk at `x` of `f⁻¹𝒪_S`, read in `RingCat`, is the local ring `𝒪_{S, f x}`. -/
def inverseImageStalkRingEquiv :
    ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafOfRings.{u}
          (RingedSpace.inverseImage S.toRingedSpace f.base)).obj x) ≃+*
      ToType (S.presheaf.stalk (f.base x)) :=
  (SemilinearStalk.commStalkRingEquiv
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf x).trans
    (DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso f x).commRingCatIsoToRingEquiv

/-- **The comparison between the `RingCat`- and the `CommRingCat`-valued stalk is natural along
the structural map of `f`.** Applied to an element, this says that the stalk of
`f^{-1}𝒪_S ⟶ 𝒪_X` at `x`, read in `RingCat` and transported to the `CommRingCat`-valued stalks,
is the stalk map of `f` precomposed with the comparison `(f^{-1}𝒪_S)_x ≅ 𝒪_{S, f x}`.

Germs are jointly surjective, and on a germ each of the three maps involved is computed by
`SemilinearStalk.ringStalkMap_germ`, `SemilinearStalk.commStalkRingEquiv_germ` and
`DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso_hom_comp_stalkMap`. -/
theorem commStalkRingEquiv_ringStalkMap_inverseImageRingToStructure
    (r : ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings.{u}
        (RingedSpace.inverseImage S.toRingedSpace f.base)).obj x)) :
    SemilinearStalk.commStalkRingEquiv X.presheaf x
        ((SemilinearStalk.ringStalkMap (inverseImageRingToStructure f).hom x).hom r)
      = (f.stalkMap x).hom
          ((DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso f x).hom.hom
            (SemilinearStalk.commStalkRingEquiv
              ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf x r)) := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf ⋙
      forget₂ CommRingCat.{u} RingCat.{u}) r
  refine Eq.trans (congrArg (SemilinearStalk.commStalkRingEquiv X.presheaf x)
    (SemilinearStalk.ringStalkMap_germ (inverseImageRingToStructure f).hom x U hU s)) ?_
  refine Eq.trans (SemilinearStalk.commStalkRingEquiv_germ X.presheaf x U hU _) ?_
  refine Eq.trans ?_ (congrArg (fun z => (f.stalkMap x).hom
      ((DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso f x).hom.hom z))
    (SemilinearStalk.commStalkRingEquiv_germ
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf x U hU s)).symm
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso_hom_comp_stalkMap f x)
    (TopCat.Presheaf.germ
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf U x hU s)).symm
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hU
    (AlgebraicGeometry.inverseImageStructureMap f).hom s).symm

/-- **The coefficient-stalk square.** The stalk at `x` of the structural map `f⁻¹𝒪_S ⟶ 𝒪_X`,
read through the two comparisons with the `CommRingCat`-valued stalks, is the stalk map of `f`.
-/
theorem commStalkRingEquiv_comp_ringStalkMap :
    (SemilinearStalk.commStalkRingEquiv X.presheaf x).toRingHom.comp
        (SemilinearStalk.ringStalkMap (inverseImageRingToStructure f).hom x).hom
      = (f.stalkMap x).hom.comp (inverseImageStalkRingEquiv f x).toRingHom :=
  RingHom.ext fun r => commStalkRingEquiv_ringStalkMap_inverseImageRingToStructure f x r

/-- The stalk functor of the inverse-image ringed space is additive, at the point spelling a
point of `X` presents. -/
local instance additive_stalkFunctor_inverseImage :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u}
        (RingedSpace.inverseImage S.toRingedSpace f.base)) x).Additive :=
  RingedSpace.additive_stalkFunctor _ _

/-- The stalk functor of the inverse-image ringed space is left exact, at the point spelling a
point of `X` presents. -/
local instance preservesFiniteLimits_stalkFunctor_inverseImage :
    PreservesFiniteLimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)) x) :=
  RingedSpace.preservesFiniteLimits_stalkFunctor _ _

/-- The stalk functor of the inverse-image ringed space is right exact, at the point spelling a
point of `X` presents. -/
local instance preservesFiniteColimits_stalkFunctor_inverseImage :
    PreservesFiniteColimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)) x) :=
  RingedSpace.preservesFiniteColimits_stalkFunctor _ _

/-- The algebra structure clause (3) of Stacks 069C reads the local ring `𝒪_{X, x}` over. -/
local instance algebraStalkMap :
    Algebra (ToType (S.presheaf.stalk (f.base x))) (ToType (X.presheaf.stalk x)) :=
  (f.stalkMap x).hom.toAlgebra

/-- The stalk ring of the inverse-image ringed space is commutative, at the point spelling a
point of `X` presents. -/
local instance commRing_stalk_inverseImage :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings.{u}
        (RingedSpace.inverseImage S.toRingedSpace f.base)).obj x)) :=
  RingedSpace.commRing_stalk_structureSheafOfRings _ _

/-! ### The canonical family of certificates is genuine -/

/-- **A genuine family of certificates exists.** The canonical family of
`AlgebraicGeometry.RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily` on the opens of the
inverse-image ringed space is pinned to the tensor product of sheaves of modules of Stacks 06YM
on every open subspace: that is what its `tensor` field is, on the nose. -/
theorem isGenuineRelativeTensorFamily_canonical :
    IsGenuineRelativeTensorFamily f
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily
        (RingedSpace.inverseImage S.toRingedSpace f.base)) :=
  fun _ => rfl

end AlgebraicGeometry.Scheme.Hom

end

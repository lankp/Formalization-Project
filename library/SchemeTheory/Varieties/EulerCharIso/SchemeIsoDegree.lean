/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharIso/SchemeIsoDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import Preliminaries.CohomologyOfSheaves.Perfect.ProperFlatFamily.UniversalDirectImage
public import Preliminaries.Tags.StacksAttribute

/-!
# The degree of a finite locally free sheaf is invariant under an isomorphism of schemes

Let `f : X ⟶ Y` be an isomorphism of schemes over a field `k`, with `g : Y ⟶ Spec k` the
structure morphism of the target. The degree of a finite locally free sheaf of constant rank on
`Y` equals the degree of its pullback on `X`, and the degree of a sheaf on `X` equals the degree
of its direct image on `Y`.

This is the companion, across an isomorphism of *schemes*, of
`AlgebraicGeometry.curveDegree_eq_of_iso`, which is invariance across an isomorphism of
*modules* on one fixed scheme. The two together are what the base cases of the component formula
of Stacks Tag 0AYW need.

## Main definitions

* `AlgebraicGeometry.pushforwardUnitIso`: the direct image of the structure sheaf along an
  isomorphism of schemes is the structure sheaf of the target.

## Implementation notes

`AlgebraicGeometry.curveDegree` is the alternating sum of the dimensions of the cohomology of the
sheaf, minus the rank times the same sum for the structure sheaf, so each of the two statements
needs the cohomology comparison twice: once at the sheaf and once at the structure sheaf.

At the structure sheaf the comparison is `AlgebraicGeometry.pushforwardUnitIso`, that `f_* 𝒪_X`
is `𝒪_Y`. It is **not** constructed here: Mathlib's `SheafOfModules.unitToPushforwardObjUnit` is
the canonical map, and `DCAG.StacksTag0E62.isIso_c_iff_isIso_unitToPushforwardObjUnit` already
says it is invertible exactly when the comparison `f.c` of sheaves of rings is, which for an
isomorphism of schemes it is, one open at a time.

At a pullback the comparison is the unit of
`AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction`, which is invertible because
pullback along an isomorphism is fully faithful; no new instance is needed, Mathlib's
`CategoryTheory.Adjunction.unit_isIso_of_L_fully_faithful` fires.

The local-freeness class does not transport along either comparison, so where a statement
mentions both a sheaf and its image, local freeness of both is an instance hypothesis. This is
why `curveDegree_pullback` is proved directly from the cohomology comparison rather than from
`curveDegree_pushforward`: routing it through the direct image would need local freeness of
`f_*(f^* ℰ)`, which is not available from local freeness of `ℰ`.

## References

* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
* [Stacks Project, Tag 0E62](https://stacks.math.columbia.edu/tag/0E62)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **The direct image of the structure sheaf along an isomorphism of schemes is the structure
sheaf.** -/
def pushforwardUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      SheafOfModules.unit Y.ringCatSheaf :=
  have : IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :=
    (DCAG.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_isIso_unitToPushforwardObjUnit f).1
      ((DCAG.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_isIso_app f).2 fun _ =>
        inferInstance)
  (asIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)).symm

end AlgebraicGeometry

end

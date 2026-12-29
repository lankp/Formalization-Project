/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierDivisorSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.CanonicalSectionRegular
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionModuleUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible

/-!
# The invertible sheaf of an effective Cartier divisor has a nonzero section

Let `D ⊆ X` be an effective Cartier divisor on a nonempty algebraic space.  Multiplication by the
canonical section `1_D` of `𝒪_X(D)` is a nonzero morphism `𝒪_X ⟶ 𝒪_X(D)`.

## The argument

Multiplication by `1_D` is a monomorphism (Stacks 0847, part (1),
`AlgebraicGeometry.Space.canonicalSection_isRegular`).  A zero monomorphism out of `𝒪_X` forces
`𝒪_X ≅ 0`, so every geometric stalk of `𝒪_X` vanishes.  But the stalk of `𝒪_X` at a geometric
point is a local ring, which is not zero, and a nonempty algebraic space has a geometric point
(`AlgebraicGeometry.Space.exists_geometricRepresentative`).

## Main results

* `AlgebraicGeometry.Space.not_isZero_unit_of_nonempty_points`: the structure sheaf of a nonempty
  algebraic space is not zero.

## References

* [Stacks Project, Tag 0841](https://stacks.math.columbia.edu/tag/0841)
* [Stacks Project, Tag 0847](https://stacks.math.columbia.edu/tag/0847)
* [Stacks Project, Tag 0D1R](https://stacks.math.columbia.edu/tag/0D1R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The structure sheaf of a nonempty algebraic space is not zero.**  The stalk of `𝒪_X` at a
geometric point is a local ring, which is nontrivial, whereas the stalks of a zero module are
zero. -/
theorem not_isZero_unit_of_nonempty_points (X : AlgebraicSpaces B S hS)
    (hne : Nonempty (points B S hS X.1)) :
    ¬ IsZero (SheafOfModules.unit (structureRingSheaf B S hS X)) := by
  intro hz
  obtain ⟨y⟩ := hne
  obtain ⟨x, -⟩ := exists_geometricRepresentative B S hS X.1 y
  let O : Modules.{u, u} B S hS X.1 X.2 := SheafOfModules.unit (structureRingSheaf B S hS X)
  have hO : IsInvertibleModule X O := DCAG.SheafOfModules.isInvertible_unit _ _
  have hz' : IsZero O := hz
  have h0 : Subsingleton ((moduleStalkSetFunctor B S hS X x).obj
      (0 : Modules.{u, u} B S hS X.1 X.2)) :=
    subsingleton_moduleStalkSetFunctor_obj_zero B S hS X x
  have hst : Subsingleton ((moduleStalkSetFunctor B S hS X x).obj O) :=
    ((moduleStalkSetFunctor B S hS X x).mapIso hz'.isoZero).toEquiv.subsingleton
  have hlarge := subsingleton_moduleStalkLarge_of_subsingleton_stalkSet B S hS X x
    (smallEtaleRingedTopos B S hS X).O O hst
  let : IsLocalRing ↥(etaleLocalRing B S hS X.1 x) :=
    isLocalRing_etaleLocalRing B S hS X.1 X.2 x
  let : IsLocalRing ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber
      (A := CommRingCat.{u})).obj (smallEtaleRingedTopos B S hS X).O.obj) :=
    (pointStalkRingEquiv B S hS X x).symm.isLocalRing
  obtain ⟨g⟩ := nonempty_linearEquiv_moduleStalkLarge_of_isInvertibleModule B S hS X x O hO
  have : Subsingleton ↥(((etaleSitePoint B S hS X.1 x X.2).presheafFiber
      (A := CommRingCat.{u})).obj (smallEtaleRingedTopos B S hS X).O.obj) :=
    g.toEquiv.symm.subsingleton
  exact not_subsingleton _ this

end AlgebraicGeometry.Space

end

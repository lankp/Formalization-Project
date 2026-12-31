/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallZariskiSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria

/-!
# Open subspaces of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.OpenSubspaces`: the open subspaces of `F`, ordered by inclusion.
* `AlgebraicGeometry.Space.preimageIsoOfLe`: for subfunctors `U ≤ V` of `F`, the inverse image of
  `U` in `V` is isomorphic to `U`.

## Main results

* `AlgebraicGeometry.Space.isOpenSubspace_preimage_of_le`: if `U ≤ V` and `U` is an open subspace
  of `F`, then the inverse image of `U` in `V` is an open subspace of `V`.

## References

* [Stacks Project, Tag 02YZ](https://stacks.math.columbia.edu/tag/02YZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace AlgebraicGeometry.Space

/-- Let `U ≤ V` be subfunctors of `F`. The inverse image of `U` in `V` is the image of the inclusion
`U ⟶ V`. -/
theorem preimage_eq_range_homOfLe {C : Type v} [Category.{w} C] {F : Cᵒᵖ ⥤ Type u}
    {U V : Subfunctor F} (h : U ≤ V) :
    U.preimage V.ι = Subfunctor.range (Subfunctor.homOfLe h) := by
  ext X x
  exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

/-- Let `U ≤ V` be subfunctors of `F`. If `U` is an open subspace of `F`, then its inverse image in
`V` is an open subspace of `V`. -/
theorem isOpenSubspace_preimage_of_le (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U V : Subfunctor F} (h : U ≤ V)
    (hU : IsOpenSubspace B S hS U) : IsOpenSubspace B S hS (U.preimage V.ι) :=
  preimage_eq_range_homOfLe h ▸ isOpenSubspace_of_le B S hS U V hU h

/-- For subfunctors `U ≤ V` of `F`, the inverse image of `U` in `V` is isomorphic to `U`. -/
noncomputable def preimageIsoOfLe {C : Type v} [Category.{w} C] {F : Cᵒᵖ ⥤ Type u}
    {U V : Subfunctor F} (h : U ≤ V) : (U.preimage V.ι).toFunctor ≅ U.toFunctor :=
  have : IsIso (U.fromPreimage V.ι) :=
    ⟨Subfunctor.lift (Subfunctor.homOfLe h) (preimage_eq_range_homOfLe h).ge, rfl, rfl⟩
  asIso (U.fromPreimage V.ι)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The category of open subspaces of an algebraic space, with inclusions as morphisms. -/
@[stacks 02YZ "underlying category"]
abbrev OpenSubspaces :=
  {U : Subfunctor F // IsOpenSubspace B S hS U}

end AlgebraicGeometry.Space

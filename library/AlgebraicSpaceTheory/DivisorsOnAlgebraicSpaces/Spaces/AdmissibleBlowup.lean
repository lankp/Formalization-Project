/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.WeilDivisor
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisor
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.Codimension

/-!
# Blowups and admissible blowups of algebraic spaces

Let `Z` be a closed subspace of an algebraic space `X`. The blowup of `X` in `Z` is the final object
among the algebraic spaces over `X` on which the inverse image of `Z` is an effective Cartier
divisor. For an open subspace `U ⊆ X`, a `U`-admissible blowup is the blowup in a closed subspace of
finite presentation that is disjoint from `U`.

## Main definitions

* `AlgebraicGeometry.Space.CartierOver` is the category of algebraic spaces over `X` on which the
  inverse image of `Z` is an effective Cartier divisor.
* `AlgebraicGeometry.Space.IsBlowupAlong`: a morphism is the blowup of its target in `Z`.
* `AlgebraicGeometry.Space.IsAdmissibleBlowup`: a morphism is a `U`-admissible blowup.

## Main results

* `AlgebraicGeometry.Space.IsBlowupAlong.exists_iso`: two blowups in the same closed subspace are
  isomorphic over `X`.

## Implementation notes

`IsBlowupAlong` is the universal property, so it does not mention the construction of the blowup.
The constructed blowup has it by `AlgebraicGeometry.Space.isBlowupAlong_blowUpAlongHom'`.

## References

* [Stacks Project, Tag 086B](https://stacks.math.columbia.edu/tag/086B)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X X' X'' : AlgebraicSpaces B S hS}

/-! ### The category of a blowup -/

/-- The property of an algebraic space over `X` that the inverse image of the closed subspace
`Z ⊆ X` is an effective Cartier divisor. -/
abbrev IsCartierOver (Z : ClosedSubspaces B S hS X.1) : ObjectProperty (Over X) :=
  fun Y ↦ IsPullbackDefined B S hS Y.hom Z

/-- The category of algebraic spaces over `X` on which the inverse image of `Z` is an effective
Cartier divisor. -/
abbrev CartierOver (Z : ClosedSubspaces B S hS X.1) :=
  (IsCartierOver B S hS Z).FullSubcategory

/-! ### Being the blowup in a closed subspace -/

/-- A morphism `f : X' ⟶ X` of algebraic spaces *is the blowup* of `X` in the closed subspace `Z` if
it is a final object of the category of algebraic spaces over `X` on which the inverse image of `Z`
is an effective Cartier divisor (Stacks 085U). -/
abbrev IsBlowupAlong (Z : ClosedSubspaces B S hS X.1) (f : X' ⟶ X) : Prop :=
  ∃ h : IsCartierOver B S hS Z (Over.mk f),
    Nonempty (IsTerminal (⟨Over.mk f, h⟩ : CartierOver B S hS Z))

namespace IsBlowupAlong

variable {B S hS}

/-- The exceptional divisor of a blowup is an effective Cartier divisor. -/
theorem isPullbackDefined {Z : ClosedSubspaces B S hS X.1} {f : X' ⟶ X}
    (h : IsBlowupAlong B S hS Z f) : IsPullbackDefined B S hS f Z :=
  h.choose

/-- Two blowups of `X` in the same closed subspace are isomorphic over `X`. -/
theorem exists_iso {Z : ClosedSubspaces B S hS X.1} {f : X' ⟶ X} {g : X'' ⟶ X}
    (hf : IsBlowupAlong B S hS Z f) (hg : IsBlowupAlong B S hS Z g) :
    ∃ e : X' ≅ X'', e.hom ≫ g = f := by
  obtain ⟨hf', ⟨tf⟩⟩ := hf
  obtain ⟨hg', ⟨tg⟩⟩ := hg
  exact ⟨(Over.forget X).mapIso
      ((ObjectProperty.ι (IsCartierOver B S hS Z)).mapIso (tf.uniqueUpToIso tg)),
    Over.w ((ObjectProperty.ι (IsCartierOver B S hS Z)).map (tf.uniqueUpToIso tg).hom)⟩

end IsBlowupAlong

/-! ### Admissible blowups -/

/-- For an open subspace `U ⊆ X`, a morphism `f : X' ⟶ X` of algebraic spaces is a *`U`-admissible
blowup* if it is the blowup of `X` in a closed subspace `Z` that is disjoint from `U` and whose
inclusion is of finite presentation. -/
@[stacks 086B]
abbrev IsAdmissibleBlowup (U : OpenSubspaces B S hS X.1) (f : X' ⟶ X) : Prop :=
  ∃ Z : ClosedSubspaces B S hS X.1,
    IsFinitePresentation B S hS Z.1.ι ∧
      Disjoint (subspacePointSet B S hS X.1 U.1) (subspacePointSet B S hS X.1 Z.1) ∧
        IsBlowupAlong B S hS Z f

variable {B S hS}

/-- The blowup of `X` in a closed subspace of finite presentation that is disjoint from `U` is a
`U`-admissible blowup. -/
theorem isAdmissibleBlowup_of_isBlowupAlong {U : OpenSubspaces B S hS X.1}
    {Z : ClosedSubspaces B S hS X.1} {f : X' ⟶ X}
    (hfp : IsFinitePresentation B S hS Z.1.ι)
    (hdisj : Disjoint (subspacePointSet B S hS X.1 U.1) (subspacePointSet B S hS X.1 Z.1))
    (hb : IsBlowupAlong B S hS Z f) : IsAdmissibleBlowup B S hS U f :=
  ⟨Z, hfp, hdisj, hb⟩

end AlgebraicGeometry.Space

end

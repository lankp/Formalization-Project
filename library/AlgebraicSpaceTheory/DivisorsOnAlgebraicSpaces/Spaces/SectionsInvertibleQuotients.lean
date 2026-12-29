/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionsInvertibleQuotients.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.PicardFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCoherence
public import Preliminaries.Tags.StacksAttribute

/-!
# Sections of a morphism of algebraic spaces and invertible quotients

Let `S` be a scheme, let `X` be an algebraic space over `S` and let `ℰ` be an `𝒪_X`-module on
the small étale site of `X`.  Tag 0B4I asserts that the sections of the projection
`𝐏(ℰ) ⟶ X` of the projective bundle of `ℰ` are in bijection with the surjections of `ℰ` onto an
invertible `𝒪_X`-module, taken up to isomorphism of the target; that such a section is a closed
immersion; and that the conormal sheaf of the section is `ker(ℰ ⟶ ℒ) ⊗ ℒ^{⊗ -1}`.

This file constructs the bijection, as in the scheme-level statement of Tag 0B3V, through a
*tautological datum* on the projection.  For a morphism `π : P ⟶ X` of algebraic spaces a
tautological datum is an invertible `𝒪_P`-module together with a surjection onto it from
`π^*ℰ`; on `𝐏(ℰ)` it is `𝒪(1)` with the universal surjection of Tag 01O4.  A section `σ` of `π`
yields an invertible quotient of `ℰ`, by pulling the datum's surjection back along `σ` and using
`σ ≫ π = 𝟙 X` to identify `σ^*π^*ℰ` with `ℰ`.  The bijectivity of the induced map on
isomorphism classes is the mapping-in half of the universal property of relative `Proj`,
`AlgebraicGeometry.Space.TautologicalDatum.IsUniversal`.

## Main definitions

* `AlgebraicGeometry.Space.InvertibleQuotient`: a surjection from an `𝒪_X`-module onto an
  invertible `𝒪_X`-module, with `AlgebraicGeometry.Space.InvertibleQuotient.IsEquivalent`,
  `AlgebraicGeometry.Space.invertibleQuotientSetoid` and
  `AlgebraicGeometry.Space.InvertibleQuotientClass` recording when two of them are identified.

## Implementation notes

The statements are for an arbitrary morphism `π` of algebraic spaces carrying a tautological
datum, in place of the projection of `𝐏(ℰ)`, and `IsUniversal` is a hypothesis, equivalent to
the bijection by `isUniversal_of_equiv`.  The two other assertions of Tag 0B4I, that a section is
a closed immersion and the description of its conormal sheaf, are not covered.

The pseudofunctoriality `AlgebraicGeometry.Space.ModulePushforwardCoherence` of Stacks 03LU is a
hypothesis; only its unit law `(𝟙 X)^* ≅ 𝟭` is used, in `sectionPullbackIso`.  Quasi-coherence of
`ℰ` is not assumed: the statements hold for every `𝒪_X`-module.

## References

* [Stacks Project, Tag 0B4I](https://stacks.math.columbia.edu/tag/0B4I)
* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 0B8P](https://stacks.math.columbia.edu/tag/0B8P)
* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Invertible quotients of an `𝒪_X`-module -/

/-- An invertible quotient of an `𝒪_X`-module `E` on an algebraic space `X`: a surjection of `E`
onto an invertible `𝒪_X`-module. -/
structure InvertibleQuotient (X : AlgebraicSpaces B S hS)
    (E : Modules.{u, u} B S hS X.1 X.2) where
  /-- The invertible module the quotient maps onto. -/
  L : Modules.{u, u} B S hS X.1 X.2
  /-- It is invertible. -/
  invertible : IsInvertibleModule X L
  /-- The quotient map. -/
  q : E ⟶ L
  /-- It is surjective. -/
  epi : Epi q

namespace InvertibleQuotient

variable {X : AlgebraicSpaces B S hS} {E : Modules.{u, u} B S hS X.1 X.2}

/-- Two invertible quotients of `E` are equivalent when some isomorphism of their targets
carries the first quotient map to the second. -/
def IsEquivalent (Q R : InvertibleQuotient X E) : Prop :=
  ∃ α : Q.L ≅ R.L, Q.q ≫ α.hom = R.q

/-- An invertible quotient is equivalent to itself. -/
theorem IsEquivalent.refl (Q : InvertibleQuotient X E) : Q.IsEquivalent Q :=
  ⟨Iso.refl _, by simp⟩

/-- If `Q` is equivalent to `R`, then `R` is equivalent to `Q`. -/
theorem IsEquivalent.symm {Q R : InvertibleQuotient X E} (h : Q.IsEquivalent R) :
    R.IsEquivalent Q := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α.symm, by rw [Iso.symm_hom, ← hα, Category.assoc, α.hom_inv_id, Category.comp_id]⟩

/-- If `Q` is equivalent to `R` and `R` to `T`, then `Q` is equivalent to `T`. -/
theorem IsEquivalent.trans {Q R T : InvertibleQuotient X E} (h : Q.IsEquivalent R)
    (h' : R.IsEquivalent T) : Q.IsEquivalent T := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := h'
  exact ⟨α ≪≫ β, by rw [Iso.trans_hom, ← Category.assoc, hα, hβ]⟩

end InvertibleQuotient

/-- Equivalence of invertible quotients is an equivalence relation. -/
def invertibleQuotientSetoid (X : AlgebraicSpaces B S hS)
    (E : Modules.{u, u} B S hS X.1 X.2) : Setoid (InvertibleQuotient X E) where
  r := InvertibleQuotient.IsEquivalent
  iseqv :=
    ⟨InvertibleQuotient.IsEquivalent.refl, InvertibleQuotient.IsEquivalent.symm,
      InvertibleQuotient.IsEquivalent.trans⟩

/-- The isomorphism classes of invertible quotients of `E`. -/
abbrev InvertibleQuotientClass (X : AlgebraicSpaces B S hS)
    (E : Modules.{u, u} B S hS X.1 X.2) :=
  Quotient (invertibleQuotientSetoid X E)

end AlgebraicGeometry.Space

end

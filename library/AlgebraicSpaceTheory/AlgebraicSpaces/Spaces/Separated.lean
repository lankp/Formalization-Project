/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Separated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCover
public import Preliminaries.SitesAndSheaves.Localization.Relocalize

/-!
# Separation properties of algebraic spaces

An algebraic space over a scheme `S` is separated, or quasi-separated, *over `S`* if its diagonal
is a closed immersion, or quasi-compact.  It is Zariski locally quasi-separated over `S` if it has
a Zariski covering by open subspaces that are quasi-separated over `S`.

The absolute properties are those over `Spec ℤ`, for the space viewed over `Spec ℤ`.

## Main definitions

* `AlgebraicGeometry.Space.IsSeparatedOver`, `AlgebraicGeometry.Space.IsQuasiSeparatedOver`,
  `AlgebraicGeometry.Space.IsZariskiLocallyQuasiSeparatedOver`: the properties over `S`.
* `AlgebraicGeometry.Space.viewOverIntegers`: a presheaf over `S`, viewed over `Spec ℤ`.
* `AlgebraicGeometry.Space.IsAbsolutelySeparated`,
  `AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated`,
  `AlgebraicGeometry.Space.IsAbsolutelyZariskiLocallyQuasiSeparated`: the absolute properties.

## References

* [Stacks Project, Tag 02X5](https://stacks.math.columbia.edu/tag/02X5)
* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Separation properties relative to the base scheme -/

/-- **Stacks 02X5.** An algebraic space over `S` is *separated over `S`* if its diagonal is a closed
immersion. -/
@[stacks 02X5 "separated"]
abbrev IsSeparatedOver (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  IsClosedImmersion B S hS (diag F)

/-- **Stacks 02X5.** An algebraic space over `S` is *quasi-separated over `S`* if every represented
base change of its diagonal is quasi-compact. -/
@[stacks 02X5 "quasi_separated"]
abbrev IsQuasiSeparatedOver (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS))) (diag F)

/-- **Stacks 02X5.** An algebraic space over `S` is *Zariski locally quasi-separated over `S`* if
it has a Zariski covering by open subspaces that are quasi-separated over `S`. -/
@[stacks 02X5 "zariski_locally_quasi_separated"]
abbrev IsZariskiLocallyQuasiSeparatedOver (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (I : Type u) (U : I → Subfunctor F),
    IsZariskiCover B S hS I U ∧ ∀ i, IsQuasiSeparatedOver B S hS (U i).toFunctor

/-! ### Absolute separation properties -/


/-- A presheaf on the big fppf site of `S`, viewed on that of the terminal scheme `Spec ℤ` (Stacks
03I5). -/
noncomputable abbrev viewOverIntegers (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u :=
  (OverShriek.relocalizePresheafFunctor
    (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal)).obj F

/-- **Stacks 03BS, part (1).** An algebraic space is *separated* if it is separated over `Spec ℤ`.
-/
@[stacks 03BS "part (1): separated"]
abbrev IsAbsolutelySeparated (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  IsSeparatedOver B (⊤_ Scheme.{u}) B.contains_terminal (viewOverIntegers B S hS F)

/-- **Stacks 03BS, part (3).** An algebraic space is *quasi-separated* if it is quasi-separated
over `Spec ℤ`. -/
@[stacks 03BS "part (3): quasi-separated"]
abbrev IsAbsolutelyQuasiSeparated (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  IsQuasiSeparatedOver B (⊤_ Scheme.{u}) B.contains_terminal (viewOverIntegers B S hS F)

/-- **Stacks 03BS, part (4).** An algebraic space is *Zariski locally quasi-separated* if it is so
over `Spec ℤ`. -/
@[stacks 03BS "part (4): Zariski locally quasi-separated"]
abbrev IsAbsolutelyZariskiLocallyQuasiSeparated
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  IsZariskiLocallyQuasiSeparatedOver B (⊤_ Scheme.{u}) B.contains_terminal
    (viewOverIntegers B S hS F)

end AlgebraicGeometry.Space

/-! ### Restriction and extension along a morphism `S ⟶ S'` of the site (Stacks 03I5) -/

add_to_stacks 03I5 "part (1), base-change construction"
  CategoryTheory.OverShriek.relocalizeRestrict
add_to_stacks 03I5 "part (2), lower-shriek construction"
  CategoryTheory.OverShriek.relocalizePresheafFunctor

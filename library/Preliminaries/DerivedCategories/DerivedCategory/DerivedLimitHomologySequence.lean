/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedLimitHomologySequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ExactSequence
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.HomotopyLimit

/-!
# The cohomology sequence of a derived inverse limit

Let `A` be an abelian category with countable products, let `(Kₙ)` be an inverse system in
`D(A)` indexed by `ℕ`, and let `L` be a derived limit of that system, so that `L` sits in a
distinguished triangle `L ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ L⟦1⟧` whose middle map is the difference map
`(xₙ) ↦ (xₙ - fₙ₊₁(xₙ₊₁))`. Taking the long exact homology sequence of that triangle gives a
five-term exact sequence

`Hᵖ⁻¹(∏ Kₙ) ⟶ Hᵖ⁻¹(∏ Kₙ) ⟶ Hᵖ(L) ⟶ Hᵖ(∏ Kₙ) ⟶ Hᵖ(∏ Kₙ)`

whose outer two maps are the homology of the difference map. If moreover countable products in
`A` are exact then homology commutes with them, so the four outer terms may be rewritten as
products of homology objects, and under that rewriting the outer maps become the difference map
of the inverse system of homology objects.

## Main definitions

* `DCAG.DerivedLimit.inverseSystemDifference` is the difference map `1 - shift` on the product
  of a countable inverse system in a preadditive category.

## Main results

* `DCAG.DerivedLimit.map_inverseSystemDifference_comp_piComparison`: an additive functor
  intertwines the difference map of a system with the difference map of the image system,
  through the canonical product comparison.

## Implementation notes

The source of this statement (Stacks 0947(7), see the references) is set on a site with enough
weakly contractible objects, where the exactness of countable products of sheaves of modules is
what makes homology commute with them. That hypothesis is used *only* through the exactness of
countable products, so the statement is proved here for an arbitrary abelian category `A`
satisfying `HasExactLimitsOfShape (Discrete ℕ) A`. Specializing `A` to the category of modules
over a sheaf of rings on such a site recovers the source's statement, and nothing about sites,
sheaves or weak contractibility is needed here.

`HasProductsOfShape ℕ (DerivedCategory A)` is listed as a hypothesis even though it is
derivable from the other three (it is Stacks 07KC(1),
`DCAG.DerivedProducts.hasProductsOfShape_nat`). Taking it as a hypothesis rather than deriving it
in the file keeps the products appearing in the statement the ones instance search finds at the
use site, instead of a second, propositionally equal copy produced by the derivation; the two
are not definitionally equal, and `piComparison` mentions them.

The outer two maps and the connecting map are pinned, not existentially quantified: the two
identifications `ePrev` and `eCur` are required to have the canonical `piComparison` morphisms
as their forward maps, so the sequence produced is the canonical one and not merely some exact
sequence with the right objects. The first and last morphisms of the triangle remain
existentially quantified, exactly as in `IsDerivedLimit`, because a derived limit determines
them only up to non-unique isomorphism.

The exactness assertion is the five-term exactness of the long homology sequence, obtained as
the `δ₀` of Mathlib's `Functor.homologySequenceComposableArrows₅` for the homological functor
`DerivedCategory.homologyFunctor A 0` with its `ShiftSequence ℤ` structure, transported along
the product comparisons. Since `mk₅ f g h i j` is by definition `(mk₄ g h i j).precomp f`, that
`δ₀` is the required `mk₄` on the nose.

## References

* [Stacks Project, Tag 0945](https://stacks.math.columbia.edu/tag/0945), Proposition 0947(7)
* [Stacks Project, Tag 08TC](https://stacks.math.columbia.edu/tag/08TC)
* [Stacks Project, Tag 07KC](https://stacks.math.columbia.edu/tag/07KC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u v' u'

namespace DCAG.DerivedLimit

/-- The difference morphism `1 - shift` on the product of a countable inverse system `(Kₙ)` in a
preadditive category: its `n`-th component sends `(xᵢ)` to `xₙ - fₙ₊₁(xₙ₊₁)`. -/
public noncomputable def inverseSystemDifference {D : Type u} [Category.{v} D] [Preadditive D]
    (K : ℕᵒᵖ ⥤ D) [HasProduct fun n : ℕ => K.obj ⟨n⟩] :
    (∏ᶜ fun n : ℕ => K.obj ⟨n⟩) ⟶ (∏ᶜ fun n : ℕ => K.obj ⟨n⟩) :=
  Pi.lift fun n : ℕ =>
    Pi.π (fun n : ℕ => K.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ => K.obj ⟨n⟩) (n + 1) ≫
        K.map (homOfLE (Nat.le_succ n)).op

/-- The `n`-th component of `inverseSystemDifference K` is `πₙ - πₙ₊₁ ≫ fₙ₊₁`. -/
@[reassoc (attr := simp)]
public lemma inverseSystemDifference_comp_π {D : Type u} [Category.{v} D] [Preadditive D]
    (K : ℕᵒᵖ ⥤ D) [HasProduct fun n : ℕ => K.obj ⟨n⟩] (n : ℕ) :
    inverseSystemDifference K ≫ Pi.π (fun n : ℕ => K.obj ⟨n⟩) n =
      Pi.π (fun n : ℕ => K.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ => K.obj ⟨n⟩) (n + 1) ≫
          K.map (homOfLE (Nat.le_succ n)).op :=
  Pi.lift_comp_π _ _

/-- An additive functor intertwines the difference map of a countable inverse system with the
difference map of the image system, through the canonical product comparison. -/
public lemma map_inverseSystemDifference_comp_piComparison
    {D : Type u} [Category.{v} D] [Preadditive D]
    {B : Type u'} [Category.{v'} B] [Preadditive B] (F : D ⥤ B) [F.Additive]
    (K : ℕᵒᵖ ⥤ D) [HasProduct fun n : ℕ => K.obj ⟨n⟩] [HasProductsOfShape ℕ B] :
    F.map (inverseSystemDifference K) ≫ piComparison F (fun n : ℕ => K.obj ⟨n⟩) =
      piComparison F (fun n : ℕ => K.obj ⟨n⟩) ≫ inverseSystemDifference (K ⋙ F) := by
  have key (n : ℕ) :
      inverseSystemDifference (K ⋙ F) ≫ Pi.π (fun n : ℕ => F.obj (K.obj ⟨n⟩)) n =
        Pi.π (fun n : ℕ => F.obj (K.obj ⟨n⟩)) n -
          Pi.π (fun n : ℕ => F.obj (K.obj ⟨n⟩)) (n + 1) ≫
            F.map (K.map (homOfLE (Nat.le_succ n)).op) :=
    Pi.lift_comp_π _ _
  refine Pi.hom_ext _ _ fun n ↦ ?_
  rw [Category.assoc, piComparison_comp_π, ← F.map_comp, inverseSystemDifference_comp_π,
    Category.assoc, key, F.map_sub, Functor.map_comp, Preadditive.comp_sub,
    piComparison_comp_π, piComparison_comp_π_assoc]

end DCAG.DerivedLimit

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingBaseChange/FibreDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekBounded
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Dualizing
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein

/-!
# The relative dualizing complex and the fibres of a morphism

Let `S` be a Noetherian scheme and `f : X ⟶ Y` a morphism of schemes separated and of finite type
over `S`.  The relative dualizing complex of `f` is `ω^•_{X/Y} = f^!𝒪_Y`, an object of `D(𝒪_X)`.
The fibres of `f` are of finite type over fields, so they are locally Noetherian.

## Main definitions

* `DCAG.Duality.relativeDualizingComplexObj`: the relative dualizing complex `f^!𝒪_Y`.

## Main results

* `DCAG.Duality.locallyOfFiniteType_left`: a morphism of `AlgebraicGeometry.FTS S` is locally of
  finite type.
* `DCAG.Duality.isLocallyNoetherian_fibre`: its fibres are locally Noetherian.

## References

* [Stacks Project, Tag 0BZZ](https://stacks.math.columbia.edu/tag/0BZZ)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] HasDerivedCategory.standard
attribute [local instance 10000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

open DerivedPushforward

/-! ### The fibres -/

section Fibre

variable {S : Scheme.{u}} {X Y : AlgebraicGeometry.FTS S}

/-- A morphism between schemes separated and of finite type over `S` is locally of finite type. -/
theorem locallyOfFiniteType_left (f : X ⟶ Y) : LocallyOfFiniteType f.left := by
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by
    rw [MorphismProperty.Over.w f]
    exact AlgebraicGeometry.FTS.locallyOfFiniteType_hom X
  exact locallyOfFiniteType_of_comp f.left Y.hom

/-- The fibres of a morphism between schemes separated and of finite type over `S` are locally
Noetherian. -/
instance isLocallyNoetherian_fibre (f : X ⟶ Y) (y : Y.left) :
    IsLocallyNoetherian (f.left.fiber y) := by
  have := locallyOfFiniteType_left f
  have : LocallyOfFiniteType (f.left.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType
      (Limits.pullback.snd f.left (Y.left.fromSpecResidueField y)))
  exact LocallyOfFiniteType.isLocallyNoetherian (f.left.fiberToSpecResidueField y)

end Fibre

/-! ### The relative dualizing complex -/

section Shriek

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

/-- **The relative dualizing complex `ω^•_{X/Y} = f^!𝒪_Y`** of a morphism `f : X ⟶ Y`, as an object
of `D(𝒪_X)`.  See also [Stacks, Tag 0BZZ]. -/
abbrev relativeDualizingComplexObj : DerivedCategory X.left.Modules :=
  ((schemeShriek f j).obj (derivedStructureSheaf Y.left)).obj

end Shriek

end DCAG.Duality

end

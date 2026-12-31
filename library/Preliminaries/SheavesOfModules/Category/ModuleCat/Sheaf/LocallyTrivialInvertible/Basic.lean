/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyTrivialInvertible/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Mathlib.Geometry.RingedSpace.Basic

/-!
# A sheaf of modules trivial on a covering is invertible

## Main results

* `DCAG.SheafOfModules.isInvertible_of_coversTop_iso_unit`: a sheaf of modules `L` with a
  trivialization `L|_{X i} ≅ 𝒪|_{X i}` over each member of a family `X` covering the terminal object
  is invertible.
* `DCAG.SheafOfModules.isInvertible_of_coversTop_nonempty_iso_unit`: a sheaf of modules trivial on a
  covering of the terminal object is invertible, with the trivializations given only up to
  existence.
* `DCAG.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one`: a sheaf of modules on a ringed
  space that is finite locally free of rank one is invertible.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}}
  {h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪)}

variable (𝒪 h𝒪)

variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

/-- A sheaf of modules `L` with a trivialization `L|_{X i} ≅ 𝒪|_{X i}` over each member of a family
`X` covering the terminal object is invertible. -/
theorem isInvertible_of_coversTop_iso_unit
    (L : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    {I : Type*} {X : I → C} (hX : J.CoversTop X)
    (φ : ∀ i, L.over (X i) ≅
      SheafOfModules.unit ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over (X
        i))) :
    IsInvertible 𝒪 h𝒪 L :=
  isInvertible_of_dualBasisOne 𝒪 h𝒪 hX fun i ↦ DualBasisOne.ofTrivialization (φ i)

/-- A sheaf of modules trivial on a covering of the terminal object is invertible, with the
trivializations given only up to existence. -/
theorem isInvertible_of_coversTop_nonempty_iso_unit
    (L : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    {I : Type*} {X : I → C} (hX : J.CoversTop X)
    (φ : ∀ i, Nonempty (L.over (X i) ≅
      SheafOfModules.unit ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over (X
        i)))) :
    IsInvertible 𝒪 h𝒪 L :=
  isInvertible_of_coversTop_iso_unit 𝒪 h𝒪 L hX fun i ↦ (φ i).some

end DCAG.SheafOfModules

namespace DCAG.RingedSpace

open AlgebraicGeometry TopologicalSpace

/-- A sheaf of modules on a ringed space that is finite locally free of rank one is invertible. -/
@[stacks 0B8M "locally free of rank one implies invertible"]
theorem isInvertible_of_isFiniteLocallyFreeOfRank_one (X : RingedSpace.{u, u})
    (L : SheafOfModules.{u} (structureSheaf X.sheaf))
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (C := Opens X) (J := Opens.grothendieckTopology X) L 1] :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj (structureSheaf X.sheaf).property L :=
  have : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank
    (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf X.sheaf.obj
      (structureSheaf X.sheaf).property) L 1 := ‹_›
  DCAG.SheafOfModules.Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one L

end DCAG.RingedSpace

end

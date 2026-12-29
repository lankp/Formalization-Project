/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/Thickening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms of thickenings of ringed spaces

A *thickening* of ringed spaces is a morphism `i : X ⟶ X'` whose underlying continuous map is a
homeomorphism, whose map on structure sheaves is surjective, and whose kernel ideal is locally
nilpotent. A *morphism of thickenings* is a commutative square of ringed spaces whose horizontal
arrows are thickenings. This file records the square, its two kernel ideal sheaves `I` and `J`,
and the canonical maps relating `(f')^* J` to `I`.

## Implementation notes

The underlying spaces of a thickening are not identified: modules on the thickened space are
moved to the ambient space by module pushforward. So `f^* J`, viewed as an `𝒪_{X'}`-module, is
`reducedPullbackIdeal = i_* f^* t^* J`, and `firstOrderSurjection` is the unit of `i^* ⊣ i_*`
followed by the pushforward of `reducedPullbackComparison`. Local nilpotence is stated
sectionwise and locally on the ambient topological space.

Two vocabularies for the same functors are used: `RingedSpaceModuleAdjunction.modulePullback`
and `RingedSpaceModuleAdjunction.modulePushforward`, and the root-level `pullback` and
`pullbackComp`. They agree definitionally — `ringCatSheaf` and `structureSheafRing` have the same
body, and `toRingCatSheafHom` and `structureSheafHom` both whisker `f.hom.c` with
`forget₂ CommRingCat RingCat`.

`IsThickening` here is a condition on a morphism of ringed spaces. It is a different notion from
the scheme-level `DCAG.Thickenings.IsThickening`.

## References

* [Stacks Project, Tag 08KZ](https://stacks.math.columbia.edu/tag/08KZ)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 08L1](https://stacks.math.columbia.edu/tag/08L1)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

/-! ### The pullback of the structure sheaf, and maps into it -/

namespace AlgebraicGeometry.RingedSpaceThickening

/-! ### A thickening as a closed quotient morphism -/

/-- For an adjunction `L ⊣ R` out of an abelian category, if the unit at the image of `η_A` is an
isomorphism, then `η_A` is an epimorphism. -/
lemma epi_unit_app_of_isIso_unit_app_image {C : Type*} {D : Type*} [Category C]
    [Category D] [Abelian C] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (A : C)
    (h : IsIso (adj.unit.app (Abelian.image (adj.unit.app A)))) :
    Epi (adj.unit.app A) := by
  set n := adj.unit.app A with hn
  set e := Abelian.image.ι n with he
  set p := Abelian.factorThruImage n with hp
  set β := R.map (L.map p) ≫ inv (adj.unit.app (Abelian.image n)) with hβ
  have hnat : e ≫ adj.unit.app (R.obj (L.obj A)) =
      adj.unit.app (Abelian.image n) ≫ R.map (L.map e) := adj.unit.naturality e
  have hkey : β ≫ e ≫ adj.unit.app (R.obj (L.obj A)) = R.map (L.map n) := by
    rw [hnat, hβ, Category.assoc, IsIso.inv_hom_id_assoc, ← Functor.map_comp,
      ← Functor.map_comp, hp, he, Abelian.image.fac]
  have hsplit : β ≫ e = 𝟙 (R.obj (L.obj A)) := by
    calc β ≫ e = (β ≫ e) ≫ 𝟙 (R.obj (L.obj A)) := (Category.comp_id (β ≫ e)).symm
      _ = (β ≫ e) ≫ adj.unit.app (R.obj (L.obj A)) ≫ R.map (adj.counit.app (L.obj A)) := by
          rw [adj.right_triangle_components]
      _ = (β ≫ e ≫ adj.unit.app (R.obj (L.obj A))) ≫ R.map (adj.counit.app (L.obj A)) := by
          simp only [Category.assoc]
      _ = R.map (L.map n ≫ adj.counit.app (L.obj A)) := by rw [hkey, Functor.map_comp]
      _ = R.map (𝟙 (L.obj A)) := by
          rw [hn]
          exact congrArg (fun f => R.map f) (adj.left_triangle_components A)
      _ = 𝟙 (R.obj (L.obj A)) := R.map_id _
  have : IsSplitEpi e := IsSplitEpi.mk' ⟨β, hsplit⟩
  have hcomp : Epi (p ≫ e) := epi_comp _ _
  rwa [hp, he, Abelian.image.fac] at hcomp

end AlgebraicGeometry.RingedSpaceThickening

end

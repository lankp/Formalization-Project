/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RankLocalGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.LocallyFree

/-!
# Finite local freeness from a trivializing cover

## Main definitions

* `DCAG.SheafOfModules.localGeneratorsDataOfFreeIso`: the local generators given by trivializations
  over a cover.

## Main results

* `DCAG.SheafOfModules.isFiniteLocallyFreeOfRank_of_free_iso`: a sheaf of modules with
  trivializations of rank `r` over a cover is finite locally free of rank `r`.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 05JM](https://stacks.math.columbia.edu/tag/05JM)
-/

@[expose] public section

open CategoryTheory

universe u v u₁

namespace DCAG.SheafOfModules

section Site

variable {D : Type u₁} [Category.{v} D] {K : GrothendieckTopology D} {S : Sheaf K RingCat.{u}}
  [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Transporting the tautological generating sections of `free A` along an isomorphism
`free A ≅ N` yields generating sections of `N` whose evaluation map is an isomorphism. -/
theorem isIso_generatingSections_ofEpi {N : _root_.SheafOfModules.{u} S} {A : Type u}
    (e : _root_.SheafOfModules.free.{u} A ≅ N) :
    IsIso ((_root_.SheafOfModules.free.generatingSections (R := S) A).ofEpi e.hom).π := by
  have h : IsIso ((_root_.SheafOfModules.free.generatingSections (R := S) A).π ≫ e.hom) :=
    inferInstance
  rwa [← _root_.SheafOfModules.GeneratingSections.ofEpi_π] at h

end Site

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The local generators data of a sheaf of modules trivialised by a cover: the covering family
is `Y`, and the generating sections over `Y i` are those of `free A` pushed forward along the
given isomorphism `free A ≅ M.over (Y i)`. -/
noncomputable def localGeneratorsDataOfFreeIso {M : _root_.SheafOfModules.{u} R} {A : Type u}
    {I : Type u₁} (Y : I → C) (hY : J.CoversTop Y)
    (h : ∀ i, _root_.SheafOfModules.free.{u} A ≅ M.over (Y i)) :
    _root_.SheafOfModules.LocalGeneratorsData.{u₁} M where
  I := I
  X := Y
  coversTop := hY
  generators i :=
    (_root_.SheafOfModules.free.generatingSections (R := R.over (Y i)) A).ofEpi (h i).hom

/-- A sheaf of modules trivialised over a cover of the terminal object by the free sheaf on
`ULift (Fin r)` is finite locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_of_free_iso {M : _root_.SheafOfModules.{u} R} (r : ℕ)
    {I : Type u₁} (Y : I → C) (hY : J.CoversTop Y)
    (h : ∀ i, _root_.SheafOfModules.free.{u} (ULift.{u} (Fin r)) ≅ M.over (Y i)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank M r :=
  ⟨localGeneratorsDataOfFreeIso Y hY h, ⟨fun i ↦ isIso_generatingSections_ofEpi (h i)⟩,
    fun _ ↦ ⟨Equiv.ulift⟩⟩

end DCAG.SheafOfModules

end

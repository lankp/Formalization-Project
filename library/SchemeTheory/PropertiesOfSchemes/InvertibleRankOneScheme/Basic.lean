/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleRankOneScheme/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic

/-!
# Invertible modules on a scheme are the locally trivial ones

On a ringed space with local stalks, and so on a scheme, a module is invertible if and only if it is
finite locally free of rank one, and if and only if it is locally isomorphic to the structure sheaf.

## Main results

* `DCAG.InvertibleRankOneScheme.isInvertible_iff_isLocallyTrivial`: the second equivalence on a
  ringed space.
* `DCAG.InvertibleRankOneScheme.isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one`,
  `DCAG.InvertibleRankOneScheme.isInvertibleModule_iff_isLocallyTrivial`: both on a scheme.
* `DCAG.InvertibleRankOneScheme.exists_mem_isoUnit_over`,
  `DCAG.InvertibleRankOneScheme.isInvertibleModule_of_forall_exists_mem_isoUnit_over`: `L` is
  invertible if and only if every point has an open neighbourhood `U` with `L|_U ≅ 𝒪_U`.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v u₁

namespace DCAG.InvertibleRankOneScheme

/-! ### Finite locally free modules of rank `r` -/

section Classes

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The classes `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank` and
`DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank` agree. -/
theorem isFiniteLocallyFreeOfRank_iff (M : SheafOfModules.{u} R) (r : ℕ) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank M r ↔
      DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank M r :=
  ⟨fun h ↦ ⟨h.exists_isFiniteLocallyFreeOfRankData⟩,
    fun h ↦ ⟨h.exists_isFiniteLocallyFreeOfRankData⟩⟩

end Classes

/-! ### Invertible modules on a ringed space -/

/-- A sheaf of modules on a ringed space with local stalks is invertible if and only if it is
trivial on the members of some covering. -/
theorem isInvertible_iff_isLocallyTrivial (X : RingedSpace.{u})
    (L : SheafOfModules.{u} (structureSheaf X.sheaf))
    [∀ x : X, IsLocalRing (X.presheaf.stalk x)] :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj
        (structureSheaf X.sheaf).property L ↔
      DCAG.SheafOfModules.Invertible.IsLocallyTrivial L := by
  refine (DCAG.InvertibleRankOneIff.isInvertible_iff_isFiniteLocallyFreeOfRank_one X L).trans
    ((isFiniteLocallyFreeOfRank_iff L 1).trans ?_)
  exact (DCAG.SheafOfModules.Invertible.isLocallyTrivial_iff_isFiniteLocallyFreeOfRank_one
    L).symm

/-! ### Invertible modules on a scheme -/

/-- A finite locally free module of rank one on a scheme is invertible. -/
instance isInvertibleModule_of_isFiniteLocallyFreeOfRank_one (X : Scheme.{u}) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := X.Opens)
      (J := Opens.grothendieckTopology X) L 1] :
    DCAG.Ample.IsInvertibleModule X L :=
  DCAG.InvertibleRankOneIff.isInvertible_of_isFiniteLocallyFreeOfRank_one X.toRingedSpace L

section Scheme

variable (X : Scheme.{u}) (L : X.Modules)

/-- A module on a scheme is invertible if and only if it is finite locally free of rank one. -/
theorem isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one :
    DCAG.Ample.IsInvertibleModule X L ↔
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := X.Opens)
        (J := Opens.grothendieckTopology X) L 1 :=
  DCAG.InvertibleRankOneIff.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.toRingedSpace L

/-- An invertible module on a scheme is finite locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertibleModule
    [DCAG.Ample.IsInvertibleModule X L] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := X.Opens)
      (J := Opens.grothendieckTopology X) L 1 :=
  (isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one X L).mp inferInstance

/-- A module on a scheme is invertible if and only if it is trivial on the members of some covering.
-/
theorem isInvertibleModule_iff_isLocallyTrivial :
    DCAG.Ample.IsInvertibleModule X L ↔
      DCAG.SheafOfModules.Invertible.IsLocallyTrivial L :=
  isInvertible_iff_isLocallyTrivial X.toRingedSpace L

/-- An invertible module on a scheme is locally trivial. -/
instance isLocallyTrivial_of_isInvertibleModule [DCAG.Ample.IsInvertibleModule X L] :
    DCAG.SheafOfModules.Invertible.IsLocallyTrivial L :=
  (isInvertibleModule_iff_isLocallyTrivial X L).mp inferInstance

/-- A module on a scheme is invertible for the class `DCAG.SheafOfModules.IsInvertible` if and only
if it is finite locally free of rank one. -/
theorem isInvertible_iff_isFiniteLocallyFreeOfRank_one :
    DCAG.SheafOfModules.IsInvertible X.presheaf
        (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L ↔
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := X.Opens)
        (J := Opens.grothendieckTopology X) L 1 :=
  isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one X L

/-! ### Pointwise triviality -/

/-- For an invertible module `L` on a scheme, every point has an open neighbourhood `U` with `L|_U ≅
𝒪_U`. -/
theorem exists_mem_isoUnit_over [DCAG.Ample.IsInvertibleModule X L] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      Nonempty (L.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) := by
  obtain ⟨I, Y, hY, e⟩ := (isLocallyTrivial_of_isInvertibleModule X L).exists_trivializing_cover
  have hx : x ∈ ⨆ i, Y i := ((Opens.coversTop_iff _ Y).mp hY) ▸ Opens.mem_top x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨Y i, hi, e i⟩

/-- A module `L` on a scheme is invertible if every point has an open neighbourhood `U` with `L|_U ≅
𝒪_U`. -/
theorem isInvertibleModule_of_forall_exists_mem_isoUnit_over
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (L.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))) :
    DCAG.Ample.IsInvertibleModule X L := by
  choose U hU e using h
  refine (isInvertibleModule_iff_isLocallyTrivial X L).mpr ⟨X, U, ?_, e⟩
  exact (Opens.coversTop_iff _ U).mpr
    (TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩))

end Scheme

end DCAG.InvertibleRankOneScheme

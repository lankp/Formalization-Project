/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FiniteLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.LocallyFree

/-!
# Finite locally free sheaves of modules

A sheaf of modules is finite locally free if it has local generators that are finite in number and a
local basis.

## Main results

* `DCAG.FiniteLocallyFree.isFiniteType`, `DCAG.FiniteLocallyFree.isFinitePresentation`: a finite
  locally free sheaf of modules is of finite type and of finite presentation.
* `DCAG.FiniteLocallyFree.IsFiniteLocallyFree.of_iso`: invariance under isomorphisms.

## References

* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v₁ u₁

namespace DCAG.FiniteLocallyFree

section Site

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules is finite locally free if it is locally free of finite rank. This is an
abbreviation of `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`, so that its instances apply.
-/
abbrev IsFiniteLocallyFree (M : SheafOfModules.{u} R) : Prop :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, v₁, u₁} M

/-- Shrinking the indexing type of local generators data preserves finiteness of the generating
families. -/
instance isFiniteType_shrink {M : SheafOfModules.{u} R} (q : M.LocalGeneratorsData)
    [h : q.IsFiniteType] : q.shrink.IsFiniteType where
  isFiniteType i := h.isFiniteType i.2.choose

/-- Local generators, transported along an isomorphism of sheaves of modules. -/
def localGeneratorsDataOfIsIso {M N : SheafOfModules.{u} R} (f : M ⟶ N) [IsIso f]
    (q : M.LocalGeneratorsData) : N.LocalGeneratorsData where
  I := q.I
  X := q.X
  coversTop := q.coversTop
  generators i := (q.generators i).ofEpi (f.over (q.X i))

/-- Transporting local generators data along an isomorphism preserves finiteness. -/
instance isFiniteType_localGeneratorsDataOfIsIso {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    [IsIso f] (q : M.LocalGeneratorsData) [h : q.IsFiniteType] :
    (localGeneratorsDataOfIsIso f q).IsFiniteType where
  isFiniteType i :=
    have := h.isFiniteType i
    inferInstanceAs ((q.generators i).ofEpi (f.over (q.X i))).IsFiniteType

/-- Transporting local generators data along an isomorphism preserves local freeness. -/
instance isLocallyFreeData_localGeneratorsDataOfIsIso {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    [IsIso f] (q : M.LocalGeneratorsData) [h : q.IsLocallyFreeData] :
    (localGeneratorsDataOfIsIso f q).IsLocallyFreeData where
  isIso i := by
    have h₁ : IsIso (q.generators i).π := h.isIso i
    have h₂ : IsIso (f.over (q.X i)) :=
      inferInstanceAs (IsIso ((SheafOfModules.overFunctor R (q.X i)).map f))
    change IsIso ((q.generators i).ofEpi (f.over (q.X i))).π
    rw [SheafOfModules.GeneratingSections.ofEpi_π]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- A finite locally free sheaf of modules is locally free. -/
theorem instIsLocallyFree (M : SheafOfModules.{u} R) [IsFiniteLocallyFree M] :
    M.IsLocallyFree :=
  inferInstance

/-- A finite locally free sheaf of modules is of finite type. -/
theorem isFiniteType (M : SheafOfModules.{u} R) [h : IsFiniteLocallyFree M] :
    M.IsFiniteType := by
  obtain ⟨q, -, hq⟩ := h.exists_isFiniteLocallyFreeData
  exact ⟨q, hq⟩

/-- Finite local freeness only depends on the isomorphism class of a sheaf of modules. -/
theorem IsFiniteLocallyFree.of_iso {M N : SheafOfModules.{u} R} (e : M ≅ N)
    [h : IsFiniteLocallyFree M] : IsFiniteLocallyFree N := by
  obtain ⟨q, hq, hq'⟩ := h.exists_isFiniteLocallyFreeData
  exact ⟨localGeneratorsDataOfIsIso e.hom q, inferInstance, inferInstance⟩

end Site

section Presentation

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Finitely many local generators that are a local basis give a finite presentation, without
relations. -/
instance isFinitePresentation_quasiCoherentData {M : SheafOfModules.{u} R}
    (q : M.LocalGeneratorsData) [q.IsLocallyFreeData] [h : q.IsFiniteType] :
    q.quasiCoherentData.IsFinitePresentation where
  isFinite_presentation i :=
    { isFiniteType_generators := h.isFiniteType i
      isFiniteType_relations := ⟨inferInstanceAs (Finite (ULift Empty))⟩ }

/-- A finite locally free sheaf of modules is of finite presentation. -/
theorem isFinitePresentation (M : SheafOfModules.{u} R) [h : IsFiniteLocallyFree M] :
    M.IsFinitePresentation := by
  obtain ⟨q, hq, hq'⟩ := h.exists_isFiniteLocallyFreeData
  exact ⟨q.shrink.quasiCoherentData, inferInstance⟩

end Presentation

section Free

variable {C : Type u₁} [Category.{v₁} C] [HasBinaryProducts C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The local generators of a free sheaf of modules of finite rank are finite in number. -/
instance isFiniteType_freeLocalGeneratorsData (I : Type u) [Finite I] :
    (SheafOfModules.free.generatingSections (R := R) I).localGeneratorsData.IsFiniteType where
  isFiniteType _i := ⟨inferInstanceAs (Finite I)⟩

/-- A free sheaf of modules on a finite index type is finite locally free. -/
instance instIsFiniteLocallyFreeFree (I : Type u) [Finite I] :
    IsFiniteLocallyFree (SheafOfModules.free (R := R) I) :=
  ⟨(SheafOfModules.free.generatingSections I).localGeneratorsData, inferInstance, inferInstance⟩

end Free

end DCAG.FiniteLocallyFree

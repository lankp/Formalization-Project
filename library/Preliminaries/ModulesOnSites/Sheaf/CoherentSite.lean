/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension

/-!
# Generating sections of a zero sheaf of modules

## Main definitions

* `DCAG.SheafOfModules.Site.zeroGeneratingSections`: the empty family of generating sections of a
  zero object.

## Main results

* `DCAG.SheafOfModules.Site.isFiniteType_of_iso`: a sheaf of modules isomorphic to one of finite
  type is of finite type.

## References

* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 01B7](https://stacks.math.columbia.edu/tag/01B7)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace SheafOfModules ZeroObject

universe t v u v' u'

namespace DCAG.SheafOfModules.Site

/-! ### Restriction to an object of the site -/

section Restriction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

section Sheafify

variable [HasBinaryProducts C]
  [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{t}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{t}]

/-- Being of finite type is invariant under isomorphism. -/
theorem isFiniteType_of_iso {M N : SheafOfModules.{t} R} (e : M ≅ N) (hM : M.IsFiniteType) :
    N.IsFiniteType :=
  isFiniteType_of_epi e.hom hM

variable [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]

/-- The empty family generates a zero sheaf of modules. -/
noncomputable def zeroGeneratingSections {M : SheafOfModules.{t} R} (hM : IsZero M) :
    M.GeneratingSections where
  I := PEmpty.{t + 1}
  s := fun x => x.elim
  epi := ⟨fun g h _ => hM.eq_of_src g h⟩

/-- The empty family of generating sections of a zero sheaf of modules is finite. -/
instance {M : SheafOfModules.{t} R} (hM : IsZero M) :
    (zeroGeneratingSections hM).IsFiniteType where
  finite := inferInstanceAs (Finite PEmpty.{t + 1})

end Sheafify

end Restriction

/-! ### The iterated slice site -/

section IteratedSlice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- The equivalence between sheaves of modules on the slice site of `C` at `Z.left` and sheaves
of modules on the slice site of the slice site of `C` at `U` at `Z`, induced by
`Over.iteratedSliceEquiv`. -/
noncomputable def overOverEquivalence (U : C) (Z : Over U) :
    SheafOfModules.{t} (R.over Z.left) ≌ SheafOfModules.{t} ((R.over U).over Z) :=
  SheafOfModules.pushforwardPushforwardEquivalence (Over.iteratedSliceEquiv Z)
    (S := (R.over U).over Z) (R := R.over Z.left) (𝟙 _) (𝟙 _)
    (by ext : 2; exact R.1.map_id _) (by ext : 2; exact R.1.map_id _)

/-- Restricting `M` first to `U` and then to `Z` is restricting it to `Z.left`, read through
`overOverEquivalence`. -/
noncomputable def overOverIso (M : SheafOfModules.{t} R) (U : C) (Z : Over U) :
    (overOverEquivalence U Z (R := R)).inverse.obj ((M.over U).over Z) ≅ M.over Z.left :=
  (overOverEquivalence U Z).fullyFaithfulFunctor.preimageIso
    ((overOverEquivalence U Z).counitIso.app ((M.over U).over Z))

end IteratedSlice

end DCAG.SheafOfModules.Site

end

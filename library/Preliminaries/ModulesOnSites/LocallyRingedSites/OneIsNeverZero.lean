/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/OneIsNeverZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.LocalUnitConditions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SitesAndSheaves.EmptySheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# The condition that one is nowhere zero

## References

* [Stacks Project, Tag 05D7](https://stacks.math.columbia.edu/tag/05D7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sheaves.LocallyRingedSite

universe u v w

section InitialSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The empty sheaf has at most one section over each object. -/
instance subsingleton_emptySheaf_obj (U : Cᵒᵖ) :
    Subsingleton ((CategoryTheory.emptySheaf.{u, v, w} J).obj.obj U) :=
  inferInstanceAs (Subsingleton (ULift.{w} (PLift _)))

variable {J}

/-- If an initial sheaf has a section over `U`, then the empty sieve covers `U`. -/
theorem bot_mem_of_isInitial {F : Sheaf J (Type w)} (hF : IsInitial F) {U : C}
    (x : F.obj.obj (op U)) : (⊥ : Sieve U) ∈ J U :=
  (((hF.uniqueUpToIso (CategoryTheory.emptySheafIsInitial J)).hom.hom.app (op U)) x).down.down

/-- A sheaf has at most one section over an object that the empty sieve covers. -/
theorem subsingleton_sections_of_bot_mem (F : Sheaf J (Type w)) {U : C}
    (hU : (⊥ : Sieve U) ∈ J U) : Subsingleton (F.obj.obj (op U)) :=
  (Types.isTerminalEquivUnique _ (F.isTerminalOfBotCover U hU)).instSubsingleton

/-- A sheaf with sections only over objects that the empty sieve covers is initial. -/
noncomputable def isInitialOfSections {F : Sheaf J (Type w)}
    (h : ∀ U : C, F.obj.obj (op U) → (⊥ : Sieve U) ∈ J U) : IsInitial F := by
  classical
  refine IsInitial.ofIso (CategoryTheory.emptySheafIsInitial.{u, v, w} J)
    ⟨(CategoryTheory.emptySheafIsInitial J).to F, ⟨{
      app := fun U ↦ ↾fun x ↦ ⟨⟨h U.unop x⟩⟩
      naturality := by intro U V f; ext x; exact Subsingleton.elim _ _ }⟩, ?_, ?_⟩
  · ext U x
    exact Subsingleton.elim _ _
  · ext U x
    have := subsingleton_sections_of_bot_mem F (h U.unop x)
    exact Subsingleton.elim _ _

end InitialSheaf

section ZeroAndOne

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

attribute [local instance] CategoryTheory.hasInitialSheafOfTypes

/-- The sheaf with one section over each object. -/
abbrev singletonSheaf : Sheaf J (Type w) :=
  ⟨(Functor.const Cᵒᵖ).obj PUnit.{w + 1},
    Presheaf.isSheaf_of_isTerminal J Types.isTerminalPUnit⟩

/-- The section `0`. -/
def zeroSection (O : Sheaf J CommRingCat.{w}) :
    singletonSheaf J ⟶ underlyingRingSheaf J O :=
  ⟨{ app := fun U ↦ ↾fun _ : PUnit.{w + 1} ↦ (0 : O.obj.obj U)
     naturality := by
       intro U V f
       ext x
       change 0 = (O.obj.map f).hom 0
       exact (map_zero (O.obj.map f).hom).symm }⟩

/-- The section `1`. -/
def oneSection (O : Sheaf J CommRingCat.{w}) :
    singletonSheaf J ⟶ underlyingRingSheaf J O :=
  ⟨{ app := fun U ↦ ↾fun _ : PUnit.{w + 1} ↦ (1 : O.obj.obj U)
     naturality := by
       intro U V f
       ext x
       change 1 = (O.obj.map f).hom 1
       exact (map_one (O.obj.map f).hom).symm }⟩

/-- The morphism from the empty sheaf to the equalizer of `0` and `1`. -/
@[stacks 05D7 "the displayed morphism from the empty sheaf to the equalizer of 0 and 1"]
noncomputable def oneIsNeverZero (O : Sheaf J CommRingCat.{w}) :
    ⊥_ (Sheaf J (Type w)) ⟶ equalizer (zeroSection J O) (oneSection J O) :=
  initial.to _

variable {J}

/-- If the equalizer of `0` and `1` has a section over `U`, then `0 = 1` in `O(U)`. -/
theorem zero_eq_one_of_equalizer_section (O : Sheaf J CommRingCat.{w}) {U : C}
    (x : (equalizer (zeroSection J O) (oneSection J O)).obj.obj (op U)) :
    (0 : O.obj.obj (op U)) = 1 :=
  congrArg
    (fun φ : equalizer (zeroSection J O) (oneSection J O) ⟶ underlyingRingSheaf J O ↦
      φ.hom.app (op U) x)
    (equalizer.condition (zeroSection J O) (oneSection J O))

/-- The section over `U` of the equalizer of `0` and `1` if `0 = 1` in `O(U)`. -/
noncomputable def equalizerSectionOfEq (O : Sheaf J CommRingCat.{w}) {U : C}
    (h : (0 : O.obj.obj (op U)) = 1) :
    (equalizer (zeroSection J O) (oneSection J O)).obj.obj (op U) := by
  have l₁ := isLimitOfHasEqualizerOfPreservesLimit (sheafToPresheaf J (Type w))
    (zeroSection J O) (oneSection J O)
  have l₂ := isLimitForkMapOfIsLimit ((evaluation Cᵒᵖ (Type w)).obj (op U)) _ l₁
  refine l₂.lift (Fork.ofι (↾fun _ : PUnit.{w + 1} ↦ PUnit.unit) ?_) PUnit.unit
  ext y
  exact h

/-- The morphism `oneIsNeverZero` is an isomorphism if and only if `0 ≠ 1` in `O(U)` for each `U`
that the empty sieve does not cover. -/
@[stacks 05D7 "the equivalent sections-level form: 0 ≠ 1 over every object the empty sieve
  does not cover"]
theorem isIso_oneIsNeverZero_iff (O : Sheaf J CommRingCat.{w}) :
    IsIso (oneIsNeverZero J O) ↔
      ∀ U : C, (⊥ : Sieve U) ∉ J U → (0 : O.obj.obj (op U)) ≠ 1 := by
  constructor
  · intro hiso U hU h01
    have hE : IsInitial (equalizer (zeroSection J O) (oneSection J O)) :=
      initialIsInitial.ofIso (asIso (oneIsNeverZero J O))
    exact hU (bot_mem_of_isInitial hE (equalizerSectionOfEq O h01))
  · intro hsec
    have hE : IsInitial (equalizer (zeroSection J O) (oneSection J O)) :=
      isInitialOfSections fun U x ↦
        Classical.byContradiction fun hU ↦ hsec U hU (zero_eq_one_of_equalizer_section O x)
    exact ⟨hE.to _, initialIsInitial.hom_ext _ _, hE.hom_ext _ _⟩

end ZeroAndOne

end DCAG.Sheaves.LocallyRingedSite

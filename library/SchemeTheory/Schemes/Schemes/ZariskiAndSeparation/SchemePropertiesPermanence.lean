/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Schemes/ZariskiAndSeparation/SchemePropertiesPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Tags.StacksAttribute

/-!
# Properties of a scheme and of a morphism to it

The file also gives the permanence properties of quasi-compact and quasi-separated, and of
quasi-compact and separated, morphisms as instances.

## Main results

* `CategoryTheory.MorphismProperty.terminal_from_iff`: for `P` stable under composition and
  cancelling on the left, and `Y ⟶ ⊤_ C` in `P`, a morphism `X ⟶ Y` lies in `P` if and only if `X ⟶
  ⊤_ C` does.
* `AlgebraicGeometry.isSeparated_iff_scheme_isSeparated`: a morphism to a separated scheme is
  separated if and only if its source is a separated scheme.
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

add_to_stacks 0816 "(1), quasi-separated" AlgebraicGeometry.quasiSeparatedSpace_of_isAffine
add_to_ega "IV 1.9.6" "special case" AlgebraicGeometry.quasiSeparatedSpace_of_isAffine
add_to_stacks 0816 "(1), separated" AlgebraicGeometry.Scheme.instIsSeparatedOfIsAffine
add_to_ega "I 5.5.7" AlgebraicGeometry.Scheme.instIsSeparatedOfIsAffine
add_to_ega "II 1.2.4" "special case" AlgebraicGeometry.Scheme.instIsSeparatedOfIsAffine
add_to_stacks 0816 "(2), quasi-separated"
  AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace
add_to_sga "4 VI 1.14" "(ii), special case" AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace
add_to_sga "4 VI 1.8" "(iii), special case" AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace
add_to_sga "4 VI 1.9.1" "(iii), special case"
  AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace
add_to_sga "4 VIII 5.1" "partial" AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace
add_to_ega "IV 1.2.3" AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace
add_to_ega "IV 1.2.6" "special case" AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category C] [HasTerminal C]

/-- If `f : X ⟶ Y` lies in `P` and `Y ⟶ ⊤_ C` lies in `P`, then so does `X ⟶ ⊤_ C`. -/
theorem terminal_from_of_comp (P : MorphismProperty C) [P.IsStableUnderComposition]
    {X Y : C} (f : X ⟶ Y) (hf : P f) (hY : P (terminal.from Y)) : P (terminal.from X) := by
  rw [show terminal.from X = f ≫ terminal.from Y from terminal.hom_ext _ _]
  exact P.comp_mem _ _ hf hY

/-- If both `X ⟶ ⊤_ C` and `Y ⟶ ⊤_ C` lie in `P`, then so does every `f : X ⟶ Y`. -/
theorem of_terminal_from (P : MorphismProperty C) [P.HasOfPostcompProperty P]
    {X Y : C} (f : X ⟶ Y) (hX : P (terminal.from X)) (hY : P (terminal.from Y)) : P f := by
  rw [show terminal.from X = f ≫ terminal.from Y from terminal.hom_ext _ _] at hX
  exact P.of_postcomp f (terminal.from Y) hY hX

/-- For `P` stable under composition and cancelling on the left, and `Y ⟶ ⊤_ C` in `P`, a
morphism `f : X ⟶ Y` lies in `P` if and only if `X ⟶ ⊤_ C` does. -/
theorem terminal_from_iff (P : MorphismProperty C) [P.IsStableUnderComposition]
    [P.HasOfPostcompProperty P] {X Y : C} (f : X ⟶ Y) (hY : P (terminal.from Y)) :
    P f ↔ P (terminal.from X) :=
  ⟨fun hf ↦ P.terminal_from_of_comp f hf hY, fun hX ↦ P.of_terminal_from f hX hY⟩

end CategoryTheory.MorphismProperty

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

section ClosureInstances

/-- If `f ≫ g` and `g` are separated morphisms of schemes, then so is `f`. -/
instance : MorphismProperty.HasOfPostcompProperty @IsSeparated @IsSeparated :=
  MorphismProperty.HasOfPostcompProperty.of_le _ ⊤ le_top

/-- If `f ≫ g` and `g` are quasi-separated morphisms of schemes, then so is `f`. -/
instance : MorphismProperty.HasOfPostcompProperty @QuasiSeparated @QuasiSeparated :=
  MorphismProperty.HasOfPostcompProperty.of_le _ ⊤ le_top

/-- Quasi-compact quasi-separated morphisms of schemes are stable under composition. -/
instance : MorphismProperty.IsStableUnderComposition (@QuasiCompact ⊓ @QuasiSeparated) :=
  MorphismProperty.IsStableUnderComposition.inf

/-- Quasi-compact quasi-separated morphisms of schemes are stable under base change. -/
instance : MorphismProperty.IsStableUnderBaseChange (@QuasiCompact ⊓ @QuasiSeparated) :=
  MorphismProperty.IsStableUnderBaseChange.inf

/-- If `f ≫ g` and `g` are quasi-compact quasi-separated morphisms of schemes, then so is `f`. -/
instance : MorphismProperty.HasOfPostcompProperty (@QuasiCompact ⊓ @QuasiSeparated)
    (@QuasiCompact ⊓ @QuasiSeparated) where
  of_postcomp f g hg hfg :=
    ⟨MorphismProperty.of_postcomp @QuasiCompact (W' := @QuasiSeparated) f g hg.2 hfg.1,
      MorphismProperty.of_postcomp @QuasiSeparated (W' := ⊤) f g trivial hfg.2⟩

/-- Quasi-compact separated morphisms of schemes are stable under composition. -/
instance : MorphismProperty.IsStableUnderComposition (@QuasiCompact ⊓ @IsSeparated) :=
  MorphismProperty.IsStableUnderComposition.inf

/-- Quasi-compact separated morphisms of schemes are stable under base change. -/
instance : MorphismProperty.IsStableUnderBaseChange (@QuasiCompact ⊓ @IsSeparated) :=
  MorphismProperty.IsStableUnderBaseChange.inf

/-- If `f ≫ g` and `g` are quasi-compact separated morphisms of schemes, then so is `f`. -/
instance : MorphismProperty.HasOfPostcompProperty (@QuasiCompact ⊓ @IsSeparated)
    (@QuasiCompact ⊓ @IsSeparated) where
  of_postcomp f g hg hfg :=
    ⟨MorphismProperty.of_postcomp @QuasiCompact (W' := @QuasiSeparated) f g
        (have := hg.2; inferInstance) hfg.1,
      MorphismProperty.of_postcomp @IsSeparated (W' := ⊤) f g trivial hfg.2⟩

end ClosureInstances

/-!
### Clause (1): an affine scheme has `P`

The two single properties are `AlgebraicGeometry.quasiSeparatedSpace_of_isAffine` and
`AlgebraicGeometry.Scheme.instIsSeparatedOfIsAffine` in Mathlib.
-/

/-!
### Clause (2): over a target having `P`, the morphism has `P` iff the source does

The quasi-separated case is `AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace` in
Mathlib.
-/

/-- A morphism to a separated scheme is separated if and only if its source is a separated
scheme. The direction from the source to the morphism holds with no hypothesis on the target; it
is the converse that uses `Y.IsSeparated`. -/
@[stacks 0816 "(2), separated"]
theorem isSeparated_iff_scheme_isSeparated (f : X ⟶ Y) [Y.IsSeparated] :
    IsSeparated f ↔ X.IsSeparated := by
  rw [Scheme.isSeparated_iff]
  exact MorphismProperty.terminal_from_iff @IsSeparated f ((Scheme.isSeparated_iff Y).1 ‹_›)

/-!
### Clause (3): a fibre product of schemes having `P` has `P`
-/

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/Saturated/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.Tags.StacksAttribute

/-!
# Saturated multiplicative systems

A *multiplicative system* of morphisms contains the identities, is closed under composition (MS1),
and satisfies the two Ore conditions (MS2) and the two cancellation conditions (MS3). It is
*saturated* if moreover `f ≫ g ∈ S` and `g ≫ h ∈ S` imply `g ∈ S` (MS4).

In Mathlib, a multiplicative system is a `W : MorphismProperty C` with
`W.HasLeftCalculusOfFractions` and `W.HasRightCalculusOfFractions`. -/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category C]

/-- `W` is a *saturated multiplicative system*: it has a left and a right calculus of fractions, and
for composable `f`, `g`, `h` with `W (f ≫ g)` and `W (g ≫ h)` it contains `g`. -/
@[stacks_fixed 05Q8]
structure IsSaturated (W : MorphismProperty C) : Prop where
  /-- MS1 together with the left halves of MS2 and MS3. -/
  hasLeftCalculusOfFractions : W.HasLeftCalculusOfFractions
  /-- MS1 together with the right halves of MS2 and MS3. -/
  hasRightCalculusOfFractions : W.HasRightCalculusOfFractions
  /-- MS4: a morphism is in `W` as soon as it becomes so after composing on either side. -/
  mem_of_comp_mem_comp : ∀ {X Y Z T : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T),
    W (f ≫ g) → W (g ≫ h) → W g

/-- A saturated multiplicative system is multiplicative. -/
lemma IsSaturated.isMultiplicative {W : MorphismProperty C} (hW : IsSaturated W) :
    W.IsMultiplicative :=
  hW.hasLeftCalculusOfFractions.toIsMultiplicative

/-- A saturated multiplicative system contains the isomorphisms. -/
lemma IsSaturated.isomorphisms_le {W : MorphismProperty C} (hW : IsSaturated W) :
    isomorphisms C ≤ W := by
  have := hW.isMultiplicative
  intro A B u (hu : IsIso u)
  exact hW.mem_of_comp_mem_comp (inv u) u (inv u) (by simpa using W.id_mem B)
    (by simpa using W.id_mem A)

/-- A saturated multiplicative system respects isomorphisms. -/
lemma IsSaturated.respectsIso {W : MorphismProperty C} (hW : IsSaturated W) : W.RespectsIso :=
  have := hW.isMultiplicative
  respectsIso_of_isStableUnderComposition hW.isomorphisms_le

end CategoryTheory.MorphismProperty

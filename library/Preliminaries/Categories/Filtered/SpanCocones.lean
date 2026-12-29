/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Filtered/SpanCocones.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Filtered.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Categories with span cocones decompose into filtered pieces

A category `J` in which

* every span `y ← x → z` can be completed to a commutative square `y → w ← z`, and
* every pair of parallel morphisms `a, b : x ⟶ y` can be coequalized by some `c : y ⟶ z`

is a disjoint union of filtered categories: each of its connected components is filtered. The
decomposition of `J` into its connected components is `CategoryTheory.decomposedTo`.

## Main definitions

* `CategoryTheory.HasSpanCocone`: every span can be completed to a commutative square.
* `CategoryTheory.HasCoequalizingHom`: every pair of parallel morphisms can be coequalized.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory

universe v u

/-- A category `J` **has span cocones** if every span `y ← x → z` can be completed to a
commutative square `y → w ← z`. -/
@[sga "4 VI 6.4"]
def HasSpanCocone (J : Type u) [Category.{v} J] : Prop :=
  ∀ ⦃x y z : J⦄ (f : x ⟶ y) (g : x ⟶ z), ∃ (w : J) (h : y ⟶ w) (k : z ⟶ w), f ≫ h = g ≫ k

/-- A category `J` **has coequalizing morphisms** if any two parallel morphisms
`a, b : x ⟶ y` become equal after composing with some `c : y ⟶ z`. -/
def HasCoequalizingHom (J : Type u) [Category.{v} J] : Prop :=
  ∀ ⦃x y : J⦄ (a b : x ⟶ y), ∃ (z : J) (c : y ⟶ z), a ≫ c = b ≫ c

variable {J : Type u} [Category.{v} J]

/-- In a category with span cocones, two objects joined by a zigzag admit morphisms to a common
object. -/
public lemma exists_cocone_of_zigzag (h1 : HasSpanCocone J) {X Y : J} (hxy : Zigzag X Y) :
    ∃ (Z : J) (_ : X ⟶ Z) (_ : Y ⟶ Z), True := by
  induction hxy with
  | refl => exact ⟨X, 𝟙 X, 𝟙 X, trivial⟩
  | tail _ step ih =>
    obtain ⟨Z₁, fX, fY, _⟩ := ih
    rcases step with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · obtain ⟨Z, c, d, _⟩ := h1 fY f
      exact ⟨Z, fX ≫ c, d, trivial⟩
    · exact ⟨Z₁, fX, f ≫ fY, trivial⟩

end CategoryTheory

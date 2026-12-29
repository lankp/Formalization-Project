/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/VanishingOnCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero

/-!
# Sheaves and complexes of sheaves that vanish on a covering family

Let `(C, J)` be a site. A sheaf is determined by its sections, and a sheaf is *separated*: two
sections over an object that agree after restriction along every arrow of a covering family are
equal. Consequently a sheaf whose sections vanish on every member of one covering family of an
object `X` has vanishing sections on `X` itself, and a sheaf whose sections vanish on a family
of objects that covers *every* object of the site is the zero sheaf.

The same criterion in the derived category: an object `K` of `D(Sheaf J A)` is zero as soon as
each of its homology sheaves has vanishing sections on such a family, since an object of the
unbounded derived category is zero exactly when all of its homology objects are
(`DerivedCategory.isZero_iff_forall_isZero_homology`).

## Main definitions

* `CategoryTheory.GrothendieckTopology.IsCoveringFamily`: a property of objects of a site such
  that every object admits a covering presieve whose sources all have the property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {A : Type u₂} [Category.{v₂} A]

/-- A property `P` of the objects of a site is a *covering family* when every object of the
site admits a covering presieve all of whose sources satisfy `P`. -/
def GrothendieckTopology.IsCoveringFamily (J : GrothendieckTopology C) (P : ObjectProperty C) :
    Prop :=
  ∀ X : C, ∃ R : Presieve X, Sieve.generate R ∈ J X ∧ ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, R f → P Y

end CategoryTheory

end

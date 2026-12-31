/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherPushforwardBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors

/-!
# Base change of right derived functors along exact functors

Let $R : A → A'$ and $R' : D → D'$ be exact functors of abelian categories such that $R$ preserves
injective objects, and let $F : A → D$ and $F' : A' → D'$ be additive with $F' ∘ R ≅ R' ∘ F$. Then
$(R^nF') ∘ R ≅ R' ∘ (R^nF)$. This is the algebra of étale base change for higher direct images (Tag
03LR).

## Main definitions

* `DCAG.HigherPushforwardBaseChange.rightDerivedBaseChangeIso`: this isomorphism.

## References

* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 015A](https://stacks.math.columbia.edu/tag/015A)
* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.HigherPushforwardBaseChange

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {A' : Type u₂} [Category.{v₂} A'] [Abelian A']
  {D : Type u₃} [Category.{v₃} D] [Abelian D]
  {D' : Type u₄} [Category.{v₄} D'] [Abelian D']

/-- Let $R$ and $R'$ be exact functors of abelian categories, where $R$ preserves injective objects.
An isomorphism $F' ∘ R ≅ R' ∘ F$ of additive functors gives an isomorphism $(R^nF') ∘ R ≅ R' ∘
(R^nF)$ for each $n$. -/
noncomputable def rightDerivedBaseChangeIso [HasInjectiveResolutions A]
    [HasInjectiveResolutions A'] (R : A ⥤ A') [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] [R.PreservesInjectiveObjects] (F : A ⥤ D) [F.Additive]
    (F' : A' ⥤ D') [F'.Additive] (R' : D ⥤ D') [R'.Additive] [PreservesFiniteLimits R']
    [PreservesFiniteColimits R'] (α : R ⋙ F' ≅ F ⋙ R') (n : ℕ) :
    R ⋙ F'.rightDerived n ≅ F.rightDerived n ⋙ R' :=
  letI : R'.PreservesHomology := Functor.preservesHomologyOfExact R'
  (DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso R F' n).symm ≪≫
    Functor.rightDerivedIsoOfNatIso α n ≪≫ Functor.rightDerivedCompIso F R' n

end DCAG.HigherPushforwardBaseChange

end

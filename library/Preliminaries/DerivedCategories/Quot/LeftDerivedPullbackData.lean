/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/LeftDerivedPullbackData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Quot.DerivedPullbackSectionFunctor
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Left derived functors of a coherent pullback pseudofunctor datum

Let `P` be a pullback pseudofunctor datum (`CategoryTheory.PullbackData`) on a family of
categories `H a`, and let `Q a : H a ⥤ D a` be localizations.  If each inverse image along `f`
has a left derived functor `L f` with comparison `c f : Q b ⋙ L f ⟶ P.pull f ⋙ Q a`, the universal
property of left derived functors gives comparisons `L g ⋙ L f ⟶ L (f ≫ g)` and `𝟭 ⟶ L (𝟙 a)`.
This file shows that, when they are invertible, they make the `L f` a pullback pseudofunctor
datum which is coherent as soon as `P` is.  It also carries a coherent datum of additive functors
over to the homotopy categories of cochain complexes, and transports a datum along isomorphisms of
its inverse images.

## Main definitions

* `CategoryTheory.PullbackData.transport`: a datum transported along isomorphisms of its inverse
  images.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.PullbackData

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {A : Type u₁} [Category.{v₁} A] {H : A → Type u₂} [∀ a, Category.{v₂} (H a)]
  {D : A → Type u₃} [∀ a, Category.{v₃} (D a)]
  (Q : ∀ a, H a ⥤ D a) (W : ∀ a, MorphismProperty (H a)) [∀ a, (Q a).IsLocalization (W a)]
  (P : PullbackData A H) (L : ∀ {a b : A}, (a ⟶ b) → (D b ⥤ D a))
  (c : ∀ {a b : A} (f : a ⟶ b), Q b ⋙ L f ⟶ P.pull f ⋙ Q a)
  [hL : ∀ {a b : A} (f : a ⟶ b), (L f).IsLeftDerivedFunctor (c f) (W b)]

/-! ### Transport along isomorphisms of the inverse images -/

section Transport

variable {M : A → Type u₂} [∀ a, Category.{v₂} (M a)] (P' : PullbackData A M)
  (pull' : ∀ {a b : A}, (a ⟶ b) → (M b ⥤ M a)) (ε : ∀ {a b : A} (f : a ⟶ b), pull' f ≅ P'.pull f)

/-- **A pullback pseudofunctor datum transported along isomorphisms of its inverse images.** -/
abbrev transport : PullbackData A M where
  pull f := pull' f
  idIso a := ε (𝟙 a) ≪≫ P'.idIso a
  compIso f g := ε (f ≫ g) ≪≫ P'.compIso f g ≪≫
    (Functor.isoWhiskerLeft (pull' g) (ε f) ≪≫ Functor.isoWhiskerRight (ε g) (P'.pull f)).symm

end Transport

end CategoryTheory.PullbackData

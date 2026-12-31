/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Simplicial/AbelianLowerShriek/Exact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Exactness of the lower shriek of abelian sheaves

An additive right exact functor between abelian categories that preserves monomorphisms is exact.
The lower shriek of abelian sheaves along a continuous functor is additive and right exact, so
that its exactness follows if it preserves monomorphisms.

## Main results

* `DCAG.Sites.AbelianLowerShriek.exactFunctor_of_preservesMonomorphisms`: exactness from the
  preservation of monomorphisms.
* `DCAG.Sites.AbelianLowerShriek.additive_sheafPullback`,
  `DCAG.Sites.AbelianLowerShriek.preservesFiniteColimits_sheafPullback`: the lower shriek is
  additive and right exact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace DCAG.Sites.AbelianLowerShriek

section Abstract

variable {A : Type*} {B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- An additive right exact functor between abelian categories that preserves monomorphisms
preserves finite limits. -/
theorem preservesFiniteLimits_of_preservesMonomorphisms (F : A ⥤ B) [F.Additive]
    [PreservesFiniteColimits F] [F.PreservesMonomorphisms] : PreservesFiniteLimits F :=
  have : F.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels F
  F.preservesFiniteLimits_of_preservesHomology

/-- An additive right exact functor between abelian categories that preserves monomorphisms is
exact. -/
theorem exactFunctor_of_preservesMonomorphisms (F : A ⥤ B) [F.Additive]
    [PreservesFiniteColimits F] [F.PreservesMonomorphisms] : exactFunctor A B F :=
  (exactFunctor_iff F).2 ⟨preservesFiniteLimits_of_preservesMonomorphisms F, inferInstance⟩

end Abstract

section Sites

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{v} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
  (A : Type*) [Category* A]

/-- The restriction of sheaves along a continuous functor is additive. -/
instance additive_sheafPushforwardContinuous [Preadditive A] [G.IsContinuous J K] :
    (G.sheafPushforwardContinuous A J K).Additive where
  map_add := by intro X Y f g; ext U; exact rfl

variable [Abelian A] [G.IsContinuous J K] [HasWeakSheafify K A]
  [∀ P : Cᵒᵖ ⥤ A, G.op.HasLeftKanExtension P]

/-- The lower shriek of sheaves along a continuous functor preserves finite colimits. -/
instance preservesFiniteColimits_sheafPullback :
    PreservesFiniteColimits
      (Functor.sheafPullbackConstruction.sheafPullback G A J K) :=
  have := (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A J K).isLeftAdjoint
  inferInstance

/-- The lower shriek of sheaves along a continuous functor is additive. -/
instance additive_sheafPullback :
    (Functor.sheafPullbackConstruction.sheafPullback G A J K).Additive :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A J K).left_adjoint_additive

end Sites

end DCAG.Sites.AbelianLowerShriek

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Preadditive/Injective/GrothendieckFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Functorial injective embeddings in Grothendieck abelian categories

## Main definitions

* `DCAG.Injectives.FunctorialEmbedding.embedding`: an endofunctor `J` with injective values.
* `DCAG.Injectives.FunctorialEmbedding.unit`: a natural monomorphism from the identity to `J`.

## References

* [Stacks Project, Tag 0139](https://stacks.math.columbia.edu/tag/0139)
* [Stacks Project, Tag 079H](https://stacks.math.columbia.edu/tag/079H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped ZeroObject

universe w v u

namespace DCAG.Injectives.FunctorialEmbedding

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The functor that sends an object `X` to the morphism `X ⟶ 0`. -/
noncomputable def zeroArrowFunctor : C ⥤ Arrow C where
  obj X := Arrow.mk (0 : X ⟶ (0 : C))
  map f := Arrow.homMk f (𝟙 (0 : C)) (by simp)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- A functorial factorization of the morphisms of `C` into a monomorphism and a morphism with the
right lifting property for all monomorphisms. -/
noncomputable abbrev factorizationData :
    FunctorialFactorizationData (monomorphisms C) (monomorphisms C).rlp :=
  functorialFactorizationData _ _

/-- An endofunctor of `C` with injective values. -/
noncomputable def embedding : C ⥤ C := zeroArrowFunctor C ⋙ (factorizationData C).Z

/-- The values of `embedding C` are injective. -/
theorem injective_embedding_obj (X : C) : Injective ((embedding C).obj X) :=
  IsGrothendieckAbelian.instInjectiveZMonomorphismsRlpMonoMapFactorizationDataRlpOfNatHom
    (C := C) (X := X)

/-- The natural morphism from the identity to `embedding C`. -/
noncomputable def unit : 𝟭 C ⟶ embedding C where
  app X := (factorizationData C).i.app (Arrow.mk (0 : X ⟶ (0 : C)))
  naturality _ _ f := (factorizationData C).i.naturality ((zeroArrowFunctor C).map f)

/-- The morphism `X ⟶ (embedding C).obj X` is a monomorphism. -/
theorem mono_unit_app (X : C) : Mono ((unit C).app X) := (factorizationData C).hi _

end DCAG.Injectives.FunctorialEmbedding

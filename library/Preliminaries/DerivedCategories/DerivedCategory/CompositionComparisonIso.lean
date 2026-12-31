/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/CompositionComparisonIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors

/-!
# The canonical map `R(G ∘ F) ⟶ RG ∘ RF` on the bounded below derived category

Let `F : 𝒜 ⥤ ℬ` and `G : ℬ ⥤ 𝒞` be additive functors of abelian categories, `𝒜` and `ℬ` with enough
injectives.

## Main definitions

* `CategoryTheory.Functor.rightDerivedFunctorPlusComp`: the canonical map `R(G ∘ F) ⟶ RG ∘ RF`.

## Main results

* `CategoryTheory.Functor.rightDerivedFunctorPlusComp_fac`: its composition with the unit of
  `R(G ∘ F)` is `CategoryTheory.Functor.rightComparisonUnit`.
* `CategoryTheory.Functor.isIso_rightDerivedFunctorPlusComp`: it is an isomorphism if `F` preserves
  injective objects.

## References

* [Stacks Project, Tag 05T2](https://stacks.math.columbia.edu/tag/05T2)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public section

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Limits

namespace CategoryTheory.Functor

-- the general instance for a complex of injective objects is found first and does not apply
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type u} {D : Type u'} {E : Type u''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [EnoughInjectives C] [EnoughInjectives D]

/-- The canonical map `R(G ∘ F) ⟶ RG ∘ RF` of functors on `D⁺(𝒜)`. -/
noncomputable def rightDerivedFunctorPlusComp :
    (F ⋙ G).rightDerivedFunctorPlus ⟶
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  (F ⋙ G).rightDerivedFunctorPlus.rightDerivedDesc (F ⋙ G).rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso C) _ (rightComparisonUnit F G)

/-- The canonical map `R(G ∘ F) ⟶ RG ∘ RF` carries the unit of `R(G ∘ F)` to `G(F(K)) ⟶ RG(F(K)) ⟶
RG(RF(K))`. -/
lemma rightDerivedFunctorPlusComp_fac :
    (F ⋙ G).rightDerivedFunctorPlusUnith ≫
        Functor.whiskerLeft DerivedCategory.Plus.Qh (rightDerivedFunctorPlusComp F G) =
      rightComparisonUnit F G :=
  (F ⋙ G).rightDerivedFunctorPlus.rightDerived_fac (F ⋙ G).rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso C) _ (rightComparisonUnit F G)

/-- The formula of `rightDerivedFunctorPlusComp_fac` at a bounded below complex `K`. -/
lemma rightDerivedFunctorPlusComp_fac_app (K : HomotopyCategory.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnith.app K ≫
        (rightDerivedFunctorPlusComp F G).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          ((mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
        G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K) := by
  rw [← rightComparisonUnit_app F G K]
  simp [← rightDerivedFunctorPlusComp_fac F G]

section PreservesInjectiveObjects

variable [F.PreservesInjectiveObjects]

/-- Every term of `F(K)`, for `K` a bounded below complex of injective objects of `𝒜`, is an
injective object of `ℬ`. -/
private instance injective_mapHomotopyCategoryPlus_obj_as_X
    (K : HomotopyCategory.Plus (InjectiveObject C)) (n : ℤ) :
    Injective ((F.mapHomotopyCategoryPlus.obj
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K)).obj.as.X n) :=
  inferInstanceAs (Injective (F.obj ((InjectiveObject.ι C).obj (K.obj.as.X n))))

/-- If `F` preserves injective objects, then `RG ∘ RF` is a right derived functor of `G ∘ F`. -/
instance isRightDerivedFunctor_rightDerivedFunctorPlus_comp :
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (rightComparisonUnit F G) (HomotopyCategory.Plus.quasiIso C) :=
  (HomotopyCategory.Plus.localizerMorphism_derives
    ((F ⋙ G).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh)).isRightDerivedFunctor_of_isIso _ fun K ↦ by
    dsimp only [rightComparisonUnit, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    infer_instance

/-- If `F` preserves injective objects, then the canonical map `R(G ∘ F) ⟶ RG ∘ RF` is an
isomorphism. -/
instance isIso_rightDerivedFunctorPlusComp : IsIso (rightDerivedFunctorPlusComp F G) :=
  ((F ⋙ G).rightDerivedFunctorPlus.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (F ⋙ G).rightDerivedFunctorPlusUnith (HomotopyCategory.Plus.quasiIso C) _
    (rightComparisonUnit F G)).1 inferInstance

end PreservesInjectiveObjects

end CategoryTheory.Functor

end

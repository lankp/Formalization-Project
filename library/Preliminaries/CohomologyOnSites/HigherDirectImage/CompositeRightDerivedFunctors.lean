/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Right derived functors of a composition with an exact functor

Let `L` be an exact functor of abelian categories that preserves injective objects, and `G` an
additive functor on its target. Then `R^n(L ⋙ G) ≅ L ⋙ R^n G`. So the inverse image along a morphism
of sites that is exact and has an exact left adjoint does not change the cohomology.

## Main definitions

* `DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso`: the isomorphism of right derived
  functors of two isomorphic functors.
* `DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso`: the isomorphism
  `R^n(L ⋙ G) ≅ L ⋙ R^n G`.

## References

* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
* [Stacks Project, Tag 03YU](https://stacks.math.columbia.edu/tag/03YU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.CompositeRightDerived

/-- An exact functor that preserves injective objects maps injective resolutions to injective
resolutions. -/
noncomputable def mapInjectiveResolution {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [L.PreservesInjectiveObjects] {X : C} (I : InjectiveResolution X) :
    InjectiveResolution (L.obj X) where
  cocomplex := (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  injective n := L.injective_obj (I.cocomplex.X n)
  hasHomology := by
    have := L.preservesHomologyOfExact
    infer_instance
  ι := (HomologicalComplex.singleMapHomologicalComplex L (ComplexShape.up ℕ) 0).inv.app X ≫
    (L.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι
  quasiIso := by
    have := L.preservesHomologyOfExact
    infer_instance

/-- The augmentation of `mapInjectiveResolution` is the image of the augmentation. -/
lemma mapInjectiveResolution_ι_f_zero {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [L.PreservesInjectiveObjects] {X : C} (I : InjectiveResolution X) :
    (mapInjectiveResolution L I).ι.f 0 = L.map (I.ι.f 0) := by
  dsimp [mapInjectiveResolution]
  simp

/-- Isomorphic functors have isomorphic right derived functors. -/
noncomputable def rightDerivedNatIso {C D : Type*} [Category C] [Category D] [Abelian C]
    [HasInjectiveResolutions C] [Abelian D] {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ≅ G) (n : ℕ) : F.rightDerived n ≅ G.rightDerived n where
  hom := NatTrans.rightDerived α.hom n
  inv := NatTrans.rightDerived α.inv n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, α.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, α.inv_hom_id, NatTrans.rightDerived_id]

/-- If `L` is an exact functor that preserves injective objects and `G` is additive, then
`R^n(L ⋙ G) ≅ L ⋙ R^n G`. -/
noncomputable def compRightDerivedNatIso {C D E : Type*} [Category C] [Category D] [Category E]
    [Abelian C] [HasInjectiveResolutions C] [Abelian D] [HasInjectiveResolutions D] [Abelian E]
    (L : C ⥤ D) (G : D ⥤ E) [L.Additive] [G.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [L.PreservesInjectiveObjects]
    (n : ℕ) :
    (L ⋙ G).rightDerived n ≅ L ⋙ G.rightDerived n :=
  NatIso.ofComponents
    (fun X ↦ (injectiveResolution X).isoRightDerivedObj (L ⋙ G) n ≪≫
      ((mapInjectiveResolution L (injectiveResolution X)).isoRightDerivedObj G n).symm)
    fun {X Y} f ↦ by
      let φ := InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)
      have hφ : (injectiveResolution X).ι.f 0 ≫ φ.f 0 = f ≫ (injectiveResolution Y).ι.f 0 :=
        InjectiveResolution.desc_commutes_zero f _ _
      have hL := InjectiveResolution.isoRightDerivedObj_hom_naturality f _ _ φ hφ (L ⋙ G) n
      have hR := InjectiveResolution.isoRightDerivedObj_inv_naturality (L.map f)
        (mapInjectiveResolution L _) (mapInjectiveResolution L _)
        ((L.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) (by
          rw [mapInjectiveResolution_ι_f_zero, mapInjectiveResolution_ι_f_zero]
          exact (L.map_comp _ _).symm.trans ((congrArg L.map hφ).trans (L.map_comp _ _))) G n
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hL).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm)))

end DCAG.Cohomology.CompositeRightDerived

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/CompositionOfRightDerivedFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
import Preliminaries.Tags.StacksAttribute

/-!
# The right derived functor of a composition

Let `F : 𝒜 ⥤ ℬ` and `G : ℬ ⥤ 𝒞` be additive functors of abelian categories, `𝒜` and `ℬ` with enough
injectives.  The canonical map `R(G ∘ F) ⟶ RG ∘ RF` of functors on `D⁺(𝒜)` is an isomorphism if and
only if `F` carries injective objects to right acyclic objects for `G`.

## Main definitions

* `CategoryTheory.Functor.rightComparisonUnit`: the map `G(F(K)) ⟶ RG(F(K)) ⟶ RG(RF(K))`.

## Main results

* `CategoryTheory.Functor.isIso_iff_rightAcyclic_obj_injective`: `R(G ∘ F) ⟶ RG ∘ RF` is an
  isomorphism if and only if `F` maps injective objects to right acyclic ones ([Stacks, Tag 015M]).
* `CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic`: Leray's acyclicity
  lemma.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
* [Stacks Project, Tag 0157](https://stacks.math.columbia.edu/tag/0157)
* [Stacks Project, Tag 05T2](https://stacks.math.columbia.edu/tag/05T2)
-/

@[expose] public section

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Limits

namespace CategoryTheory.Functor

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type u} {D : Type u'} {E : Type u''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]

section

variable {C₁ : Type*} {C₂ : Type*} [Category* C₁] [Category* C₂]
  [Preadditive C₁] [Preadditive C₂] [HasZeroObject C₁] [HasZeroObject C₂]
  [HasBinaryBiproducts C₁] [HasBinaryBiproducts C₂] (Φ : C₁ ⥤ C₂) [Φ.Additive]

/-- The single complex on an object `X`, placed in degree `n`, is sent by an additive functor
`Φ` to the single complex on `Φ(X)` in degree `n`. -/
private noncomputable def mapHomotopyCategoryPlusObjSingleIso (n : ℤ) (X : C₁) :
    Φ.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C₁ n).obj X) ≅
      (HomotopyCategory.Plus.singleFunctor C₂ n).obj (Φ.obj X) :=
  (HomotopyCategory.Plus.ι C₂).preimageIso
    ((HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex Φ (ComplexShape.up ℤ) n).app X))

end

omit [HasDerivedCategory.{w} C] in
/-- Every term of the single complex on an injective object is injective. -/
private lemma injective_single_obj_as_X (n : ℤ) (I : C) [Injective I] (m : ℤ) :
    Injective (((HomotopyCategory.Plus.singleFunctor C n).obj I).obj.as.X m) :=
  inferInstanceAs (Injective (((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj I).X m))

section

variable {H : Type*} [Category* H] [EnoughInjectives C]

/-- A map `t : RΨ ⟶ R` out of a right derived functor of `Ψ : K⁺(𝒜) ⥤ ℋ` is an isomorphism if and
only if the induced map `Ψ ⟶ Qh ⋙ R` is one at every bounded below complex of injective objects. -/
private theorem isIso_iff_forall_isIso_app {Ψ : HomotopyCategory.Plus C ⥤ H}
    {RΨ R : DerivedCategory.Plus C ⥤ H} (α : Ψ ⟶ DerivedCategory.Plus.Qh ⋙ RΨ)
    [RΨ.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso C)]
    {β : Ψ ⟶ DerivedCategory.Plus.Qh ⋙ R} (t : RΨ ⟶ R)
    (ht : α ≫ Functor.whiskerLeft DerivedCategory.Plus.Qh t = β) :
    IsIso t ↔ ∀ K : HomotopyCategory.Plus C,
      (∀ n : ℤ, Injective (K.obj.as.X n)) → IsIso (β.app K) := by
  refine ⟨fun _ K hK ↦ ?_, fun h ↦ ?_⟩
  · rw [← ht, NatTrans.comp_app, Functor.whiskerLeft_app]
    infer_instance
  · rw [show t = RΨ.rightDerivedDesc α (HomotopyCategory.Plus.quasiIso C) R β from
        RΨ.rightDerived_ext α (HomotopyCategory.Plus.quasiIso C) R _ _
          (by rw [ht, Functor.rightDerived_fac]),
      ← Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc,
      (HomotopyCategory.Plus.localizerMorphism_derives Ψ).isRightDerivedFunctor_iff_isIso β]
    exact fun X ↦ h _ fun n ↦ inferInstance

end

/-- **Leray's acyclicity lemma.** A bounded below complex `K` of right acyclic objects for `G`
computes `RG`: the map `G(K) ⟶ RG(K)` is an isomorphism. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic (G : D ⥤ E) [G.Additive]
    [EnoughInjectives D] (K : HomotopyCategory.Plus D)
    (hK : ∀ n : ℤ, G.rightAcyclic (K.obj.as.X n)) :
    IsIso (G.rightDerivedFunctorPlusUnith.app K) := by
  rw [G.isIso_rightDerivedFunctorPlusUnith_app_iff]
  exact Functor.isIso_totalRightDerivedUnit_app_of_rightAcyclic G K.obj.as
    ((HomotopyCategory.plus_quotient_obj_iff K.obj.as).1 K.2) hK

/-- An object of `ℬ` is right acyclic for `G` exactly when the unit of `RG` is invertible at the
single complex on it in degree zero. -/
private lemma rightAcyclic_iff_isIso_rightDerivedFunctorPlusUnit_app (G : D ⥤ E) [G.Additive]
    [EnoughInjectives D] (A : D) :
    G.rightAcyclic A ↔ IsIso (G.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor D 0).obj A)) := by
  exact (G.isIso_rightDerivedFunctorPlusUnith_app_iff ..).symm

/-- The map `G(F(K)) ⟶ RG(F(K)) ⟶ RG(RF(K))` of functors `K⁺(𝒜) ⥤ D⁺(𝒞)`. -/
noncomputable def rightComparisonUnit (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [EnoughInjectives C] [EnoughInjectives D] :
    (F ⋙ G).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv
      DerivedCategory.Plus.Qh ≫
    Functor.whiskerLeft F.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
    Functor.whiskerRight F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus

/-- The component of the comparison transformation at a bounded below complex `K`. -/
lemma rightComparisonUnit_app (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [EnoughInjectives C] [EnoughInjectives D]
    (K : HomotopyCategory.Plus C) :
    (rightComparisonUnit F G).app K =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
        G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K) :=
  rfl

/-- The comparison transformation is invertible at a bounded below complex `K` of injective
objects of `𝒜` if and only if the unit of `RG` is invertible at `F(K)`. -/
private theorem isIso_app_iff_isIso_rightDerivedFunctorPlusUnit_app (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [EnoughInjectives C] [EnoughInjectives D]
    (K : HomotopyCategory.Plus C) (hK : ∀ n : ℤ, Injective (K.obj.as.X n)) :
    IsIso ((rightComparisonUnit F G).app K) ↔
      IsIso (G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K)) := by
  rw [rightComparisonUnit_app, isIso_comp_left_iff, isIso_comp_right_iff]

/-- The comparison transformation is invertible at the single complex on an injective object
`I` of `𝒜` in degree zero if and only if `F(I)` is right acyclic for `G`. -/
private theorem isIso_app_singleFunctor_obj_iff_rightAcyclic (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [EnoughInjectives C] [EnoughInjectives D] (I : C) [Injective I] :
    IsIso ((rightComparisonUnit F G).app
        ((HomotopyCategory.Plus.singleFunctor C 0).obj I)) ↔ G.rightAcyclic (F.obj I) := by
  rw [isIso_app_iff_isIso_rightDerivedFunctorPlusUnit_app F G _ (injective_single_obj_as_X 0 I),
    NatTrans.isIso_app_iff_of_iso G.rightDerivedFunctorPlusUnith
      (mapHomotopyCategoryPlusObjSingleIso F 0 I),
    rightAcyclic_iff_isIso_rightDerivedFunctorPlusUnit_app]

/-- **Stacks 015M.** Let `F : 𝒜 ⥤ ℬ` and `G : ℬ ⥤ 𝒞` be additive functors of abelian categories, `𝒜`
and `ℬ` with enough injectives. The canonical map `t : R(G ∘ F) ⟶ RG ∘ RF` of functors on `D⁺(𝒜)`,
which is the one that carries the unit of `R(G ∘ F)` to `G(F(K)) ⟶ RG(F(K)) ⟶ RG(RF(K))`, is an
isomorphism if and only if `F(I)` is right acyclic for `G` for every injective object `I`. -/
@[stacks 015M]
theorem isIso_iff_rightAcyclic_obj_injective (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [EnoughInjectives C] [EnoughInjectives D]
    (t : (F ⋙ G).rightDerivedFunctorPlus ⟶
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus)
    (ht : (F ⋙ G).rightDerivedFunctorPlusUnith ≫ whiskerLeft DerivedCategory.Plus.Qh t =
      whiskerRight (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv
          DerivedCategory.Plus.Qh ≫
        whiskerLeft F.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
        whiskerRight F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus) :
    IsIso t ↔ ∀ I : C, Injective I → G.rightAcyclic (F.obj I) :=
  (isIso_iff_forall_isIso_app (β := rightComparisonUnit F G)
    (F ⋙ G).rightDerivedFunctorPlusUnith t ht).trans
    ⟨fun h I _ ↦ (isIso_app_singleFunctor_obj_iff_rightAcyclic F G I).1
      (h _ (injective_single_obj_as_X 0 I)),
    fun h K hK ↦ (isIso_app_iff_isIso_rightDerivedFunctorPlusUnit_app F G K hK).2
      (isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic G _ fun n ↦ h _ (hK n))⟩

end CategoryTheory.Functor

end

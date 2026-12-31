/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Invertible sheaves of modules are closed under tensor product

## Main definitions

* `DCAG.SheafOfModules.TensorLeftUniversal`: a functor whose values are the sheaves associated with
  the presheaf tensor products `L ⊗ F`, given by the universal maps from these.
* `DCAG.SheafOfModules.IsInvertible`: a sheaf of `O`-modules is *invertible* when its tensor functor
  is an equivalence.
* `DCAG.SheafOfModules.TensorLeftUniversal.lift`: the unique extension of a map out of a presheaf
  tensor product.
* `DCAG.SheafOfModules.TensorLeftUniversal.comparison`: the comparison morphism between two functors
  satisfying the tensor universal property.
* `DCAG.SheafOfModules.TensorLeftUniversal.uniqueIso`: two functors with the universal property of
  `L ⊗ -` are isomorphic.
* `DCAG.SheafOfModules.tensorLeftSheafifyFunctorMap`: a morphism `A ⟶ B` of presheaves of modules
  induces `(A ⊗ -)^# ⟶ (B ⊗ -)^#`.
* `DCAG.SheafOfModules.tensorLeftFunctorUniversal`: the sheafified tensor functor has the tensor
  universal property.
* `DCAG.SheafOfModules.tensorLeftSheafifyFunctorIsoSheafify`: sheafifying a presheaf of modules
  before tensoring does not change the sheafified tensor functor.
* `DCAG.SheafOfModules.tensorLeftSheafifyFunctorTensorIso`: tensoring by a presheaf tensor product
  `A ⊗ B` is the composite of tensoring by `B` and tensoring by `A`.
* `DCAG.SheafOfModules.tensorLeftFunctorObjIso`: tensoring by the tensor product sheaf `L ⊗ N` is
  the composite of tensoring by `N` and tensoring by `L`.

## Main results

* `DCAG.SheafOfModules.TensorLeftUniversal.comparison_comp_comparison`: the two comparisons of two
  left tensor functors are inverse to each other.
* `DCAG.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence`: the universal-property
  definition of invertibility agrees with the constructed tensor functor being an equivalence.
* `DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence`: the existing tensor-functor API applies to
  any invertible sheaf of modules.
* `DCAG.SheafOfModules.isInvertible_of_iso`: a sheaf of modules isomorphic to an invertible one is
  invertible.
* `DCAG.SheafOfModules.tensorProduct_isInvertible`: the tensor product of two invertible sheaves of
  modules is invertible.

## References

* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 040A](https://stacks.math.columbia.edu/tag/040A)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))

attribute [local instance] monoidalCategoryPresheafOfModules
attribute [local implicit_reducible] TensorSheafification.structureSheaf

/-- A functor whose values are the sheaves associated with the presheaf tensor products `L ⊗ F`,
given by the universal maps from these. -/
structure TensorLeftUniversal
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) where
  /-- The natural maps from the presheaf tensor products. -/
  ι : SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
    (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj L.val ⟶
    F ⋙ SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)
  /-- Every map from the presheaf tensor product to a sheaf factors uniquely through `ι`. -/
  bijective (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
    hO)) :
    Function.Bijective (fun f : F.obj M ⟶ N ↦
      ι.app M ≫ (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
        hO)).map f)

/-- A sheaf of `O`-modules is *invertible* when its tensor functor is an equivalence. -/
@[stacks 01CS "invertible", stacks 0409 "invertible"]
class IsInvertible
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) : Prop
      where
  /-- Tensoring by `L` is represented by an equivalence. -/
  exists_tensorFunctor : ∃ F : SheafOfModules.{w}
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO),
    F.IsEquivalence ∧ Nonempty (TensorLeftUniversal O hO L F)

namespace TensorLeftUniversal

variable {O hO}
  {L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
  {F G : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}

/-- The unique extension of a map out of a presheaf tensor product. -/
noncomputable def lift (a : TensorLeftUniversal O hO L F)
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (f : (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj L.val).obj M ⟶
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)).obj
        N) : F.obj M ⟶ N :=
  (a.bijective M N).surjective f |>.choose

/-- The universal map followed by the lift of `f` is `f`. -/
@[reassoc (attr := simp)]
theorem ι_lift (a : TensorLeftUniversal O hO L F)
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (f : (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj L.val).obj M ⟶
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)).obj
        N) :
    a.ι.app M ≫ (SheafOfModules.forget _).map (a.lift M N f) = f :=
  (a.bijective M N).surjective f |>.choose_spec

/-- The comparison morphism between two functors satisfying the tensor universal property. -/
noncomputable def comparison (a : TensorLeftUniversal O hO L F)
    (b : TensorLeftUniversal O hO L G) : F ⟶ G where
  app M := a.lift M (G.obj M) (b.ι.app M)
  naturality {M N} f := by
    apply (a.bijective M (G.obj N)).injective
    change a.ι.app M ≫ (SheafOfModules.forget _).map
        (F.map f ≫ a.lift N (G.obj N) (b.ι.app N)) =
      a.ι.app M ≫ (SheafOfModules.forget _).map
        (a.lift M (G.obj M) (b.ι.app M) ≫ G.map f)
    simp only [Functor.map_comp, ← Category.assoc]
    have ha := a.ι.naturality f
    dsimp only [Functor.comp_map] at ha
    rw [← ha]
    simp only [Category.assoc, ι_lift]
    exact b.ι.naturality f

/-- The two comparisons of two left tensor functors are inverse to each other. -/
@[reassoc (attr := simp)]
theorem comparison_comp_comparison (a : TensorLeftUniversal O hO L F)
    (b : TensorLeftUniversal O hO L G) : a.comparison b ≫ b.comparison a = 𝟙 F := by
  ext1
  funext M
  apply (a.bijective M (F.obj M)).injective
  change a.ι.app M ≫ (SheafOfModules.forget _).map
      (a.lift M (G.obj M) (b.ι.app M) ≫ b.lift M (F.obj M) (a.ι.app M)) =
    a.ι.app M ≫ (SheafOfModules.forget _).map (𝟙 (F.obj M))
  rw [CategoryTheory.Functor.map_comp, ι_lift_assoc, ι_lift, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

/-- Two functors with the universal property of `L ⊗ -` are isomorphic. -/
noncomputable def uniqueIso (a : TensorLeftUniversal O hO L F)
    (b : TensorLeftUniversal O hO L G) : F ≅ G where
  hom := a.comparison b
  inv := b.comparison a

end TensorLeftUniversal

section Sheafification

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A morphism `A ⟶ B` of presheaves of modules induces `(A ⊗ -)^# ⟶ (B ⊗ -)^#`. -/
noncomputable def tensorLeftSheafifyFunctorMap
    {A B : PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj} (f : A ⟶ B) :
    (SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj A ⋙
      TensorSheafification.sheafify O hO) ⟶
    (SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj B ⋙
      TensorSheafification.sheafify O hO) :=
  Functor.whiskerRight
    (Functor.whiskerLeft
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      ((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).map f))
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO)

/-- The sheafified tensor functor has the tensor universal property. -/
noncomputable def tensorLeftFunctorUniversal
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    TensorLeftUniversal O hO L (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L)) where
  ι := Functor.whiskerLeft
    (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj L.val)
    (DCAG.SheafOfModules.Tensor.sheafificationAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit
  bijective M N :=
    ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).homEquiv
      (PresheafOfModules.tensorObj (O := O) L.val M.val)
      N).bijective

/-- The universal-property definition of invertibility agrees with the constructed tensor functor
being an equivalence. -/
theorem isInvertible_iff_tensorLeftFunctor_isEquivalence
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    IsInvertible O hO L ↔ (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O
        (forget₂ CommRingCat RingCat) hO⟩).obj L)).IsEquivalence := by
  constructor
  · rintro ⟨F, hF, ⟨a⟩⟩
    let := hF
    exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (a.uniqueIso (tensorLeftFunctorUniversal O hO L)) hF
  · intro h
    exact ⟨_, h, ⟨tensorLeftFunctorUniversal O hO L⟩⟩

/-- The existing tensor-functor API applies to any invertible sheaf of modules. -/
instance tensorLeftFunctor_isEquivalence
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [h : IsInvertible O hO L] : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O
        (forget₂ CommRingCat RingCat) hO⟩).obj L)).IsEquivalence :=
  (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO L).mp h

/-- A sheaf of modules isomorphic to an invertible one is invertible. -/
theorem isInvertible_of_iso
    {L L' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)}
    (e : L ≅ L') [IsInvertible O hO L] : IsInvertible O hO L' :=
  (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO L').mpr
    (Functor.isEquivalence_of_iso ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso e))

/-- Sheafifying a presheaf of modules before tensoring does not change the sheafified tensor
functor. -/
noncomputable def tensorLeftSheafifyFunctorIsoSheafify
    (A : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
      :
    (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj A ⋙
      DCAG.SheafOfModules.TensorSheafification.sheafify O hO) ≅
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj
        (((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A).val) ⋙
      DCAG.SheafOfModules.TensorSheafification.sheafify O hO) :=
  let β := Functor.whiskerRight
    (Functor.whiskerLeft (SheafOfModules.forget
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      ((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).map
        (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO A)))
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO)
  have h : ∀ F, IsIso (β.app F) := fun F ↦
    DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight O hO
      (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO A) F.val
      (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_toSheafify O hO A)
  NatIso.ofComponents (fun F ↦ @asIso _ _ _ _ (β.app F) (h F)) fun f ↦ β.naturality f

/-- The associator of presheaves of modules is natural in the third factor, after sheafification. -/
private theorem sheafify_map_tensorHom_comp_associator_hom
    (A B : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj)
    {M N : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj} (f : M ⟶ N) :
    (TensorSheafification.sheafify O hO).map
        (PresheafOfModules.tensorHom (O := O) (𝟙 (PresheafOfModules.tensorObj A B)) f) ≫
      (TensorSheafification.sheafify O hO).map (α_ A B N).hom =
    (TensorSheafification.sheafify O hO).map (α_ A B M).hom ≫
      (TensorSheafification.sheafify O hO).map (PresheafOfModules.tensorHom (O := O) (𝟙 A)
        (PresheafOfModules.tensorHom (O := O) (𝟙 B) f)) := by
  refine ((TensorSheafification.sheafify O hO).map_comp _ _).symm.trans
    ((congrArg (TensorSheafification.sheafify O hO).map ?_).trans
      ((TensorSheafification.sheafify O hO).map_comp _ _))
  refine PresheafOfModules.hom_ext fun openSet ↦ ModuleCat.hom_ext ?_
  exact TensorProduct.ext_threefold fun _ _ _ ↦ rfl

/-- Tensoring by a presheaf tensor product `A ⊗ B` is the composite of tensoring by `B` and
tensoring by `A`. -/
noncomputable def tensorLeftSheafifyFunctorTensorIso
    (A B : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO).obj) :
    (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj (A ⊗ B) ⋙
      DCAG.SheafOfModules.TensorSheafification.sheafify O hO) ≅
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj B ⋙
      DCAG.SheafOfModules.TensorSheafification.sheafify O hO) ⋙
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj A ⋙
      DCAG.SheafOfModules.TensorSheafification.sheafify O hO) :=
  let β := Functor.whiskerRight
    (Functor.whiskerLeft
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj B)
      (Functor.whiskerRight (DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction O
        hO).unit ((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj A)))
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO)
  have h : ∀ F, IsIso (β.app F) := fun F ↦
    DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft O hO A
      (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO (B ⊗ F.val))
      (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_toSheafify O hO (B ⊗ F.val))
  NatIso.ofComponents
      (F := SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj
          (PresheafOfModules.tensorObj A B) ⋙ TensorSheafification.sheafify O hO)
      (G := SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj B ⋙
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj A ⋙
        TensorSheafification.sheafify O hO)
      (fun M ↦ (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).mapIso
        (α_ A B M.val))
      (fun {M N} morphism ↦ by
        exact sheafify_map_tensorHom_comp_associator_hom O hO A B morphism.val) ≪≫
    NatIso.ofComponents (fun F ↦ @asIso _ _ _ _ (β.app F) (h F)) fun f ↦ β.naturality f

/-- Over the sheaf of rings of `O`, the sheafification `DCAG.SheafOfModules.Tensor.sheafification`
through which `DCAG.SheafOfModules.Tensor.sheafTensor` sheafifies is
`DCAG.SheafOfModules.TensorSheafification.sheafify O hO`. -/
private theorem sheafification_eq_sheafify :
    DCAG.SheafOfModules.Tensor.sheafification
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ =
      DCAG.SheafOfModules.TensorSheafification.sheafify O hO :=
  DCAG.SheafOfModules.Tensor.sheafification_def _

/-- Tensoring by the tensor product sheaf `L ⊗ N` is the composite of tensoring by `N` and tensoring
by `L`. -/
noncomputable def tensorLeftFunctorObjIso
    (L N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L)).obj N)) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N) ⋙
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L) :=
  eqToIso (by
      exact congrArg (fun sheafification ↦ SheafOfModules.forget
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
            (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj
              (sheafification.obj (L.val ⊗ N.val : PresheafOfModules.{w}
                (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)).val ⋙
            sheafification)
        (sheafification_eq_sheafify O hO)) ≪≫
    (tensorLeftSheafifyFunctorIsoSheafify O hO (L.val ⊗ N.val)).symm ≪≫
    tensorLeftSheafifyFunctorTensorIso O hO L.val N.val ≪≫
    eqToIso (by
      exact congrArg (fun sheafification ↦
          (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
            (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj N.val ⋙ sheafification) ⋙
          (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
            (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj L.val ⋙ sheafification))
        (sheafification_eq_sheafify O hO).symm)

/-- The tensor product of two invertible sheaves of modules is invertible. -/
@[stacks 01CT "tensor_invertible", stacks 040A "part (1)", instance]
theorem tensorProduct_isInvertible
    (L N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] [IsInvertible O hO N] :
    IsInvertible O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L)).obj N) :=
  (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO _).mpr
    (Functor.isEquivalence_of_iso (tensorLeftFunctorObjIso O hO L N).symm)

end Sheafification

end DCAG.SheafOfModules

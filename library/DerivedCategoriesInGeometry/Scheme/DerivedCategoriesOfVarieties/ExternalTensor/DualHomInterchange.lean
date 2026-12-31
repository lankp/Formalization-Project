/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/DualHomInterchange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.DualHomPure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidalBraided
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorBraided

/-!
# The value of the duality bijection at a pure map, through the interchange

The bijection `Hom_{𝒪_{X ×_S Y}}(ℰ ⊠ 𝒢, ℱ) ≃ Γ(X ×_S Y, ℱ ⊗ (ℰ^∨ ⊠ 𝒢^∨))` carries a pure map
`a ⊠ b` to the monoidal product of the duality sections of `pr₁^*a` and of `pr₂^*b`, followed by the
interchange of the two middle factors.

## Main results

* `CategoryTheory.nestedTensorSection_comp_whiskerLeft_braiding_inv`: in a braided category the
  nested product of two sections, read through the braiding, is their monoidal product followed by
  `CategoryTheory.MonoidalCategory.tensorμ`.
* `AlgebraicGeometry.tensorSheafInterchange_hom_eq`: `AlgebraicGeometry.tensorSheafInterchange` is
  `CategoryTheory.MonoidalCategory.tensorμ` of the monoidal structure on the sheaves of modules.
* `AlgebraicGeometry.tensorSheafInterchange_hom_eq_inv`: the interchange is inverse to the
  interchange with the middle two factors exchanged.
* `AlgebraicGeometry.externalTensorDualTensorHomEquiv_externalTensorProductMap_tensorIso`: the value
  of the duality bijection at `a ⊠ b`.

## Implementation notes

The modules on a ringed space have three monoidal structures here, with the same tensor product and
unit: `AlgebraicGeometry.ringedSpaceMonoidal`, `DCAG.SheafOfModules.OnSpace.monoidal` and the strict
one, `DCAG.PullbackGradedAlgebra.monoidalCategory`. Each structural morphism of the first two is
compared with that of the third.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

@[expose] public noncomputable section

-- With these two reducible, `rw` and `simp` identify `⟨X.presheaf, X.IsSheaf⟩` with `X.sheaf`.
attribute [local implicit_reducible] TopCat.Sheaf TopCat.Presheaf.IsSheaf

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The nested product of two sections, read through the symmetry, is their monoidal product
followed by the interchange. -/
theorem nestedTensorSection_comp_whiskerLeft_braiding_inv [BraidedCategory C] {A B D₀ E : C}
    (s : 𝟙_ C ⟶ A ⊗ B) (t : 𝟙_ C ⟶ D₀ ⊗ E) :
    nestedTensorSection s t ≫ (A ⊗ D₀) ◁ (β_ B E).inv =
      (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ tensorμ A B D₀ E := by
  rw [nestedTensorSection_eq_swappedTensorSection_braiding]
  dsimp only [swappedTensorSection]
  rw [BraidedCategory.braiding_tensor_right_hom, tensorμ]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc,
    show (A ⊗ D₀) ◁ (β_ B E).inv = (whiskerLeftIso (A ⊗ D₀) (β_ B E)).inv from rfl,
    Iso.comp_inv_eq]
  change _ = _ ≫ (A ⊗ D₀) ◁ (β_ B E).hom
  monoidal

/-- In a symmetric category the interchange is inverse to the interchange with the two middle
factors exchanged. -/
theorem tensorμ_comp_tensorμ [BraidedCategory C]
    (hsymm : ∀ P Q : C, (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q)) (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ tensorμ X₁ Y₁ X₂ Y₂ = 𝟙 _ := by
  have h : tensorμ X₁ Y₁ X₂ Y₂ = tensorδ X₁ X₂ Y₁ Y₂ := by
    simp only [tensorμ, tensorδ, Iso.inv_ext' (hsymm X₂ Y₁)]
  rw [h, tensorμ_tensorδ]

/-- The interchange `CategoryTheory.MonoidalCategory.tensorμ`, with its three middle factors
whiskered together. -/
private theorem associator_whiskerLeft_eq_tensorμ [BraidedCategory C] (X₁ X₂ Y₁ Y₂ : C) :
    (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫ X₁ ◁ ((α_ X₂ Y₁ Y₂).inv ≫ (β_ X₂ Y₁).hom ▷ Y₂ ≫
      (α_ Y₁ X₂ Y₂).hom) ≫ (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv = tensorμ X₁ X₂ Y₁ Y₂ := by
  simp only [tensorμ, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The monoidal product of an inverse isomorphism with an identity is a right whiskering. -/
private theorem tensorIso_symm_refl_right_hom {A A' : C} (e : A' ≅ A) (B : C) :
    (e.symm ⊗ᵢ Iso.refl B).hom = e.inv ▷ B := by
  rw [tensorIso_hom, Iso.refl_hom, tensorHom_id, Iso.symm_hom]

/-- The monoidal product of an identity with an isomorphism is a left whiskering. -/
private theorem tensorIso_refl_left_hom (A : C) {B B' : C} (e : B ≅ B') :
    (Iso.refl A ⊗ᵢ e).hom = A ◁ e.hom := by
  rw [tensorIso_hom, Iso.refl_hom, id_tensorHom]

end CategoryTheory

namespace AlgebraicGeometry

open DCAG.SheafOfModules.TensorStalkRingedSpace DCAG.SheafOfModules.OnSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-! ### The interchange of the tensor product sheaf, in the re-seated structure -/

section Reseated

attribute [local instance] ringedSpaceMonoidal ringedSpaceBraided

/-- The interchange isomorphism of the tensor product sheaf is the interchange
`CategoryTheory.MonoidalCategory.tensorμ` of the monoidal structure it is built from.  This is the
definition of `AlgebraicGeometry.tensorSheafInterchange` with its middle factor named. -/
theorem tensorSheafInterchange_hom_eq_tensorμ
    (A B C D : SheafOfModules.{u} (structureSheafRing X)) :
    (tensorSheafInterchange X A B C D).hom = tensorμ A B C D :=
  associator_whiskerLeft_eq_tensorμ A B C D

end Reseated

/-! ### Comparison of the three monoidal structures -/

section Bridges

attribute [local instance] DCAG.SheafOfModules.OnSpace.monoidal
  DCAG.SheafOfModules.OnSpace.braided

/-- Left whiskering in `DCAG.SheafOfModules.OnSpace.monoidal` is left whiskering in the strict
monoidal structure `DCAG.PullbackGradedAlgebra.monoidalCategory`. Both are the localized left
whiskering conjugated by `DCAG.SheafOfModules.tensorObjIso`. -/
theorem onSpace_whiskerLeft_eq_strict (A : SheafOfModules.{u} (structureSheafRing X))
    {B B' : SheafOfModules.{u} (structureSheafRing X)} (f : B ⟶ B') :
    A ◁ f =
      @MonoidalCategoryStruct.whiskerLeft _ _
        (DCAG.PullbackGradedAlgebra.monoidalCategory X).toMonoidalCategoryStruct A B B' f := by
  rw [DCAG.SheafOfModules.OnSpace.whiskerLeft_eq X A f]
  simp only [DCAG.SheafOfModules.OnSpace.sheafModuleTensorCompareIso_eq]
  exact (DCAG.SheafOfModules.Strict.whiskerLeft_eq X.presheaf
    (structureSheafRing X).property A f).symm

/-- Right whiskering in `DCAG.SheafOfModules.OnSpace.monoidal` is right whiskering in the strict
monoidal structure `DCAG.PullbackGradedAlgebra.monoidalCategory`. -/
theorem onSpace_whiskerRight_eq_strict
    {A A' : SheafOfModules.{u} (structureSheafRing X)} (f : A ⟶ A')
    (B : SheafOfModules.{u} (structureSheafRing X)) :
    f ▷ B =
      @MonoidalCategoryStruct.whiskerRight _ _
        (DCAG.PullbackGradedAlgebra.monoidalCategory X).toMonoidalCategoryStruct A A' f B := by
  rw [DCAG.SheafOfModules.OnSpace.whiskerRight_eq X f B]
  simp only [DCAG.SheafOfModules.OnSpace.sheafModuleTensorCompareIso_eq]
  exact (DCAG.SheafOfModules.Strict.whiskerRight_eq X.presheaf
    (structureSheafRing X).property f B).symm

/-- The braiding of `DCAG.SheafOfModules.OnSpace.braided` is the braiding of the strict monoidal
structure `DCAG.PullbackGradedAlgebra.monoidalCategory`. Both are
`DCAG.SheafOfModules.tensorSheafBraiding`. -/
theorem onSpace_braiding_eq_strict (A B : SheafOfModules.{u} (structureSheafRing X)) :
    (β_ A B).hom =
      (@BraidedCategory.braiding _ _ (DCAG.PullbackGradedAlgebra.monoidalCategory X)
        (DCAG.PullbackTensorCoherence.braidedCategory X) A B).hom :=
  congrArg Iso.hom
    ((DCAG.SheafOfModules.OnSpace.braiding_eq_tensorSheafBraiding X A B).trans
      (DCAG.SheafOfModules.braiding_eq_tensorSheafBraiding X.presheaf
        (structureSheafRing X).property A B).symm)

/-- The associator of `DCAG.SheafOfModules.OnSpace.monoidal` is the associator of the strict
monoidal structure. -/
theorem onSpace_associator_eq_strict (A B C : SheafOfModules.{u} (structureSheafRing X)) :
    α_ A B C =
      @MonoidalCategoryStruct.associator _ _
        (DCAG.PullbackGradedAlgebra.monoidalCategory X).toMonoidalCategoryStruct A B C := by
  apply Iso.ext
  have strictFormula := congrArg Iso.hom
    (DCAG.SheafOfModules.Strict.associator_eq X.presheaf (structureSheafRing X).property A B C)
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at strictFormula
  rw [@tensorIso_symm_refl_right_hom _ _
      (DCAG.SheafOfModules.monoidalCategory X.presheaf (structureSheafRing X).property) _ _
      (DCAG.SheafOfModules.tensorObjIso X.presheaf (structureSheafRing X).property A B) C,
    @tensorIso_refl_left_hom _ _
      (DCAG.SheafOfModules.monoidalCategory X.presheaf (structureSheafRing X).property) A _ _
      (DCAG.SheafOfModules.tensorObjIso X.presheaf (structureSheafRing X).property B C)]
    at strictFormula
  rw [DCAG.SheafOfModules.OnSpace.associator_hom_eq]
  refine Eq.trans ?_ strictFormula.symm
  rw [DCAG.SheafOfModules.OnSpace.sheafModuleTensorCompareIso_eq X
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj A).obj B) C,
    DCAG.SheafOfModules.OnSpace.sheafModuleTensorCompareIso_eq X A
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj B).obj C),
    DCAG.SheafOfModules.OnSpace.sheafModuleTensorCompareIso_eq X A B,
    DCAG.SheafOfModules.OnSpace.sheafModuleTensorCompareIso_eq X B C]
  rfl

/-- The associator of `AlgebraicGeometry.ringedSpaceMonoidal` is the associator of the strict
monoidal structure. -/
theorem reseated_associator_eq_strict (A B C : SheafOfModules.{u} (structureSheafRing X)) :
    @MonoidalCategoryStruct.associator _ _
        (ringedSpaceMonoidal X).toMonoidalCategoryStruct A B C =
      @MonoidalCategoryStruct.associator _ _
        (DCAG.PullbackGradedAlgebra.monoidalCategory X).toMonoidalCategoryStruct A B C :=
  _root_.SheafOfModules.associator_eq_strict X.sheaf A B C

/-- The structures `AlgebraicGeometry.ringedSpaceMonoidal` and
`DCAG.SheafOfModules.OnSpace.monoidal` have the same left whiskering. -/
theorem reseated_whiskerLeft_eq_onSpace (A : SheafOfModules.{u} (structureSheafRing X))
    {B B' : SheafOfModules.{u} (structureSheafRing X)} (f : B ⟶ B') :
    @MonoidalCategoryStruct.whiskerLeft _ _
        (ringedSpaceMonoidal X).toMonoidalCategoryStruct A B B' f = A ◁ f :=
  (DCAG.RingedSpace.whiskerLeft_eq_strict A f).trans
    (onSpace_whiskerLeft_eq_strict X A f).symm

/-- The structures `AlgebraicGeometry.ringedSpaceMonoidal` and
`DCAG.SheafOfModules.OnSpace.monoidal` have the same right whiskering. -/
theorem reseated_whiskerRight_eq_onSpace
    {A A' : SheafOfModules.{u} (structureSheafRing X)} (f : A ⟶ A')
    (B : SheafOfModules.{u} (structureSheafRing X)) :
    @MonoidalCategoryStruct.whiskerRight _ _
        (ringedSpaceMonoidal X).toMonoidalCategoryStruct A A' f B = f ▷ B :=
  (DCAG.RingedSpace.whiskerRight_eq_strict f B).trans
    (onSpace_whiskerRight_eq_strict X f B).symm

/-- The structures `AlgebraicGeometry.ringedSpaceMonoidal` and
`DCAG.SheafOfModules.OnSpace.monoidal` have the same braiding. -/
theorem reseated_braiding_eq_onSpace (A B : SheafOfModules.{u} (structureSheafRing X)) :
    (@BraidedCategory.braiding _ _ (ringedSpaceMonoidal X) (ringedSpaceBraided X) A B).hom =
      (β_ A B).hom :=
  (DCAG.PullbackSheafTensor.braiding_eq_strict X A B).trans
    (onSpace_braiding_eq_strict X A B).symm

/-- The structures `AlgebraicGeometry.ringedSpaceMonoidal` and
`DCAG.SheafOfModules.OnSpace.monoidal` have the same associator. -/
theorem reseated_associator_eq_onSpace (A B C : SheafOfModules.{u} (structureSheafRing X)) :
    @MonoidalCategoryStruct.associator _ _
        (ringedSpaceMonoidal X).toMonoidalCategoryStruct A B C = α_ A B C :=
  (reseated_associator_eq_strict X A B C).trans (onSpace_associator_eq_strict X A B C).symm

/-- The structures `AlgebraicGeometry.ringedSpaceMonoidal` and
`DCAG.SheafOfModules.OnSpace.monoidal` have the same interchange.  The interchange is a composite
of associators, whiskerings and one braiding, and the two structures agree on each. -/
theorem reseated_tensorμ_eq_onSpace (A B C D : SheafOfModules.{u} (structureSheafRing X)) :
    @tensorμ _ _ (ringedSpaceMonoidal X) (ringedSpaceBraided X) A B C D = tensorμ A B C D := by
  simp only [tensorμ]
  rw [reseated_associator_eq_onSpace, reseated_associator_eq_onSpace,
    reseated_associator_eq_onSpace, reseated_associator_eq_onSpace,
    reseated_whiskerLeft_eq_onSpace, reseated_whiskerLeft_eq_onSpace,
    reseated_whiskerLeft_eq_onSpace, reseated_whiskerRight_eq_onSpace,
    reseated_braiding_eq_onSpace]
  rfl

/-! ### The interchange is that of the monoidal structure -/

/-- The interchange isomorphism `AlgebraicGeometry.tensorSheafInterchange` is the interchange
`CategoryTheory.MonoidalCategory.tensorμ` of the monoidal structure
`DCAG.SheafOfModules.OnSpace.monoidal`. -/
theorem tensorSheafInterchange_hom_eq
    (A B C D : SheafOfModules.{u} (structureSheafRing X)) :
    (tensorSheafInterchange X A B C D).hom = tensorμ A B C D :=
  (tensorSheafInterchange_hom_eq_tensorμ X A B C D).trans
    (reseated_tensorμ_eq_onSpace X A B C D)

/-- The interchange of the tensor product sheaf is inverse to the interchange with the two middle
factors exchanged.  Both are `CategoryTheory.MonoidalCategory.tensorμ` of the monoidal structure on
the sheaves of modules, whose braiding is a symmetry. -/
theorem tensorSheafInterchange_hom_eq_inv
    (A B C D : SheafOfModules.{u} (structureSheafRing X)) :
    (tensorSheafInterchange X A C B D).hom = (tensorSheafInterchange X A B C D).inv :=
  Iso.inv_ext' (by
    simp only [tensorSheafInterchange_hom_eq]
    exact tensorμ_comp_tensorμ (braiding_symmetry X) A B C D)

end Bridges

/-! ### The value of the duality bijection at a pure map, through the interchange -/

section Scheme

open DCAG.FiniteLocallyFree DCAG.AlgebraicGeometry.ReflexiveModules
open AlgebraicGeometry.VectorBundleKZero

attribute [local instance] onSpaceModulesMonoidal

variable {X' Y' S : Scheme.{u}} (f : X' ⟶ S) (g : Y' ⟶ S)

/-- The value of the duality bijection at a pure map `a ⊠ b`, as the monoidal product of the
two factor sections followed by the interchange. -/
theorem externalTensorDualTensorHomEquiv_externalTensorProductMap_interchange
    (E E₂ : X'.Modules) (G G₂ : Y'.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X'.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y'.ringCatSheaf) G)
    (a : E ⟶ E₂) (b : G ⟶ G₂) :
    externalTensorDualTensorHomEquiv f g E G (externalTensorProduct f g E₂ G₂) hE hG
        (externalTensorProductMap f g a b) =
      (λ_ (𝟙_ (Limits.pullback f g).Modules)).inv ≫
        MonoidalCategory.tensorHom
            (@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal (Limits.pullback f g)) _ _
                (externalTensorProductFirstPairing f g E hE) ≫
              MonoidalCategory.whiskerRight
                ((Scheme.Modules.pullback (Limits.pullback.fst f g)).map a)
                ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj (dualSheaf E)))
            (@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal (Limits.pullback f g)) _ _
                (externalTensorProductSecondPairing f g G hG) ≫
              MonoidalCategory.whiskerRight
                ((Scheme.Modules.pullback (Limits.pullback.snd f g)).map b)
                ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj (dualSheaf G))) ≫
          (tensorSheafInterchange (Limits.pullback f g).toRingedSpace
            ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj E₂)
            ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj (dualSheaf E))
            ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj G₂)
            ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj (dualSheaf G))).hom := by
  let _ : @BraidedCategory _ _ (onSpaceModulesMonoidal (Limits.pullback f g)) :=
    DCAG.SheafOfModules.OnSpace.braided (Limits.pullback f g).toRingedSpace
  refine Eq.trans (externalTensorDualTensorHomEquiv_externalTensorProductMap f g E E₂ G G₂
    hE hG a b) ?_
  refine Eq.trans (nestedTensorSection_comp_whiskerLeft_braiding_inv _ _) ?_
  have hint := tensorSheafInterchange_hom_eq (Limits.pullback f g).toRingedSpace
    ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj E₂)
    ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj (dualSheaf E))
    ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj G₂)
    ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj (dualSheaf G))
  exact congrArg (fun t ↦ _ ≫ _ ≫ t) hint.symm

/-- The interchange of the tensor product sheaf, followed by
`AlgebraicGeometry.externalTensorProductTensorIso`, is the comparison of a pullback with a tensor
product. -/
theorem tensorSheafInterchange_comp_externalTensorProductTensorIso
    (E E' : X'.Modules) (G G' : Y'.Modules) :
    (tensorSheafInterchange (Limits.pullback f g).toRingedSpace
          ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj E)
          ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj E')
          ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj G)
          ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj G')).hom ≫
        (externalTensorProductTensorIso f g E E' G G').hom =
      (tensorSheafMapIso (Limits.pullback f g).toRingedSpace
        (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
          (Limits.pullback.fst f g) E E').symm
        (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
          (Limits.pullback.snd f g) G G').symm).hom := by
  have h : (externalTensorProductTensorIso f g E E' G G').hom =
      (tensorSheafInterchange (Limits.pullback f g).toRingedSpace
            ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj E)
            ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj G)
            ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj E')
            ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj G')).hom ≫
        (tensorSheafMapIso (Limits.pullback f g).toRingedSpace
          (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
            (Limits.pullback.fst f g) E E').symm
          (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
            (Limits.pullback.snd f g) G G').symm).hom := rfl
  rw [h,
    tensorSheafInterchange_hom_eq_inv (Limits.pullback f g).toRingedSpace
      ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj E)
      ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj G)
      ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj E')
      ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj G')]
  exact Iso.inv_hom_id_assoc _ _

/-- The value of the duality bijection at a pure map `a ⊠ b` is the monoidal product of the duality
sections of `pr₁^*a` and of `pr₂^*b`, up to the comparison of a pullback with a tensor product. -/
theorem externalTensorDualTensorHomEquiv_externalTensorProductMap_tensorIso
    (E E₂ : X'.Modules) (G G₂ : Y'.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X'.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y'.ringCatSheaf) G)
    (a : E ⟶ E₂) (b : G ⟶ G₂) :
    externalTensorDualTensorHomEquiv f g E G (externalTensorProduct f g E₂ G₂) hE hG
          (externalTensorProductMap f g a b) ≫
        (externalTensorProductTensorIso f g E₂ (dualSheaf E) G₂ (dualSheaf G)).hom =
      (λ_ (𝟙_ (Limits.pullback f g).Modules)).inv ≫
        MonoidalCategory.tensorHom
            (@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal (Limits.pullback f g)) _ _
                (externalTensorProductFirstPairing f g E hE) ≫
              MonoidalCategory.whiskerRight
                ((Scheme.Modules.pullback (Limits.pullback.fst f g)).map a)
                ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj (dualSheaf E)))
            (@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal (Limits.pullback f g)) _ _
                (externalTensorProductSecondPairing f g G hG) ≫
              MonoidalCategory.whiskerRight
                ((Scheme.Modules.pullback (Limits.pullback.snd f g)).map b)
                ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj (dualSheaf G))) ≫
          (tensorSheafMapIso (Limits.pullback f g).toRingedSpace
            (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
              (Limits.pullback.fst f g) E₂ (dualSheaf E)).symm
            (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
              (Limits.pullback.snd f g) G₂ (dualSheaf G)).symm).hom := by
  refine Eq.trans (congrArg (fun z ↦ z ≫
    (externalTensorProductTensorIso f g E₂ (dualSheaf E) G₂ (dualSheaf G)).hom)
      (externalTensorDualTensorHomEquiv_externalTensorProductMap_interchange f g E E₂ G G₂
        hE hG a b)) ?_
  refine Eq.trans (DCAG.SheafOfModules.comp_assoc₃ _ _ _ _) ?_
  exact whisker_eq _ (whisker_eq _
    (tensorSheafInterchange_comp_externalTensorProductTensorIso f g E₂ (dualSheaf E) G₂
      (dualSheaf G)))

end Scheme

end AlgebraicGeometry

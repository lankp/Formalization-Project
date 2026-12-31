/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom

/-!
# The canonical morphism from the pullback of a derived internal hom

Let `h : X ⟶ Y` be a morphism of ringed spaces. For `K` and `M` in `D(O_Y)` there is a canonical
morphism `Lh^* RSheafHom(K, M) ⟶ RSheafHom(Lh^* K, Lh^* M)`. It corresponds to the pullback of the
evaluation `RSheafHom(K, M) ⊗^L K ⟶ M`. The same construction applies to any functor that is
compatible with tensor products.

## Main definitions

* `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.homComparison`: the comparison
  `P H(A, B) ⟶ H(P A, P B)` of a functor `P`.
* `DCAG.Cohomology.DerivedInternalHomPullback.tensorBridge`: the isomorphism of the two forms of the
  derived tensor product.
* `DCAG.Cohomology.DerivedInternalHomPullback.pullbackTensorIso`: the isomorphism
  `Lh^*(K ⊗^L L) ≅ Lh^* K ⊗^L Lh^* L`.
* `DCAG.Cohomology.DerivedInternalHomPullback.derivedPullbackSheafHomMap`: the canonical morphism.

## References

* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedPullbackTensor

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

noncomputable section

/-- Two objects each identified with a third, compatibly with a morphism, are identified with
each other compatibly with that morphism.  This is the algebra of a comparison written as
`c₁ ≪≫ c₂.symm`: a naturality square for each of the two legs gives one for the composite. -/
theorem conjugate_comparison {E : Type*} [Category E] {P P' Q₁ Q₂ T T' : E}
    (u : P ⟶ P') (v : Q₁ ⟶ Q₂) (w : T ⟶ T')
    (c₁ : P ≅ T) (c₁' : P' ≅ T') (c₂ : Q₁ ≅ T) (c₂' : Q₂ ≅ T')
    (hl : u ≫ c₁'.hom = c₁.hom ≫ w) (hr : v ≫ c₂'.hom = c₂.hom ≫ w) :
    u ≫ (c₁' ≪≫ c₂'.symm).hom = (c₁ ≪≫ c₂.symm).hom ≫ v := by
  have key : w ≫ c₂'.inv = c₂.inv ≫ v := by
    apply (cancel_mono c₂'.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hr,
      Iso.inv_hom_id_assoc]
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, hl, Category.assoc, key, Category.assoc]

/-! ### Functors and internal hom -/

namespace Transpose

variable {D₁ D₂ : Type*} [Category D₁] [Category D₂]
  (P : D₁ ⥤ D₂) (H₁ : D₁ᵒᵖ ⥤ D₁ ⥤ D₁) (H₂ : D₂ᵒᵖ ⥤ D₂ ⥤ D₂)
  (T₁ : D₁ × D₁ ⥤ D₁) (T₂ : D₂ × D₂ ⥤ D₂)
  (e₁ : ∀ A B C : D₁, (A ⟶ (H₁.obj (op B)).obj C) ≃ (T₁.obj (A, B) ⟶ C))
  (e₂ : ∀ A B C : D₂, (A ⟶ (H₂.obj (op B)).obj C) ≃ (T₂.obj (A, B) ⟶ C))
  (m : T₁ ⋙ P ≅ P.prod P ⋙ T₂)

/-- The evaluation `hom(A, B) ⊗ A ⟶ B` of an internal hom carrying a tensor–hom bijection: the
transpose of the identity of `hom(A, B)`. -/
def evaluation (A B : D₁) : T₁.obj ((H₁.obj (op A)).obj B, A) ⟶ B :=
  e₁ ((H₁.obj (op A)).obj B) A B (𝟙 _)

/-- The morphism `P H(A, B) ⊗ P A ⟶ P B` given by the comparison of `P` with tensor products and the
evaluation. -/
def homComparisonDatum (A B : D₁) :
    T₂.obj (P.obj ((H₁.obj (op A)).obj B), P.obj A) ⟶ P.obj B :=
  m.inv.app ((H₁.obj (op A)).obj B, A) ≫ P.map (evaluation H₁ T₁ e₁ A B)

/-- The comparison `P(hom(A, B)) ⟶ hom(P A, P B)` of a functor with internal hom: the
transpose, under the tensor–hom bijection in the target, of `homComparisonDatum`. -/
def homComparison (A B : D₁) :
    P.obj ((H₁.obj (op A)).obj B) ⟶ (H₂.obj (op (P.obj A))).obj (P.obj B) :=
  (e₂ (P.obj ((H₁.obj (op A)).obj B)) (P.obj A) (P.obj B)).symm
    (homComparisonDatum P H₁ T₁ T₂ e₁ m A B)

/-- The transpose of the comparison is the transpose datum.  The tensor–hom bijection being a
bijection, this pins the comparison down. -/
theorem homComparison_adjoint (A B : D₁) :
    e₂ (P.obj ((H₁.obj (op A)).obj B)) (P.obj A) (P.obj B)
        (homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m A B) =
      homComparisonDatum P H₁ T₁ T₂ e₁ m A B :=
  (e₂ (P.obj ((H₁.obj (op A)).obj B)) (P.obj A) (P.obj B)).apply_symm_apply _

end Transpose

/-! ### The derived tensor products -/

variable (Z : RingedSpace.{u, u})

/-- The derived tensor product for which the derived pullback is compatible with tensor products. It
is reducible since it only abbreviates `canonicalDerivedTensorProduct`. -/
abbrev pullbackTensorProduct :
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct Z.sheaf :=
  DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Z.sheaf

/-- The derived tensor product for which the derived internal hom is defined. It is reducible since
it only abbreviates this choice. -/
abbrev internalHomTensorProduct :
    DCAG.SheafOfModules.DerivedTensorProduct (DCAG.SheafOfModules.ringedSite Z.sheaf) :=
  DCAG.SheafOfModules.canonicalDerivedTensorProduct (DCAG.SheafOfModules.ringedSite Z.sheaf)

/-- The derived tensor product `pullbackTensorProduct` as a functor on pairs. It is reducible since
it only abbreviates an uncurried bifunctor. -/
abbrev pullbackTensorUncurried :
    DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ⥤
      DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  Functor.uncurry.obj (pullbackTensorProduct Z).tensor

/-- The derived tensor product `internalHomTensorProduct` as a functor on pairs. It is reducible
since it only abbreviates an uncurried bifunctor. -/
abbrev internalHomTensorUncurried :
    DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ⥤
      DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  Functor.uncurry.obj (internalHomTensorProduct Z).tensor

/-- For K-flat complexes `A` and `B`, the isomorphism of the two derived tensor products. Both are
`Tot(A ⊗ B)`. -/
def tensorBridgeModel
    (A B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hA : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z A)
    (hB : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z B) :
    (pullbackTensorUncurried Z).obj (DerivedCategory.Q.obj A, DerivedCategory.Q.obj B) ≅
      (internalHomTensorUncurried Z).obj
        (DerivedCategory.Q.obj A, DerivedCategory.Q.obj B) :=
  (pullbackTensorProduct Z).comparison A B hA hB ≪≫
    ((internalHomTensorProduct Z).comparison A B hA hB).symm

/-- The comparison on K-flat representatives is natural in cochain maps between them. -/
theorem tensorBridgeModel_naturality
    {A A' B B' : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (a : A ⟶ A') (b : B ⟶ B')
    (hA : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z A)
    (hA' : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z A')
    (hB : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z B)
    (hB' : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z B') :
    (pullbackTensorUncurried Z).map (DerivedCategory.Q.map a ×ₘ DerivedCategory.Q.map b) ≫
        (tensorBridgeModel Z A' B' hA' hB').hom =
      (tensorBridgeModel Z A B hA hB).hom ≫
        (internalHomTensorUncurried Z).map
          (DerivedCategory.Q.map a ×ₘ DerivedCategory.Q.map b) := by
  have hl := (pullbackTensorProduct Z).comparison_naturality a b hA hA' hB hB'
  have hr := (internalHomTensorProduct Z).comparison_naturality a b hA hA' hB hB'
  rw [← Category.assoc] at hl hr
  exact conjugate_comparison _ _ _ _ _ _ _ hl hr

/-- The isomorphism of the two derived tensor products, natural in the pair of K-flat objects of the
homotopy category. -/
def tensorBridgeModels :
    kFlatQPair (Y := Z) ⋙ pullbackTensorUncurried Z ≅
      kFlatQPair (Y := Z) ⋙ internalHomTensorUncurried Z :=
  NatIso.ofComponents
    (fun M ↦ (pullbackTensorUncurried Z).mapIso (kFlatQPairIso M) ≪≫
      tensorBridgeModel Z M.1.obj.as M.2.obj.as M.1.property M.2.property ≪≫
        ((internalHomTensorUncurried Z).mapIso (kFlatQPairIso M)).symm)
    (fun {M N} g ↦ by
      refine DCAG.Cohomology.DerivedPullbackTensor.naturality_transport _ _
        (kFlatQPairIso M) (kFlatQPairIso N)
        (tensorBridgeModel Z M.1.obj.as M.2.obj.as M.1.property M.2.property)
        (tensorBridgeModel Z N.1.obj.as N.2.obj.as N.1.property N.2.property)
        ((kFlatQPair (Y := Z)).map g) _ (kFlatQPairIso_naturality g) ?_
      exact tensorBridgeModel_naturality Z g.1.hom.out g.2.hom.out
        M.1.property N.1.property M.2.property N.2.property)

attribute [local instance] kFlatQPair_isLocalization

/-- The isomorphism of the two derived tensor products on `D(O_Z) × D(O_Z)`. -/
def tensorBridge : pullbackTensorUncurried Z ≅ internalHomTensorUncurried Z :=
  Localization.liftNatIso (kFlatQPair (Y := Z)) (kFlatQuasiIsoPair (Y := Z)) _ _ _ _
    (tensorBridgeModels Z)

/-- The bijection `Hom(A, RSheafHom(B, C)) ≃ Hom(A ⊗^L B, C)` in `D(O_Z)`, with the tensor product
as a functor on pairs.  An abbreviation of `derivedCurryHomEquiv`, so that its lemmas apply. -/
abbrev tensorHomEquiv
    (A B C : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)) :
    (A ⟶ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).obj C) ≃
      ((internalHomTensorUncurried Z).obj (A, B) ⟶ C) :=
  (RingedSite.derivedCurryHomEquiv (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C).toEquiv

/-! ### The derived pullback and tensor products -/

variable {X Y : RingedSpace.{u, u}} (h : X ⟶ Y)

/-- The derived pullback `Lh^* : D(O_Y) ⥤ D(O_X)`. It is reducible since it only abbreviates
`derivedPullback`. -/
abbrev derivedPullbackFunctor :
    DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ⥤
      DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback h

/-- The isomorphism `Lh^*(K ⊗^L L) ≅ Lh^* K ⊗^L Lh^* L`, for the derived tensor product
`internalHomTensorProduct`. -/
def pullbackTensorIso :
    internalHomTensorUncurried Y ⋙
        derivedPullbackFunctor h ≅
      (derivedPullbackFunctor h).prod
          (derivedPullbackFunctor h) ⋙
        internalHomTensorUncurried X :=
  Functor.isoWhiskerRight (tensorBridge Y).symm
      (derivedPullbackFunctor h) ≪≫
    derivedPullbackTensorIso h ≪≫
      Functor.isoWhiskerLeft
        ((derivedPullbackFunctor h).prod
          (derivedPullbackFunctor h))
        (tensorBridge X)

/-! ### The canonical morphism -/

variable (K L : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y))

/-- Let `h : X ⟶ Y` be a morphism of ringed spaces. For `K` and `M` in `D(O_Y)`, this is the
canonical morphism `Lh^* RSheafHom(K, M) ⟶ RSheafHom(Lh^* K, Lh^* M)`. See [Stacks, Tag 08I3]. -/
@[stacks 08I3]
def derivedPullbackSheafHomMap :
    (derivedPullbackFunctor h).obj
        (((DCAG.SheafOfModules.derivedSheafHom Y.sheaf).obj (op K)).obj L) ⟶
      ((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj
          (op ((derivedPullbackFunctor h).obj K))).obj
        ((derivedPullbackFunctor h).obj L) :=
  Transpose.homComparison
    (derivedPullbackFunctor h)
    (DCAG.SheafOfModules.derivedSheafHom Y.sheaf)
    (DCAG.SheafOfModules.derivedSheafHom X.sheaf) (internalHomTensorUncurried Y)
    (internalHomTensorUncurried X)
    (tensorHomEquiv Y) (tensorHomEquiv X) (pullbackTensorIso h) K L

end

end DCAG.Cohomology.DerivedInternalHomPullback

end

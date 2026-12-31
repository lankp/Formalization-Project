/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackAssociativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.InverseImageTrilinear
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackLeftUnitality
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackRightUnitality
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.ModulesOnSites.Sheaf.TrilinearTensorSheaf
import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorNaturality
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
import Preliminaries.ModulesOnSites.Sheaf.BilinearValueFormulas
import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# Pullback along a morphism of ringed topoi respects the associators

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry CategoryTheory.Sheaf
open scoped TensorProduct
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' v u v' u'

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf

namespace DCAG.SheafOfModules.RingedToposPullback

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

/-! ### Steps 1 to 3 of the three-variable chain -/

open DCAG.SheafOfModules in
/-- Morphisms from `f^*((F ⊗ G) ⊗ H)` are trilinear pairings of the inverse images. -/
def assocTrilinearEquiv (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O)) :
    (f.pullbackModules.obj ((F ⊗ G) ⊗ H) ⟶ N) ≃
      { q : (Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) ⨯
            Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj G)) ⨯
          Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj H) ⟶
            Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
              ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) //
        IsTrilinearPairing (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O)) q } :=
  ((pullbackAdjPushforwardModules f).homEquiv ((F ⊗ G) ⊗ H) N).trans
    ((trilinearEquivTensorSheafHom (hA := (Tensor.ringSheaf Y.O).property)
        (F := F) (G := G) (H := H) (N := (pushforwardModules f).obj N)).symm.trans
      (inverseImageTrilinearEquiv f.toToposHom (Tensor.ringSheaf Y.O) F G H
        ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj N)).symm)

open DCAG.SheafOfModules in
/-- The adjoint of `f^*(α) ≫ u` is `α` followed by the adjoint of `u`. -/
theorem assoc_pullbackMap_comp (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (u : f.pullbackModules.obj (F ⊗ (G ⊗ H)) ⟶ N) :
    (pullbackAdjPushforwardModules f).homEquiv ((F ⊗ G) ⊗ H) N
        (f.pullbackModules.map (α_ F G H).hom ≫ u) =
      (α_ F G H).hom ≫
        (pullbackAdjPushforwardModules f).homEquiv (F ⊗ (G ⊗ H)) N u :=
  (pullbackAdjPushforwardModules f).homEquiv_naturality_left (α_ F G H).hom u

/-! ### The coherence from one identity of triple pairings -/

open DCAG.SheafOfModules in
/-- The associativity follows from an equality of trilinear pairings over `f⁻¹ O_D`. -/
theorem associativity_of_residual (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (h : assocTrilinearEquiv f F G H
          (f.pullbackModules.obj F ⊗
            (f.pullbackModules.obj G ⊗ f.pullbackModules.obj H))
          (f.pullbackModules.map (α_ F G H).hom ≫ pullbackTensorComparison f F (G ⊗ H) ≫
            (f.pullbackModules.obj F ◁ pullbackTensorComparison f G H)) =
        assocTrilinearEquiv f F G H
          (f.pullbackModules.obj F ⊗
            (f.pullbackModules.obj G ⊗ f.pullbackModules.obj H))
          (pullbackTensorComparison f (F ⊗ G) H ≫
            (pullbackTensorComparison f F G ▷ f.pullbackModules.obj H) ≫
              (α_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)
                (f.pullbackModules.obj H)).hom)) :
    f.pullbackModules.map (α_ F G H).hom ≫ pullbackTensorComparison f F (G ⊗ H) ≫
        (f.pullbackModules.obj F ◁ pullbackTensorComparison f G H) =
      pullbackTensorComparison f (F ⊗ G) H ≫
        (pullbackTensorComparison f F G ▷ f.pullbackModules.obj H) ≫
          (α_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)
            (f.pullbackModules.obj H)).hom :=
  (assocTrilinearEquiv f F G H
    (f.pullbackModules.obj F ⊗
      (f.pullbackModules.obj G ⊗ f.pullbackModules.obj H))).injective h

/-! ### The canonical pairings into a tensor product sheaf -/

section Canonical

open DCAG.SheafOfModules DCAG.PresheafOfModules.ChangeOfRings

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A : Cᵒᵖ ⥤ CommRingCat.{w}} (hA : Presheaf.IsSheaf J (ringPresheaf A))
  (F G H : _root_.SheafOfModules.{w} (commRingSheaf J A hA))

/-- The pairing `(a, b) ↦ a ⊗ b`. -/
def canonicalPairing :
    Sheaf.moduleSheaf (commRingSheaf J A hA) F ⨯ Sheaf.moduleSheaf (commRingSheaf J A hA) G ⟶
      Sheaf.moduleSheaf (commRingSheaf J A hA)
        (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
            F).obj G) :=
  ((bilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G)
    (N := ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
        F).obj G)).symm (𝟙 _)).1

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- `canonicalPairing` takes `(a, b)` to `a ⊗ b`. -/
theorem pairingApp_canonicalPairing (U : Cᵒᵖ) (a : F.val.obj U) (b : G.val.obj U) :
    pairingApp (commRingSheaf J A hA) (canonicalPairing hA F G) U a b =
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
            (F.val ⊗ G.val)).app U
        (a ⊗ₜ[(A ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) :=
  pairingApp_bilinearEquivTensorSheafHom_symm (hA := hA)
    (𝟙 (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
        F).obj G)) U a b

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] [J.HasSheafCompose (forget RingCat)]
  [J.HasSheafCompose (forget AddCommGrpCat)] in
/-- The isomorphism of the two sheafifications respects the units. -/
private lemma sheafificationIso_hom_app_val_app_unit (R : Sheaf J CommRingCat.{w})
    (M : _root_.PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) (U : Cᵒᵖ)
    (x : M.obj U) :
    ((DCAG.SheafOfModules.Tensor.sheafificationIso R).hom.app M).val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).unit.app M).app U x) =
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).unit.app M).app U x :=
  (PresheafOfModules.hom_congr_apply
      (DCAG.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app R M) U x).trans
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply R M U x).symm

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] [J.HasSheafCompose (forget RingCat)]
  [J.HasSheafCompose (forget AddCommGrpCat)] in
/-- `sheafifyDoubleTensorIso` takes `(a ⊗ b) ⊗ c` to `(a ⊗ b) ⊗ c`. -/
theorem sheafifyDoubleTensorIso_hom_val_app_unit_tmul (U : Cᵒᵖ)
    (a : F.val.obj U) (b : G.val.obj U) (c : H.val.obj U) :
    (sheafifyDoubleTensorIso (hA := hA) (F := F) (G := G) (H := H)).hom.val.app U
        (((PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A hA) (𝟙 _)).unit.app ((F.val ⊗ G.val) ⊗ H.val)).app U
          ((a ⊗ₜ[(A ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) ⊗ₜ c)) =
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
            ((((DCAG.SheafOfModules.Tensor.sheafTensor
                ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
                  F).obj G).val ⊗ H.val)).app U
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
            ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
              (F.val ⊗ G.val)).app U
          (a ⊗ₜ[(A ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) ⊗ₜ c) :=
  (congrArg (fun z ↦ ((DCAG.SheafOfModules.Tensor.sheafificationIso
        ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).hom.app
          ((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
              F).obj G).val ⊗ H.val)).val.app U z)
      (sheafificationUnit_naturality_app (A₂ := A) hA
        ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
            (F.val ⊗ G.val) ▷ H.val) U _)).trans
    (sheafificationIso_hom_app_val_app_unit _ _ U _)

variable (N : _root_.SheafOfModules.{w} (commRingSheaf J A hA))

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] [J.HasSheafCompose (forget RingCat)]
  [J.HasSheafCompose (forget AddCommGrpCat)] in
/-- `doubleTensorSheafHomEquivPresheafTensorHom` as a composition. -/
theorem doubleTensorSheafHomEquivPresheafTensorHom_eq
    (t : ((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
          (((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
              F).obj G)).obj H ⟶ N) :
    doubleTensorSheafHomEquivPresheafTensorHom (hA := hA) t =
      (PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A hA) (𝟙 _)).unit.app ((F.val ⊗ G.val) ⊗ H.val) ≫
        ((sheafifyDoubleTensorIso (hA := hA) (F := F) (G := G) (H := H)).hom ≫ t).val :=
  (congrArg ((PresheafOfModules.sheafificationAdjunction
          (R := commRingSheaf J A hA) (𝟙 _)).homEquiv ((F.val ⊗ G.val) ⊗ H.val) N)
      (congrArg (fun z ↦ (sheafifyDoubleTensorIso (hA := hA)
          (F := F) (G := G) (H := H)).hom ≫ z) (Category.comp_id t))).trans
    ((PresheafOfModules.sheafificationAdjunction
      (R := commRingSheaf J A hA) (𝟙 _)).homEquiv_unit _ _ _)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The trilinear pairing of `t` takes `(a, b, c)` to `t((a ⊗ b) ⊗ c)`. -/
theorem pairingApp₃_trilinearEquivTensorSheafHom_symm
    (t : ((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
          (((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
              F).obj G)).obj H ⟶ N) (U : Cᵒᵖ)
    (a : F.val.obj U) (b : G.val.obj U) (c : H.val.obj U) :
    pairingApp₃ (commRingSheaf J A hA)
        ((trilinearEquivTensorSheafHom (hA := hA)
          (F := F) (G := G) (H := H) (N := N)).symm t).1 U a b c =
      t.val.app U
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
            ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
              ((((DCAG.SheafOfModules.Tensor.sheafTensor
                  ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A
                    (forget₂ CommRingCat RingCat) hA⟩).obj F).obj G).val ⊗ H.val)).app U
          (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
              ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
                (F.val ⊗ G.val)).app U
            (a ⊗ₜ[(A ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b) ⊗ₜ c)) :=
  (pairingApp₃_pairingOfTensorHom₃
        (doubleTensorSheafHomEquivPresheafTensorHom (hA := hA) t) U a b c).trans
    ((PresheafOfModules.hom_congr_apply
        (doubleTensorSheafHomEquivPresheafTensorHom_eq hA F G H N t) U _).trans
      (congrArg (fun z ↦ t.val.app U z)
        (sheafifyDoubleTensorIso_hom_val_app_unit_tmul hA F G H U a b c)))

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] [J.HasSheafCompose (forget RingCat)] in
/-- The pairing `(a, b, c) ↦ q(p(a, b), c)` on sections. -/
theorem pairingApp₃_prodMap_comp {R : Sheaf J RingCat.{w}}
    {P Q S T M : _root_.SheafOfModules.{w} R}
    (p : Sheaf.moduleSheaf R P ⨯ Sheaf.moduleSheaf R Q ⟶ Sheaf.moduleSheaf R S)
    (q : Sheaf.moduleSheaf R S ⨯ Sheaf.moduleSheaf R T ⟶ Sheaf.moduleSheaf R M) (U : Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor J U).obj (Sheaf.moduleSheaf R P))
    (b : (Sheaf.sectionsFunctor J U).obj (Sheaf.moduleSheaf R Q))
    (c : (Sheaf.sectionsFunctor J U).obj (Sheaf.moduleSheaf R T)) :
    pairingApp₃ R (prod.map p (𝟙 (Sheaf.moduleSheaf R T)) ≫ q) U a b c =
      pairingApp R q U (pairingApp R p U a b) c := by
  simp only [pairingApp₃, pairingApp, Functor.map_comp_apply, Functor.map_prodMap_apply,
    Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk, CategoryTheory.Functor.map_id,
    types_id_apply]

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] [J.HasSheafCompose (forget RingCat)] in
/-- The pairing `(a, b, c) ↦ q(a, p(b, c))` on sections. -/
theorem pairingApp₃_lift_comp {R : Sheaf J RingCat.{w}}
    {P Q S T M : _root_.SheafOfModules.{w} R}
    (p : Sheaf.moduleSheaf R Q ⨯ Sheaf.moduleSheaf R T ⟶ Sheaf.moduleSheaf R S)
    (q : Sheaf.moduleSheaf R P ⨯ Sheaf.moduleSheaf R S ⟶ Sheaf.moduleSheaf R M) (U : Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor J U).obj (Sheaf.moduleSheaf R P))
    (b : (Sheaf.sectionsFunctor J U).obj (Sheaf.moduleSheaf R Q))
    (c : (Sheaf.sectionsFunctor J U).obj (Sheaf.moduleSheaf R T)) :
    pairingApp₃ R (prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ p) ≫ q) U a b c =
      pairingApp R q U a (pairingApp R p U b c) := by
  simp only [pairingApp₃, pairingApp, Functor.map_comp_apply, Functor.map_lift_apply,
    Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk]

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The trilinear pairing of the morphism of a pairing `w` of `F ⊗ G` and `H` is `w(a ⊗ b, c)`. -/
theorem trilinearEquivTensorSheafHom_symm_bilinearEquivTensorSheafHom
    (w : { q : Sheaf.moduleSheaf (commRingSheaf J A hA)
          (((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
              F).obj G) ⨯
        Sheaf.moduleSheaf (commRingSheaf J A hA) H ⟶
          Sheaf.moduleSheaf (commRingSheaf J A hA) N //
      IsBilinearPairing (commRingSheaf J A hA) q }) :
    ((trilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (H := H) (N := N)).symm
        (bilinearEquivTensorSheafHom (hA := hA) w)).1 =
      prod.map (canonicalPairing hA F G) (𝟙 (Sheaf.moduleSheaf (commRingSheaf J A hA) H)) ≫
        w.1 :=
  pairing₃_ext (commRingSheaf J A hA) fun U a b c ↦
    (pairingApp₃_trilinearEquivTensorSheafHom_symm hA F G H N
          (bilinearEquivTensorSheafHom (hA := hA) w) U a b c).trans
      ((bilinearEquivTensorSheafHom_val_app_unit_tmul (hA := hA) w U _ c).trans
        ((congrArg (fun z ↦ pairingApp (commRingSheaf J A hA) w.1 U z c)
            (pairingApp_canonicalPairing hA F G U a b)).symm.trans
          (pairingApp₃_prodMap_comp (canonicalPairing hA F G) w.1 U a b c).symm))

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The trilinear pairing of the associator followed by the morphism of a pairing `w` of `F` and `G
⊗ H` is `w(a, b ⊗ c)`. -/
theorem trilinearEquivTensorSheafHom_symm_associator_comp
    (w : { q : Sheaf.moduleSheaf (commRingSheaf J A hA) F ⨯
          Sheaf.moduleSheaf (commRingSheaf J A hA)
            (((DCAG.SheafOfModules.Tensor.sheafTensor
              ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj
                G).obj H) ⟶
          Sheaf.moduleSheaf (commRingSheaf J A hA) N //
      IsBilinearPairing (commRingSheaf J A hA) q }) :
    ((trilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (H := H) (N := N)).symm
        ((tensorSheafAssociator A hA F G H).hom ≫
          bilinearEquivTensorSheafHom (hA := hA) w)).1 =
      prod.lift (prod.fst ≫ prod.fst)
          (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ canonicalPairing hA G H) ≫ w.1 :=
  pairing₃_ext (commRingSheaf J A hA) fun U a b c ↦
    (pairingApp₃_trilinearEquivTensorSheafHom_symm hA F G H N
          ((tensorSheafAssociator A hA F G H).hom ≫
            bilinearEquivTensorSheafHom (hA := hA) w) U a b c).trans
      ((SheafOfModules.comp_val_app_apply (tensorSheafAssociator A hA F G H).hom
            (bilinearEquivTensorSheafHom (hA := hA) w) U _).trans
        ((congrArg (fun z ↦ (bilinearEquivTensorSheafHom (hA := hA) w).val.app U z)
              (tensorSheafAssociator_hom_val_app_tmul A hA F G H U a b c)).trans
          ((bilinearEquivTensorSheafHom_val_app_unit_tmul (hA := hA) w U a _).trans
            ((congrArg (fun z ↦ pairingApp (commRingSheaf J A hA) w.1 U a z)
                (pairingApp_canonicalPairing hA G H U b c)).symm.trans
              (pairingApp₃_lift_comp (canonicalPairing hA G H) w.1 U a b c).symm))))

end Canonical

/-! ### The binary chain at the two splittings, and the coherence -/

section Coherence

open DCAG.SheafOfModules DCAG.PresheafOfModules.ChangeOfRings

/-- The pairing of `f⁻¹ F` and `f⁻¹ G` of a morphism from `f^* F ⊗ f^* G`. -/
def invChainPairing (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (k : f.pullbackModules.obj F ⊗ f.pullbackModules.obj G ⟶ N) :=
  (pullbackTensorStep4 f F G N).symm ((pullbackTensorStep5 f F G N).symm
    ((pullbackTensorStep6 f F G N).symm k))

omit [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- `invChainPairing f F G N k` takes `(a, b)` to `k((1 ⊗ a) ⊗ (1 ⊗ b))`. -/
theorem pairingApp_invChainPairing (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (k : f.pullbackModules.obj F ⊗ f.pullbackModules.obj G ⟶ N) (U : X.Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)))
    (b : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj G))) :
    pairingApp (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
        (invChainPairing f F G N k).1 U a b =
      k.val.app U
        (((Tensor.sheafificationForgetAdjunction X.O).unit.app
            ((f.pullbackModules.obj F).val ⊗ (f.pullbackModules.obj G).val)).app U
          (((structureAdjunction f).unit.app
                ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)).val.app U a ⊗ₜ
            ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj G)).val.app U b)) :=
  (pairingApp_bilinearEquivTensorSheafHom_symm
        (hA := isSheaf_inverseImageStructureCommRing f) _ U a b).trans
    ((congrArg (fun m : inverseImageTensorSheaf f
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj G) ⟶
          (_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).obj N ↦ m.val.app U _)
          ((structureAdjunction f).homEquiv_unit _ _ _)).trans
      (congrArg (fun z ↦ k.val.app U z)
        (extendScalarsTensorIso_hom_val_app_unit_tmul (fSharpCommRing f)
          (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O)).property
          (Tensor.ringSheaf X.O).property
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj G) U a b)))

open DCAG.SheafOfModules in
/-- The adjoint of `pullbackTensorComparison` followed by `k`. -/
theorem homEquiv_comparison_comp (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (k : f.pullbackModules.obj F ⊗ f.pullbackModules.obj G ⟶ N) :
    pullbackTensorStep1 f F G N (pullbackTensorComparison f F G ≫ k) =
      (pullbackTensorStep2 f F G N).symm
        ((pullbackTensorStep3 f F G N).symm (invChainPairing f F G N k)) :=
  (congrArg (pullbackTensorStep1 f F G N)
      (DCAG.Sheaves.DerivedPullback.pullbackTensorComparisonHom_comp f F G k)).trans
    ((pullbackTensorStep1 f F G N).apply_symm_apply _)

/-- The pairing of `f⁻¹ F` and `f⁻¹ G` with values in `f⁻¹(F ⊗ G)`. -/
def invImageCanonicalPairing (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) ⨯
        Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj G) ⟶
      Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
        ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (F ⊗ G)) :=
  (PreservesLimitPair.iso f.toToposHom.inverseImage
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)).inv ≫
    f.toToposHom.inverseImage.map (canonicalPairing (Tensor.ringSheaf Y.O).property F G)

omit [X.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- `invImageCanonicalPairing` is the inverse image of `canonicalPairing`. -/
theorem prodComparison_comp_invImageCanonicalPairing
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    prodComparison f.toToposHom.inverseImage (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G) ≫
        invImageCanonicalPairing f F G =
      f.toToposHom.inverseImage.map (canonicalPairing (Tensor.ringSheaf Y.O).property F G) :=
  (congrArg (fun z ↦ z ≫ (PreservesLimitPair.iso f.toToposHom.inverseImage
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)).inv ≫
        f.toToposHom.inverseImage.map (canonicalPairing (Tensor.ringSheaf Y.O).property F G))
      (PreservesLimitPair.iso_hom f.toToposHom.inverseImage
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)).symm).trans
    (Iso.hom_inv_id_assoc _ _)

/-- The adjoint of the adjoint of `y` is `y`. -/
private alias adjUnitCounitCancel := adj_unit_counit_cancel

open DCAG.SheafOfModules in
/-- The pairing of the unit `F ⊗ G ⟶ f_* f^*(F ⊗ G)`. -/
private theorem pullbackTensorStep2_unit
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    (pullbackTensorStep2 f F G (f.pullbackModules.obj (F ⊗ G))
        ((pullbackAdjPushforwardModules f).unit.app (F ⊗ G))).1 =
      canonicalPairing (Tensor.ringSheaf Y.O).property F G ≫
        (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
          ((pullbackAdjPushforwardModules f).unit.app (F ⊗ G)) :=
  congrArg Subtype.val
    ((congrArg (fun z ↦ pullbackTensorStep2 f F G (f.pullbackModules.obj (F ⊗ G)) z)
        (Category.id_comp ((pullbackAdjPushforwardModules f).unit.app (F ⊗ G))).symm).trans
      (bilinearEquivTensorSheafHom_symm_naturality (hA := (Tensor.ringSheaf Y.O).property)
        (𝟙 _) ((pullbackAdjPushforwardModules f).unit.app (F ⊗ G))))

open DCAG.SheafOfModules in
/-- The unit of the adjunction of `f`, followed by the direct image of `v`, on the underlying
sheaves. -/
private theorem moduleSheafFunctor_map_pullbackUnit_comp_map
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    {N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O)} (v : f.pullbackModules.obj (F ⊗ G) ⟶ N) :
    (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
          ((pullbackAdjPushforwardModules f).unit.app (F ⊗ G)) ≫
        (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
          ((pushforwardModules f).map v) =
      f.toToposHom.adj.unit.app (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) (F ⊗ G)) ≫
        f.toToposHom.pushforward.map
          ((Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app
                ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (F ⊗ G)) ≫
              (_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).map v)) :=
  ((congrArg₂ (fun p q ↦ p ≫ q) (moduleSheafFunctor_map_pullbackUnit f (F ⊗ G))
          (moduleSheafFunctor_map_directImageModules_map f.toToposHom (Tensor.ringSheaf Y.O)
            ((_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).map v))).trans
      (Category.assoc _ _ _)).trans
    (congrArg (fun z ↦ f.toToposHom.adj.unit.app
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) (F ⊗ G)) ≫ z)
      ((f.toToposHom.pushforward.map_comp _ _).symm.trans
        (congrArg f.toToposHom.pushforward.map
          ((Sheaf.moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map_comp _ _).symm)))

open DCAG.SheafOfModules in
/-- The pairing of a morphism `v` from `f^*(F ⊗ G)` is `invImageCanonicalPairing` followed by `v`.
-/
theorem toPairing_eq (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (v : f.pullbackModules.obj (F ⊗ G) ⟶ N) :
    (pullbackTensorStep3 f F G N (pullbackTensorStep2 f F G N
        (pullbackTensorStep1 f F G N v))).1 =
      invImageCanonicalPairing f F G ≫
        (Sheaf.moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
          ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (F ⊗ G)) ≫
            (_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).map v) := by
  refine Eq.trans (congrArg (fun z ↦ (pullbackTensorStep3 f F G N
      (pullbackTensorStep2 f F G N z)).1)
    ((pullbackAdjPushforwardModules f).homEquiv_unit (F ⊗ G) N v)) ?_
  refine Eq.trans (congrArg (fun p ↦ (pullbackTensorStep3 f F G N p).1)
    (pullbackTensorStep2_naturality f F G
      ((pullbackAdjPushforwardModules f).unit.app (F ⊗ G)) v)) ?_
  refine Eq.trans (inverseImageBilinearEquiv_symm_apply_coe_eq_comp_counit f.toToposHom
    (Tensor.ringSheaf Y.O) F G
    ((_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) _) ?_
  refine Eq.trans (congrArg (fun m ↦ (PreservesLimitPair.iso f.toToposHom.inverseImage
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)).inv ≫
      f.toToposHom.inverseImage.map m ≫ f.toToposHom.adj.counit.app _)
    (((congrArg (fun z ↦ z ≫ (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
              ((pushforwardModules f).map v)) (pullbackTensorStep2_unit f F G)).trans
        (Category.assoc _ _ _)).trans
      (congrArg (fun z ↦ canonicalPairing (Tensor.ringSheaf Y.O).property F G ≫ z)
        (moduleSheafFunctor_map_pullbackUnit_comp_map f F G v)))) ?_
  refine Eq.trans (congrArg (fun z ↦ (PreservesLimitPair.iso f.toToposHom.inverseImage
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)).inv ≫ z ≫
      f.toToposHom.adj.counit.app _)
    (f.toToposHom.inverseImage.map_comp _ _)) ?_
  exact (reassoc₄ _ _ _ _).trans
    (congrArg (fun z ↦ invImageCanonicalPairing f F G ≫ z)
      (adjUnitCounitCancel f.toToposHom.adj _))

omit [X.J.HasSheafCompose (forget₂ CommRingCat RingCat)] [X.J.HasSheafCompose (forget RingCat)]
  [X.J.HasSheafCompose (forget AddCommGrpCat)] [HasWeakSheafify X.J AddCommGrpCat]
  [X.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The identity on sections. -/
private lemma idValAppApply {R : Sheaf X.J RingCat.{w}} (M : _root_.SheafOfModules.{w} R)
    (U : X.Cᵒᵖ) (x : M.val.obj U) : (𝟙 M : M ⟶ M).val.app U x = x :=
  rfl

open DCAG.SheafOfModules in
/-- `pullbackTensorComparison` takes `1 ⊗ (a ⊗ b)` to `(1 ⊗ a) ⊗ (1 ⊗ b)`. -/
theorem comparison_val_app_unit_canonicalPairing
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) (U : X.Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)))
    (b : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj G))) :
    (pullbackTensorComparison f F G).val.app U
        (((structureAdjunction f).unit.app
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (F ⊗ G))).val.app U
          (pairingApp (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            (invImageCanonicalPairing f F G) U a b)) =
      ((Tensor.sheafificationForgetAdjunction X.O).unit.app
          ((f.pullbackModules.obj F).val ⊗ (f.pullbackModules.obj G).val)).app U
        (((structureAdjunction f).unit.app
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)).val.app U a ⊗ₜ
          ((structureAdjunction f).unit.app
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj G)).val.app U b) := by
  have hchain := congrArg Subtype.val
    ((congrArg (pullbackTensorStep3 f F G
          (f.pullbackModules.obj F ⊗ f.pullbackModules.obj G))
        ((congrArg (pullbackTensorStep2 f F G
              (f.pullbackModules.obj F ⊗ f.pullbackModules.obj G))
            (((congrArg (pullbackTensorStep1 f F G
                  (f.pullbackModules.obj F ⊗ f.pullbackModules.obj G))
                (Category.comp_id (pullbackTensorComparison f F G)).symm).trans
              (homEquiv_comparison_comp f F G
                (f.pullbackModules.obj F ⊗ f.pullbackModules.obj G) (𝟙 _))))).trans
          ((pullbackTensorStep2 f F G
            (f.pullbackModules.obj F ⊗ f.pullbackModules.obj G)).apply_symm_apply _))).trans
      ((pullbackTensorStep3 f F G
        (f.pullbackModules.obj F ⊗ f.pullbackModules.obj G)).apply_symm_apply _))
  refine Eq.trans ?_ (Eq.trans (congrArg (fun p ↦
      pairingApp (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O)) p U a b) hchain)
    ((pairingApp_invChainPairing f F G
        (f.pullbackModules.obj F ⊗ f.pullbackModules.obj G) (𝟙 _) U a b).trans
      (idValAppApply (f.pullbackModules.obj F ⊗ f.pullbackModules.obj G) U _)))
  refine Eq.trans ?_ (congrArg (fun p ↦
      pairingApp (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O)) p U a b)
    (toPairing_eq f F G (f.pullbackModules.obj F ⊗ f.pullbackModules.obj G)
      (pullbackTensorComparison f F G)).symm)
  exact (SheafOfModules.comp_val_app_apply ((structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (F ⊗ G)))
        ((_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).map
          (pullbackTensorComparison f F G)) U _).symm.trans
    (pairingApp_comp (invImageCanonicalPairing f F G)
      ((structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj (F ⊗ G)) ≫
        (_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).map
          (pullbackTensorComparison f F G)) U a b).symm

/-! ### The two sides of the coherence after the Yoneda step -/

/-- A functor that preserves products respects an operation on the last two of three factors. -/
theorem prodComparison₃_comp_liftFstLift {E : Type u} [Category.{v} E] {E' : Type u'}
    [Category.{v'} E'] [HasFiniteProducts E] [HasFiniteProducts E'] {Φ : E' ⥤ E}
    [PreservesFiniteProducts Φ] {P Q S S' : E'} (opO : Q ⨯ S ⟶ S')
    (opΦ : Φ.obj Q ⨯ Φ.obj S ⟶ Φ.obj S')
    (hop : prodComparison Φ Q S ≫ opΦ = Φ.map opO) :
    prodComparison₃ Φ P Q S ≫ prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ opΦ) =
      Φ.map (prod.lift (prod.fst ≫ prod.fst)
          (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ opO)) ≫
        prodComparison Φ P S' := by
  refine prod.hom_ext ?_ ?_
  · simp [prodComparison₃, ← Functor.map_comp]
  · rw [Category.assoc, prod.lift_snd, Category.assoc, prodComparison_snd,
      ← Functor.map_comp, prod.lift_snd, ← Category.assoc,
      prodComparison₃_comp_liftFstSnd, Category.assoc, hop, ← Functor.map_comp]

open DCAG.SheafOfModules in
/-- The trilinear pairing of `u` as a composition. -/
theorem assocTrilinearEquiv_apply_coe (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (u : f.pullbackModules.obj ((F ⊗ G) ⊗ H) ⟶ N) :
    (assocTrilinearEquiv f F G H N u).1 =
      inv (prodComparison₃ f.toToposHom.inverseImage
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) H)) ≫
        f.toToposHom.inverseImage.map
            ((trilinearEquivTensorSheafHom (hA := (Tensor.ringSheaf Y.O).property)
              (F := F) (G := G) (H := H) (N := (pushforwardModules f).obj N)).symm
                (pullbackTensorStep1 f (F ⊗ G) H N u)).1 ≫
          f.toToposHom.adj.counit.app
            (Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
              ((_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).obj N)) :=
  congrArg (fun m ↦ inv (prodComparison₃ f.toToposHom.inverseImage
      (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
      (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)
      (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) H)) ≫ m)
    (f.toToposHom.adj.homEquiv_counit _ _ _)

/-- The unit cancels against the counit, after an isomorphism. -/
private theorem inv_comp_map_unit_comp_counit {E : Type*} [Category E] {D : Type*} [Category D]
    {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R) {A B : D} {A' B' M : E} (c : L.obj A ⟶ A') [IsIso c]
    (m : A ⟶ B) (pc : L.obj B ⟶ B') (Φ' : A' ⟶ B') (q : B' ⟶ M)
    (h : c ≫ Φ' = L.map m ≫ pc) :
    inv c ≫ L.map (m ≫ adj.unit.app B ≫ R.map (pc ≫ q)) ≫ adj.counit.app M = Φ' ≫ q := by
  rw [Functor.map_comp, Category.assoc, adjUnitCounitCancel, ← reassoc_of% h,
    IsIso.inv_hom_id_assoc]

/-- The trilinear pairing of `u` if its adjoint factors through a pairing. -/
private theorem assocTrilinearEquiv_coe_of_eq_comp
    (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (u : f.pullbackModules.obj ((F ⊗ G) ⊗ H) ⟶ N)
    (P Q : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (m : (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F ⨯ Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G) ⨯
        Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) H ⟶
      Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) P ⨯ Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) Q)
    (q : { q : Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj P) ⨯
          Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj Q) ⟶
          Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) //
        IsBilinearPairing (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O)) q })
    (Φ' : (f.toToposHom.inverseImage.obj (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F) ⨯
          f.toToposHom.inverseImage.obj (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)) ⨯
        f.toToposHom.inverseImage.obj (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) H) ⟶
      f.toToposHom.inverseImage.obj (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) P) ⨯
        f.toToposHom.inverseImage.obj (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) Q))
    (h : prodComparison₃ f.toToposHom.inverseImage
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) H) ≫ Φ' =
        f.toToposHom.inverseImage.map m ≫ prodComparison f.toToposHom.inverseImage
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) P) (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) Q))
    (hz : ((trilinearEquivTensorSheafHom (hA := (Tensor.ringSheaf Y.O).property)
            (F := F) (G := G) (H := H) (N := (pushforwardModules f).obj N)).symm
              (pullbackTensorStep1 f (F ⊗ G) H N u)).1 =
        m ≫ (inverseImageBilinearEquiv f.toToposHom (Tensor.ringSheaf Y.O) P Q
          ((_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) q).1) :
    (assocTrilinearEquiv f F G H N u).1 = Φ' ≫ q.1 :=
  (assocTrilinearEquiv_apply_coe f F G H N u).trans
    ((congrArg (fun z ↦ inv (prodComparison₃ f.toToposHom.inverseImage
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) G)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) H)) ≫
        f.toToposHom.inverseImage.map z ≫ f.toToposHom.adj.counit.app _)
      (hz.trans (congrArg (fun z ↦ m ≫ z)
        (inverseImageBilinearEquiv_apply_coe_eq_unit_comp f.toToposHom (Tensor.ringSheaf Y.O)
          P Q ((_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) q)))).trans
      (inv_comp_map_unit_comp_counit f.toToposHom.adj _ m _ Φ' q.1 h))

open DCAG.SheafOfModules in
/-- The trilinear pairing of the right side of the associativity law. -/
theorem assocTrilinearEquiv_comparison_left_comp
    (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (k : f.pullbackModules.obj (F ⊗ G) ⊗ f.pullbackModules.obj H ⟶ N) :
    (assocTrilinearEquiv f F G H N (pullbackTensorComparison f (F ⊗ G) H ≫ k)).1 =
      prod.map (invImageCanonicalPairing f F G)
          (𝟙 (Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj H))) ≫
        (invChainPairing f (F ⊗ G) H N k).1 :=
  assocTrilinearEquiv_coe_of_eq_comp f F G H N _ (F ⊗ G) H
    (prod.map (canonicalPairing (Tensor.ringSheaf Y.O).property F G)
      (𝟙 (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) H)))
    (invChainPairing f (F ⊗ G) H N k)
    (prod.map (invImageCanonicalPairing f F G)
      (𝟙 (Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
        ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj H))))
    (prodComparison₃_comp_prodMap (canonicalPairing (Tensor.ringSheaf Y.O).property F G)
      (invImageCanonicalPairing f F G) (prodComparison_comp_invImageCanonicalPairing f F G))
    ((congrArg (fun z ↦ ((trilinearEquivTensorSheafHom (hA := (Tensor.ringSheaf Y.O).property)
          (F := F) (G := G) (H := H) (N := (pushforwardModules f).obj N)).symm z).1)
        (homEquiv_comparison_comp f (F ⊗ G) H N k)).trans
      (trilinearEquivTensorSheafHom_symm_bilinearEquivTensorSheafHom
        (Tensor.ringSheaf Y.O).property F G H ((pushforwardModules f).obj N) _))

open DCAG.SheafOfModules in
/-- The trilinear pairing of the left side of the associativity law. -/
theorem assocTrilinearEquiv_pullbackMap_comparison_comp
    (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (k : f.pullbackModules.obj F ⊗ f.pullbackModules.obj (G ⊗ H) ⟶ N) :
    (assocTrilinearEquiv f F G H N (f.pullbackModules.map (α_ F G H).hom ≫
        pullbackTensorComparison f F (G ⊗ H) ≫ k)).1 =
      prod.lift (prod.fst ≫ prod.fst)
          (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ invImageCanonicalPairing f G H) ≫
        (invChainPairing f F (G ⊗ H) N k).1 :=
  assocTrilinearEquiv_coe_of_eq_comp f F G H N _ F (G ⊗ H)
    (prod.lift (prod.fst ≫ prod.fst)
      (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫
        canonicalPairing (Tensor.ringSheaf Y.O).property G H))
    (invChainPairing f F (G ⊗ H) N k)
    (prod.lift (prod.fst ≫ prod.fst)
      (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ invImageCanonicalPairing f G H))
    (prodComparison₃_comp_liftFstLift (canonicalPairing (Tensor.ringSheaf Y.O).property G H)
      (invImageCanonicalPairing f G H) (prodComparison_comp_invImageCanonicalPairing f G H))
    ((congrArg (fun z ↦ ((trilinearEquivTensorSheafHom (hA := (Tensor.ringSheaf Y.O).property)
          (F := F) (G := G) (H := H) (N := (pushforwardModules f).obj N)).symm z).1)
        ((assoc_pullbackMap_comp f F G H N (pullbackTensorComparison f F (G ⊗ H) ≫ k)).trans
          ((congrArg (fun z ↦ (α_ F G H).hom ≫ z)
              (homEquiv_comparison_comp f F (G ⊗ H) N k)).trans
            (congrArg (fun z ↦ z ≫ (pullbackTensorStep2 f F (G ⊗ H) N).symm
                ((pullbackTensorStep3 f F (G ⊗ H) N).symm (invChainPairing f F (G ⊗ H) N k)))
              (congrArg Iso.hom (associator_eq_tensorSheafAssociator Y.O.obj
                (Tensor.ringSheaf Y.O).property F G H)))))).trans
      (trilinearEquivTensorSheafHom_symm_associator_comp (Tensor.ringSheaf Y.O).property F G H
        ((pushforwardModules f).obj N) _))

/-! ### The residual, discharged -/

open DCAG.SheafOfModules in
/-- The two sides take `(a, b, c)` to `(1 ⊗ a) ⊗ ((1 ⊗ b) ⊗ (1 ⊗ c))`. -/
theorem residual_pairing (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    prod.lift (prod.fst ≫ prod.fst)
          (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ invImageCanonicalPairing f G H) ≫
        (invChainPairing f F (G ⊗ H)
          (f.pullbackModules.obj F ⊗
            (f.pullbackModules.obj G ⊗ f.pullbackModules.obj H))
          (f.pullbackModules.obj F ◁ pullbackTensorComparison f G H)).1 =
      prod.map (invImageCanonicalPairing f F G)
          (𝟙 (Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj H))) ≫
        (invChainPairing f (F ⊗ G) H
          (f.pullbackModules.obj F ⊗
            (f.pullbackModules.obj G ⊗ f.pullbackModules.obj H))
          ((pullbackTensorComparison f F G ▷ f.pullbackModules.obj H) ≫
            (α_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)
              (f.pullbackModules.obj H)).hom)).1 := by
  refine pairing₃_ext (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
    fun U a b c ↦ ?_
  refine Eq.trans (pairingApp₃_lift_comp (invImageCanonicalPairing f G H) _ U a b c) ?_
  refine Eq.trans (pairingApp_invChainPairing f F (G ⊗ H) _
    (f.pullbackModules.obj F ◁ pullbackTensorComparison f G H) U a _) ?_
  refine Eq.trans (whiskerLeft_val_app_toSheafify (pullbackTensorComparison f G H) U _ _) ?_
  refine Eq.trans (congrArg (fun z ↦ ((Tensor.sheafificationForgetAdjunction X.O).unit.app
        ((f.pullbackModules.obj F).val ⊗
          (f.pullbackModules.obj G ⊗ f.pullbackModules.obj H).val)).app U
      (((structureAdjunction f).unit.app
        ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)).val.app U a ⊗ₜ z))
    (comparison_val_app_unit_canonicalPairing f G H U b c)) ?_
  refine Eq.trans ?_ (pairingApp₃_prodMap_comp (invImageCanonicalPairing f F G) _ U a b c).symm
  refine Eq.trans ?_ (pairingApp_invChainPairing f (F ⊗ G) H _
    ((pullbackTensorComparison f F G ▷ f.pullbackModules.obj H) ≫
      (α_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)
        (f.pullbackModules.obj H)).hom) U _ c).symm
  refine Eq.trans ?_ (SheafOfModules.comp_val_app_apply
    (pullbackTensorComparison f F G ▷ f.pullbackModules.obj H)
    (α_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)
      (f.pullbackModules.obj H)).hom U _).symm
  refine Eq.trans ?_ (congrArg (fun z ↦ (α_ (f.pullbackModules.obj F)
        (f.pullbackModules.obj G) (f.pullbackModules.obj H)).hom.val.app U z)
    (whiskerRight_val_app_toSheafify (pullbackTensorComparison f F G) U _ _)).symm
  refine Eq.trans ?_ (congrArg (fun z ↦ (α_ (f.pullbackModules.obj F)
        (f.pullbackModules.obj G) (f.pullbackModules.obj H)).hom.val.app U
      (((Tensor.sheafificationForgetAdjunction X.O).unit.app
        (((f.pullbackModules.obj F) ⊗ (f.pullbackModules.obj G)).val ⊗
          (f.pullbackModules.obj H).val)).app U
        (z ⊗ₜ ((structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj H)).val.app U c)))
    (comparison_val_app_unit_canonicalPairing f F G U a b)).symm
  exact (associator_hom_val_app_tmul X.O.obj (Tensor.ringSheaf X.O).property
    (f.pullbackModules.obj F) (f.pullbackModules.obj G) (f.pullbackModules.obj H) U
    _ _ _).symm

open DCAG.SheafOfModules in
/-- The two trilinear pairings agree. -/
theorem residual_associativity (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    assocTrilinearEquiv f F G H
        (f.pullbackModules.obj F ⊗
          (f.pullbackModules.obj G ⊗ f.pullbackModules.obj H))
        (f.pullbackModules.map (α_ F G H).hom ≫ pullbackTensorComparison f F (G ⊗ H) ≫
          (f.pullbackModules.obj F ◁ pullbackTensorComparison f G H)) =
      assocTrilinearEquiv f F G H
        (f.pullbackModules.obj F ⊗
          (f.pullbackModules.obj G ⊗ f.pullbackModules.obj H))
        (pullbackTensorComparison f (F ⊗ G) H ≫
          (pullbackTensorComparison f F G ▷ f.pullbackModules.obj H) ≫
            (α_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)
              (f.pullbackModules.obj H)).hom) :=
  Subtype.ext
    ((assocTrilinearEquiv_pullbackMap_comparison_comp f F G H _
          (f.pullbackModules.obj F ◁ pullbackTensorComparison f G H)).trans
      ((residual_pairing f F G H).trans
        (assocTrilinearEquiv_comparison_left_comp f F G H _
          ((pullbackTensorComparison f F G ▷ f.pullbackModules.obj H) ≫
            (α_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)
              (f.pullbackModules.obj H)).hom)).symm))

/-- The isomorphism `f^*(F ⊗ G) ≅ f^* F ⊗ f^* G` respects the associators. -/
theorem associativity (F G H : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    f.pullbackModules.map (α_ F G H).hom ≫ pullbackTensorComparison f F (G ⊗ H) ≫
        (f.pullbackModules.obj F ◁ pullbackTensorComparison f G H) =
      pullbackTensorComparison f (F ⊗ G) H ≫
        (pullbackTensorComparison f F G ▷ f.pullbackModules.obj H) ≫
          (α_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)
            (f.pullbackModules.obj H)).hom :=
  associativity_of_residual f F G H (residual_associativity f F G H)

end Coherence

end DCAG.SheafOfModules.RingedToposPullback

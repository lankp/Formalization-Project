/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportPushforwardInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomMapLeftConjugate
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupportInternalHom

/-!
# Internal Hom from a direct image along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of ringed spaces with `𝒪_Z` a quotient of `i⁻¹𝒪_X`. For an
`𝒪_Z`-module `N` there is an isomorphism `ℋom_X(i_* N, -) ≅ i_* ℋom_Z(N, ℋom(𝒪_Z, -))`. It is
natural in `N`: the maps induced by `g : N ⟶ N'` are precomposition with `i_* g` and with `g`.

## Main definitions

* `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.pushforwardInternalHomIso`: the
  isomorphism.

## Main results

* `DCAG.SheafOfModules.InternalHom.conjugateEquiv_sheafTensor_map`: the conjugate of `k ⊗ -` is
  precomposition with `k`.
* `pushforwardInternalHomIso_hom_app_natural`: the isomorphism is natural in `N`.

## Implementation notes

The body of `pushforwardInternalHomIso` is not exposed: its naturality is all that is used, and
unfolding it is slow.

## References

* [Stacks Project, Tag 0E2I](https://stacks.math.columbia.edu/tag/0E2I)
* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
* [Stacks Project, Tag 0A75](https://stacks.math.columbia.edu/tag/0A75)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction

namespace DCAG.SheafOfModules.InternalHom

universe v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J CommRingCat.{max u v})
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.monoidalClosed
  DCAG.SheafOfModules.Tensor.ringSheafPresheafMonoidalCategory

/-- The bijection of `tensorLeftAdjunction` in terms of that of `sheafTensorHomAdjunction`. -/
private theorem homEquiv_tensorLeftAdjunction
    (F₀ G H : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf R))
    (f₀ : (tensorLeft F₀).obj G ⟶ H) :
    (tensorLeftAdjunction R F₀).homEquiv G H f₀ =
      (sheafTensorHomAdjunction R F₀).homEquiv G H
        (((_root_.SheafOfModules.sheafTensorIsoApp R F₀).app G).inv ≫ f₀) :=
  Adjunction.homEquiv_ofNatIsoLeft_apply (sheafTensorHomAdjunction R F₀)
    (_root_.SheafOfModules.sheafTensorIsoApp R F₀).symm f₀

/-- Let `k : F' ⟶ F`. The morphism `G ⟶ ℋom(F, H)` given by `f : F ⊗ G ⟶ H`, followed by
precomposition with `k`, is given by `(k ⊗ G) ≫ f`. -/
theorem homEquiv_comp_sheafInternalHomMapLeft_sheafTensor
    {F F' : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf R)}
    (k : F' ⟶ F)
    (G H : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf R))
    (f : ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj F).obj G ⟶ H) :
    (sheafTensorHomAdjunction R F).homEquiv G H f ≫ sheafInternalHomMapLeft J R k =
      (sheafTensorHomAdjunction R F').homEquiv G H
        (((DCAG.SheafOfModules.Tensor.sheafTensor R).map k).app G ≫ f) := by
  have hnat : ((tensoringLeft _).map k).app G ≫
        ((_root_.SheafOfModules.sheafTensorIsoApp R F).app G).hom =
      ((_root_.SheafOfModules.sheafTensorIsoApp R F').app G).hom ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor R).map k).app G :=
    NatTrans.congr_app ((_root_.SheafOfModules.sheafTensorNatIso R).hom.naturality k) G
  have hA : ∀ (E : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf R))
      (g : ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj E).obj G ⟶ H),
      (sheafTensorHomAdjunction R E).homEquiv G H g =
        (tensorLeftAdjunction R E).homEquiv G H
          (((_root_.SheafOfModules.sheafTensorIsoApp R E).app G).hom ≫ g) :=
    fun E g ↦ ((homEquiv_tensorLeftAdjunction R E G H _).trans
      (congrArg (fun z ↦ (sheafTensorHomAdjunction R E).homEquiv G H z)
        (Iso.inv_hom_id_assoc ((_root_.SheafOfModules.sheafTensorIsoApp R E).app G) g))).symm
  rw [hA F f, hA F', homEquiv_comp_sheafInternalHomMapLeft]
  exact congrArg (fun z ↦ (tensorLeftAdjunction R F').homEquiv G H z)
    ((Category.assoc _ _ f).symm.trans ((hnat =≫ f).trans (Category.assoc _ _ f)))

/-- The conjugate of `k ⊗ -` is precomposition with `k` on the internal Hom. -/
theorem conjugateEquiv_sheafTensor_map
    {F F' : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf R)}
    (k : F' ⟶ F) :
    conjugateEquiv (sheafTensorHomAdjunction R F) (sheafTensorHomAdjunction R F')
        ((DCAG.SheafOfModules.Tensor.sheafTensor R).map k) =
      internalHomMapLeftNatTrans R k :=
  conjugateEquiv_eq_of_homEquiv _ _ _ _
    (fun G H f ↦ homEquiv_comp_sheafInternalHomMapLeft_sheafTensor R k G H f)

end DCAG.SheafOfModules.InternalHom

/-- The component at `X` of a natural transformation whiskered on both sides. -/
private theorem whiskerRight_whiskerLeft_app {C D E : Type*} [Category* C] [Category* D]
    [Category* E] (A : C ⥤ D) {B B' : D ⥤ E} (γ : B ⟶ B') (P : E ⥤ C) (X : C) :
    (Functor.whiskerRight (Functor.whiskerLeft A γ) P).app X = P.map (γ.app (A.obj X)) :=
  rfl

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

open DCAG.SheafOfModules.InternalHom

universe u

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- `pushforwardSheafHomExactSupportMap g` is the conjugate of `i_*(g ⊗ -)`, followed by `i_*`. -/
theorem pushforwardSheafHomExactSupportMap_eq_whiskerRight
    {N N' : SheafOfModules.{u} (structureSheafRing S.Z)} (g : N ⟶ N') :
    S.pushforwardSheafHomExactSupportMap g =
      Functor.whiskerRight
        (conjugateEquiv (S.tensorPushforwardExactSupportAdjunction N')
          (S.tensorPushforwardExactSupportAdjunction N)
          (Functor.whiskerRight
            ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(S.Z).presheaf, (S.Z).IsSheaf⟩).map g)
            (modulePushforward S.i)))
        (modulePushforward S.i) :=
  conjugateEquiv_whiskerLeft (S.tensorPushforwardExactSupportAdjunction N')
    (S.tensorPushforwardExactSupportAdjunction N) (modulePullbackPushforwardAdjunction S.i)
    (Functor.whiskerRight
      ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(S.Z).presheaf, (S.Z).IsSheaf⟩).map g)
      (modulePushforward S.i))

/-- The conjugate of `i_*(g ⊗ -)` is precomposition with `g` on `ℋom_Z(-, ℋom(𝒪_Z, -))`. -/
theorem conjugateEquiv_tensorPushforwardExactSupport
    {N N' : SheafOfModules.{u} (structureSheafRing S.Z)} (g : N ⟶ N') :
    conjugateEquiv (S.tensorPushforwardExactSupportAdjunction N')
        (S.tensorPushforwardExactSupportAdjunction N)
        (Functor.whiskerRight
          ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(S.Z).presheaf, (S.Z).IsSheaf⟩).map g)
          (modulePushforward S.i)) =
      Functor.whiskerLeft S.sheafHomExactSupport
        (internalHomMapLeftNatTrans (J := S.siteZ) ⟨S.Z.presheaf, S.Z.IsSheaf⟩ g) :=
  Eq.trans
    (conjugateEquiv_whiskerRight (sheafTensorHomAdjunction ⟨S.Z.presheaf, S.Z.IsSheaf⟩ N')
      (sheafTensorHomAdjunction ⟨S.Z.presheaf, S.Z.IsSheaf⟩ N)
      S.modulePushforwardSheafHomExactSupportAdjunction
      ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(S.Z).presheaf, (S.Z).IsSheaf⟩).map g))
    (congrArg (fun γ ↦ Functor.whiskerLeft S.sheafHomExactSupport γ)
      (conjugateEquiv_sheafTensor_map (J := S.siteZ) ⟨S.Z.presheaf, S.Z.IsSheaf⟩ g))

/-- The natural transformation `i_* ℋom_Z(N', ℋom(𝒪_Z, -)) ⟶ i_* ℋom_Z(N, ℋom(𝒪_Z, -))` given by
`g : N ⟶ N'` is the direct image of precomposition with `g`. -/
theorem pushforwardSheafHomExactSupportMap_eq {N N' : SheafOfModules.{u} (structureSheafRing S.Z)}
    (g : N ⟶ N') :
    S.pushforwardSheafHomExactSupportMap g =
      Functor.whiskerRight
        (Functor.whiskerLeft S.sheafHomExactSupport
          (internalHomMapLeftNatTrans (J := S.siteZ) ⟨S.Z.presheaf, S.Z.IsSheaf⟩ g))
        (modulePushforward S.i) :=
  Eq.trans (S.pushforwardSheafHomExactSupportMap_eq_whiskerRight g)
    (congrArg (fun γ ↦ Functor.whiskerRight γ (modulePushforward S.i))
      (S.conjugateEquiv_tensorPushforwardExactSupport g))

/-- `pushforwardSheafHomExactSupportMap_eq` at an `𝒪_X`-module. -/
theorem pushforwardSheafHomExactSupportMap_app {N N' : SheafOfModules.{u} (structureSheafRing S.Z)}
    (g : N ⟶ N') (F : SheafOfModules.{u} (structureSheafRing S.X)) :
    (S.pushforwardSheafHomExactSupportMap g).app F =
      (modulePushforward S.i).map
        ((internalHomMapLeftNatTrans (J := S.siteZ) ⟨S.Z.presheaf, S.Z.IsSheaf⟩ g).app
          (S.sheafHomExactSupport.obj F)) :=
  Eq.trans (NatTrans.congr_app (S.pushforwardSheafHomExactSupportMap_eq g) F)
    (whiskerRight_whiskerLeft_app S.sheafHomExactSupport
      (internalHomMapLeftNatTrans (J := S.siteZ) ⟨S.Z.presheaf, S.Z.IsSheaf⟩ g)
      (modulePushforward S.i) F)

/-- The isomorphism `ℋom_X(i_* N, -) ≅ i_* ℋom_Z(N, ℋom(𝒪_Z, -))` is natural in `N`
([Stacks, Tag 0E2I]). -/
theorem sheafHomPushforwardNatIso_hom_app_natural
    {N N' : SheafOfModules.{u} (structureSheafRing S.Z)} (g : N ⟶ N')
    (F : SheafOfModules.{u} (structureSheafRing S.X)) :
    (internalHomMapLeftNatTrans (J := S.siteX) ⟨S.X.presheaf, S.X.IsSheaf⟩
          ((modulePushforward S.i).map g)).app F ≫
        (S.sheafHomPushforwardNatIso N).hom.app F =
      (S.sheafHomPushforwardNatIso N').hom.app F ≫ (modulePushforward S.i).map
        ((internalHomMapLeftNatTrans (J := S.siteZ) ⟨S.Z.presheaf, S.Z.IsSheaf⟩ g).app
          (S.sheafHomExactSupport.obj F)) := by
  have key : (S.sheafHomPushforwardNatIso N').hom.app F ≫
        (S.pushforwardSheafHomExactSupportMap g).app F =
      (S.sheafHomPushforwardMap g).app F ≫ (S.sheafHomPushforwardNatIso N).hom.app F :=
    NatTrans.congr_app (S.sheafHomPushforwardNatIso_natural g) F
  have hg : S.sheafHomPushforwardMap g =
      internalHomMapLeftNatTrans (J := S.siteX) ⟨S.X.presheaf, S.X.IsSheaf⟩
        ((modulePushforward S.i).map g) :=
    conjugateEquiv_sheafTensor_map (J := S.siteX) ⟨S.X.presheaf, S.X.IsSheaf⟩
      ((modulePushforward S.i).map g)
  rw [S.pushforwardSheafHomExactSupportMap_app g F, hg] at key
  exact key.symm

/-- The isomorphism `ℋom_X(i_* N, -) ≅ i_* ℋom_Z(N, ℋom(𝒪_Z, -))`. -/
@[no_expose]
def pushforwardInternalHomIso (N : SheafOfModules.{u} (structureSheafRing S.Z)) :
    internalHomSecondFunctor.{u, u, u, u} S.siteX ⟨S.X.presheaf, S.X.IsSheaf⟩
        ((modulePushforward S.i).obj N) ≅
      (S.sheafHomExactSupport ⋙
          internalHomSecondFunctor.{u, u, u, u} S.siteZ
            ⟨S.Z.presheaf, S.Z.IsSheaf⟩ N) ⋙ modulePushforward S.i :=
  S.sheafHomPushforwardNatIso N

/-- The isomorphism `pushforwardInternalHomIso` is natural in `N`. -/
theorem pushforwardInternalHomIso_hom_app_natural
    {N N' : SheafOfModules.{u} (structureSheafRing S.Z)} (g : N ⟶ N')
    (F : SheafOfModules.{u} (structureSheafRing S.X)) :
    (internalHomMapLeftNatTrans (J := S.siteX) ⟨S.X.presheaf, S.X.IsSheaf⟩
          ((modulePushforward S.i).map g)).app F ≫
        (S.pushforwardInternalHomIso N).hom.app F =
      (S.pushforwardInternalHomIso N').hom.app F ≫ (modulePushforward S.i).map
        ((internalHomMapLeftNatTrans (J := S.siteZ) ⟨S.Z.presheaf, S.Z.IsSheaf⟩ g).app
          (S.sheafHomExactSupport.obj F)) :=
  S.sheafHomPushforwardNatIso_hom_app_natural g F

/-- The inverse of `pushforwardInternalHomIso` is natural in `N`. -/
theorem pushforwardInternalHomIso_inv_app_natural
    {N N' : SheafOfModules.{u} (structureSheafRing S.Z)} (g : N ⟶ N')
    (F : SheafOfModules.{u} (structureSheafRing S.X)) :
    (S.pushforwardInternalHomIso N').inv.app F ≫
        (internalHomMapLeftNatTrans (J := S.siteX) ⟨S.X.presheaf, S.X.IsSheaf⟩
          ((modulePushforward S.i).map g)).app F =
      (modulePushforward S.i).map
          ((internalHomMapLeftNatTrans (J := S.siteZ) ⟨S.Z.presheaf, S.Z.IsSheaf⟩ g).app
            (S.sheafHomExactSupport.obj F)) ≫
        (S.pushforwardInternalHomIso N).inv.app F :=
  ((S.pushforwardInternalHomIso N').app F).inv_comp_eq.mpr
    (((Iso.eq_comp_inv ((S.pushforwardInternalHomIso N).app F)).mpr
      (S.pushforwardInternalHomIso_hom_app_natural g F)).trans (Category.assoc _ _ _))

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

end

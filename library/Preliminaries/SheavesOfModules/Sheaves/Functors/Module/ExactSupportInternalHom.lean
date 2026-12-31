/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/ExactSupportInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupport
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic

/-!
# The internal Hom out of a direct image along a closed immersion

## Main definitions

*
`RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.projectionFormulaLeftAdjointIso`:
the isomorphism `i_* N ⊗ M ≅ i_*(N ⊗ i^* M)`, natural in `M`.
* `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.sheafHomPushforwardNatIso`: the
  isomorphism `Hom(i_* N, K) ≅ i_* Hom(N, Hom(𝒪_Z, K))`, natural in `K`.

## Main results

*
`ClosedQuotientMorphismOfRingedSpaces.sheafHomPushforwardNatIso_natural`:
the isomorphism `sheafHomPushforwardNatIso` is natural in `N`.

## References

* [Stacks Project, Tag 0E2I](https://stacks.math.columbia.edu/tag/0E2I)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open DCAG.AffineProjectionFormula
open DCAG.SheafOfModules.InternalHom
open scoped CategoryTheory.Prod

noncomputable section

universe v₁ v₂ u₁ u₂ u

namespace DCAG.AffineProjectionFormula

/-- The functor `M ⊗ -` on morphisms. -/
theorem sheafTensor_obj_map_eq (X : RingedSpace.{u, u})
    (M : SheafOfModules.{u} (structureRingSheaf X))
    {N N' : SheafOfModules.{u} (structureRingSheaf X)} (ψ : N ⟶ N') :
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj M).map ψ =
      (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)).map
        (𝟙 M ×ₘ ψ) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map ⟨X.presheaf, X.IsSheaf⟩ (𝟙 M) ψ).symm

/-- The functor `- ⊗ N` on morphisms. -/
theorem sheafTensor_map_app_eq (X : RingedSpace.{u, u})
    {M M' : SheafOfModules.{u} (structureRingSheaf X)} (φ : M ⟶ M')
    (N : SheafOfModules.{u} (structureRingSheaf X)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).map φ).app N =
      (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)).map
        (φ ×ₘ 𝟙 N) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map ⟨X.presheaf, X.IsSheaf⟩ φ (𝟙 N)).symm

variable {Z X : RingedSpace.{u, u}} (f : Z ⟶ X)

/-- The morphism `f_* G ⊗ H ⟶ f_*(G ⊗ f^* H)` is natural in `H`. -/
theorem projectionFormulaMap_natural_second (G : SheafOfModules.{u} (structureRingSheaf Z))
    {H H' : SheafOfModules.{u} (structureRingSheaf X)} (k : H ⟶ H') :
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj
          ((pushforwardFunctor f).obj G)).map k ≫ projectionFormulaMap f G H' =
      projectionFormulaMap f G H ≫ (pushforwardFunctor f).map
        (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf, Z.IsSheaf⟩).obj G).map
          ((pullbackFunctor f).map k)) := by
  rw [sheafTensor_obj_map_eq X _ k, sheafTensor_obj_map_eq Z G,
    ← (pushforwardFunctor f).map_id G]
  exact projectionFormulaMap_natural f (𝟙 G) k

/-- The morphism `f_* G ⊗ H ⟶ f_*(G ⊗ f^* H)` is natural in `G`. -/
theorem projectionFormulaMap_natural_first
    {G G' : SheafOfModules.{u} (structureRingSheaf Z)} (g : G ⟶ G')
    (H : SheafOfModules.{u} (structureRingSheaf X)) :
    projectionFormulaMap f G H ≫ (pushforwardFunctor f).map
        (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf, Z.IsSheaf⟩).map g).app
          ((pullbackFunctor f).obj H)) =
      ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).map
          ((pushforwardFunctor f).map g)).app H ≫ projectionFormulaMap f G' H := by
  rw [sheafTensor_map_app_eq Z g, sheafTensor_map_app_eq X _ H,
    ← (pullbackFunctor f).map_id H]
  exact (projectionFormulaMap_natural f g (𝟙 H)).symm

end DCAG.AffineProjectionFormula

namespace CategoryTheory

/-- The isomorphism of the right adjoints of two isomorphic functors is the conjugate one. -/
theorem rightAdjointUniq_ofNatIsoLeft_hom {C : Type u₁} {D : Type u₂} [Category.{v₁} C]
    [Category.{v₂} D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (e : L₁ ≅ L₂) :
    (Adjunction.rightAdjointUniq adj₁ (Adjunction.ofNatIsoLeft adj₂ e.symm)).hom =
      conjugateEquiv adj₁ adj₂ e.inv := by
  ext F
  simp [Adjunction.rightAdjointUniq]

end CategoryTheory

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The site of open sets of `X`. -/
abbrev siteX : GrothendieckTopology (Opens S.X.carrier) :=
  _root_.Opens.grothendieckTopology S.X.carrier

/-- The site of open sets of `Z`. -/
abbrev siteZ : GrothendieckTopology (Opens S.Z.carrier) :=
  _root_.Opens.grothendieckTopology S.Z.carrier

/-- The functor `i_* N ⊗ -` is left adjoint to the internal Hom out of `i_* N`. -/
def tensorPushforwardAdjunction (N : SheafOfModules.{u} (structureSheafRing S.Z)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.X.presheaf, S.X.IsSheaf⟩).obj
        ((modulePushforward S.i).obj N) ⊣
      internalHomSecondFunctor.{u, u, u, u} S.siteX ⟨S.X.presheaf, S.X.IsSheaf⟩
        ((modulePushforward S.i).obj N) :=
  sheafTensorHomAdjunction ⟨S.X.presheaf, S.X.IsSheaf⟩ ((modulePushforward S.i).obj N)

/-- The functor `M ↦ i_*(N ⊗ M)` is left adjoint to `K ↦ Hom(N, Hom(𝒪_Z, K))`. -/
def tensorPushforwardExactSupportAdjunction (N : SheafOfModules.{u} (structureSheafRing S.Z)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.Z.presheaf, S.Z.IsSheaf⟩).obj N ⋙
        modulePushforward S.i ⊣
      S.sheafHomExactSupport ⋙
        internalHomSecondFunctor.{u, u, u, u} S.siteZ ⟨S.Z.presheaf, S.Z.IsSheaf⟩ N :=
  (sheafTensorHomAdjunction ⟨S.Z.presheaf, S.Z.IsSheaf⟩ N).comp
    S.modulePushforwardSheafHomExactSupportAdjunction

/-- The functor `M ↦ i_*(N ⊗ i^* M)` is left adjoint to `K ↦ i_* Hom(N, Hom(𝒪_Z, K))`. -/
def pushforwardTensorPullbackAdjunction (N : SheafOfModules.{u} (structureSheafRing S.Z)) :
    modulePullback S.i ⋙
        (DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.Z.presheaf, S.Z.IsSheaf⟩).obj N ⋙
          modulePushforward S.i ⊣
      (S.sheafHomExactSupport ⋙
          internalHomSecondFunctor.{u, u, u, u} S.siteZ ⟨S.Z.presheaf, S.Z.IsSheaf⟩ N) ⋙
        modulePushforward S.i :=
  (modulePullbackPushforwardAdjunction S.i).comp
    (S.tensorPushforwardExactSupportAdjunction N)

/-- The isomorphism `i_* N ⊗ M ≅ i_*(N ⊗ i^* M)`, natural in `M`. -/
def projectionFormulaLeftAdjointIso (N : SheafOfModules.{u} (structureSheafRing S.Z)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.X.presheaf, S.X.IsSheaf⟩).obj
        ((modulePushforward S.i).obj N) ≅
      modulePullback S.i ⋙
        (DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.Z.presheaf, S.Z.IsSheaf⟩).obj N ⋙
          modulePushforward S.i :=
  NatIso.ofComponents (fun F ↦ projectionFormulaIso S N F)
    (fun f ↦ projectionFormulaMap_natural_second S.i N f)

/-- The isomorphism `i_* N ⊗ M ≅ i_*(N ⊗ i^* M)` is natural in `N`. -/
theorem projectionFormulaLeftAdjointIso_natural
    {N N' : SheafOfModules.{u} (structureSheafRing S.Z)} (ν : N ⟶ N') :
    (S.projectionFormulaLeftAdjointIso N).hom ≫
        Functor.whiskerLeft (modulePullback S.i)
          (Functor.whiskerRight
            ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.Z.presheaf, S.Z.IsSheaf⟩).map ν)
            (modulePushforward S.i)) =
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.X.presheaf, S.X.IsSheaf⟩).map
          ((modulePushforward S.i).map ν) ≫
        (S.projectionFormulaLeftAdjointIso N').hom :=
  NatTrans.ext (funext fun F ↦ projectionFormulaMap_natural_first S.i ν F)

/-- The isomorphism `Hom(i_* N, K) ≅ i_* Hom(N, Hom(𝒪_Z, K))`, natural in `K`. -/
def sheafHomPushforwardNatIso (N : SheafOfModules.{u} (structureSheafRing S.Z)) :
    internalHomSecondFunctor.{u, u, u, u} S.siteX ⟨S.X.presheaf, S.X.IsSheaf⟩
        ((modulePushforward S.i).obj N) ≅
      (S.sheafHomExactSupport ⋙
          internalHomSecondFunctor.{u, u, u, u} S.siteZ ⟨S.Z.presheaf, S.Z.IsSheaf⟩ N) ⋙
        modulePushforward S.i :=
  Adjunction.rightAdjointUniq (S.tensorPushforwardAdjunction N)
    (Adjunction.ofNatIsoLeft (S.pushforwardTensorPullbackAdjunction N)
      (S.projectionFormulaLeftAdjointIso N).symm)

/-- The isomorphism `sheafHomPushforwardNatIso` is the conjugate of
`projectionFormulaLeftAdjointIso`. -/
theorem sheafHomPushforwardNatIso_hom (N : SheafOfModules.{u} (structureSheafRing S.Z)) :
    (S.sheafHomPushforwardNatIso N).hom =
      conjugateEquiv (S.tensorPushforwardAdjunction N)
        (S.pushforwardTensorPullbackAdjunction N)
        (S.projectionFormulaLeftAdjointIso N).inv :=
  rightAdjointUniq_ofNatIsoLeft_hom _ _ _

/-- The morphism of the functors `K ↦ Hom(i_* N, K)` that a morphism in `N` gives. -/
def sheafHomPushforwardMap {N N' : SheafOfModules.{u} (structureSheafRing S.Z)} (ν : N ⟶ N') :
    internalHomSecondFunctor.{u, u, u, u} S.siteX ⟨S.X.presheaf, S.X.IsSheaf⟩
        ((modulePushforward S.i).obj N') ⟶
      internalHomSecondFunctor.{u, u, u, u} S.siteX ⟨S.X.presheaf, S.X.IsSheaf⟩
        ((modulePushforward S.i).obj N) :=
  conjugateEquiv (S.tensorPushforwardAdjunction N') (S.tensorPushforwardAdjunction N)
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.X.presheaf, S.X.IsSheaf⟩).map
      ((modulePushforward S.i).map ν))

/-- The morphism of the functors `K ↦ i_* Hom(N, Hom(𝒪_Z, K))` that a morphism in `N` gives. -/
def pushforwardSheafHomExactSupportMap {N N' : SheafOfModules.{u} (structureSheafRing S.Z)}
    (ν : N ⟶ N') :
    (S.sheafHomExactSupport ⋙
          internalHomSecondFunctor.{u, u, u, u} S.siteZ ⟨S.Z.presheaf, S.Z.IsSheaf⟩ N') ⋙
        modulePushforward S.i ⟶
      (S.sheafHomExactSupport ⋙
          internalHomSecondFunctor.{u, u, u, u} S.siteZ ⟨S.Z.presheaf, S.Z.IsSheaf⟩ N) ⋙
        modulePushforward S.i :=
  conjugateEquiv (S.pushforwardTensorPullbackAdjunction N')
    (S.pushforwardTensorPullbackAdjunction N)
    (Functor.whiskerLeft (modulePullback S.i)
      (Functor.whiskerRight
        ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.Z.presheaf, S.Z.IsSheaf⟩).map ν)
        (modulePushforward S.i)))

/-- The isomorphism `sheafHomPushforwardNatIso` is natural in `N`. -/
theorem sheafHomPushforwardNatIso_natural {N N' : SheafOfModules.{u} (structureSheafRing S.Z)}
    (ν : N ⟶ N') :
    (S.sheafHomPushforwardNatIso N').hom ≫ S.pushforwardSheafHomExactSupportMap ν =
      S.sheafHomPushforwardMap ν ≫ (S.sheafHomPushforwardNatIso N).hom := by
  have hsq : Functor.whiskerLeft (modulePullback S.i)
          (Functor.whiskerRight
            ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.Z.presheaf, S.Z.IsSheaf⟩).map ν)
            (modulePushforward S.i)) ≫
        (S.projectionFormulaLeftAdjointIso N').inv =
      (S.projectionFormulaLeftAdjointIso N).inv ≫
        (DCAG.SheafOfModules.Tensor.sheafTensor ⟨S.X.presheaf, S.X.IsSheaf⟩).map
          ((modulePushforward S.i).map ν) :=
    (Iso.eq_inv_comp (S.projectionFormulaLeftAdjointIso N)).mpr
      ((Category.assoc _ _ _).symm.trans
        ((Iso.comp_inv_eq (S.projectionFormulaLeftAdjointIso N')).mpr
          (S.projectionFormulaLeftAdjointIso_natural ν)))
  rw [sheafHomPushforwardNatIso_hom, sheafHomPushforwardNatIso_hom, sheafHomPushforwardMap,
    pushforwardSheafHomExactSupportMap]
  refine (conjugateEquiv_comp (S.tensorPushforwardAdjunction N')
    (S.pushforwardTensorPullbackAdjunction N') (S.pushforwardTensorPullbackAdjunction N)
    (S.projectionFormulaLeftAdjointIso N').inv _).trans ?_
  refine Eq.trans ?_ (conjugateEquiv_comp (S.tensorPushforwardAdjunction N')
    (S.tensorPushforwardAdjunction N) (S.pushforwardTensorPullbackAdjunction N) _
    (S.projectionFormulaLeftAdjointIso N).inv).symm
  exact congrArg
    (fun α ↦ conjugateEquiv (S.tensorPushforwardAdjunction N')
      (S.pushforwardTensorPullbackAdjunction N) α) hsq

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

end

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/EtaleRestrictionInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.RepresentedZariskiModuleBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleModulePullbackEquivalence
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.MoreOnAlgebra.Injective.EtaleBaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.FunctorsAndMorphisms.QuasiCoherent.AffineReconstruction
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor

/-!
# The restriction of injective quasi-coherent modules along étale morphisms

Let `W` be an affine scheme with Noetherian ring. The restriction of an injective quasi-coherent
module along an étale morphism from an affine algebraic space is injective, since the base change of
an injective module along an étale ring map with Noetherian source is.

## Main results

* `AlgebraicGeometry.Space.exists_injective_iso_pullback_of_etale`: the statement for affine
  schemes.
* `AlgebraicGeometry.Space.injective_etaleModulePullback_of_isAffineSpace`: the statement on small
  étale sites.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Space

/-- Let `f : X ⟶ Y` be an étale morphism of affine schemes, with `Γ(Y, 𝒪_Y)` Noetherian. The
pullback of an injective quasi-coherent module on `Y` is an injective quasi-coherent module on `X`.
-/
theorem exists_injective_iso_pullback_of_etale {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    [IsNoetherianRing Γ(Y, ⊤)] (f : X ⟶ Y) [Etale f]
    (G : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory) [Injective G] :
    ∃ G' : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory, Injective G' ∧
      Nonempty ((Scheme.Modules.pullback f).obj G.obj ≅ G'.obj) := by
  let eY := affineQuasicoherentModulesEquiv Y
  let eX := affineQuasicoherentModulesEquiv X
  let I := eY.inverse.obj G
  have hI : Injective I := eY.inverse.injective_obj G
  let := f.appTop.hom.toAlgebra
  have : Algebra.Etale Γ(Y, ⊤) Γ(X, ⊤) :=
    RingHom.etale_algebraMap.1 (HasRingHomProperty.appTop @Etale f ‹_›)
  have : Module.Injective Γ(Y, ⊤) I := Module.injective_module_of_injective_object _ _
  let I' := (ModuleCat.extendScalars f.appTop.hom).obj I
  have : Module.Injective Γ(X, ⊤) (Γ(X, ⊤) ⊗[Γ(Y, ⊤)] I) :=
    Module.Injective.tensorProduct_of_formallyUnramified Γ(X, ⊤) I
  have hI'' : Injective (ModuleCat.of Γ(X, ⊤) (Γ(X, ⊤) ⊗[Γ(Y, ⊤)] I)) :=
    Module.injective_object_of_injective_module _ _
  have hI' : Injective I' := hI''
  exact ⟨eX.functor.obj I', eX.functor.injective_obj I', ⟨(Scheme.Modules.pullback f).mapIso
      ((ObjectProperty.ι _).mapIso (eY.counitIso.app G).symm ≪≫
        (affineQuasicoherentModulesEquivCompι Y).app I) ≪≫
    DCAG.AlgebraicGeometry.AffineTilde.tildeOfPullbackIsoApp f I ≪≫
    ((affineQuasicoherentModulesEquivCompι X).app I').symm⟩⟩

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An object of a full subcategory that is isomorphic to an injective object is injective. -/
private theorem injective_of_iso_obj {C : Type*} [Category C] {P : ObjectProperty C}
    {F G : P.FullSubcategory} [Injective G] (e : F.obj ≅ G.obj) : Injective F :=
  Injective.of_iso ((ObjectProperty.fullyFaithfulι _).preimageIso e).symm ‹_›

/-- The restriction of a quasi-coherent module on the small étale site of a scheme to the Zariski
site is the quasi-coherent module on the scheme that corresponds to it. -/
private def representedZariskiModuleIsoInverseObj (T : BigFppfOver B S hS)
    (F : QuasicoherentSheaves.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)) :
    representedZariskiModule B S hS T F.obj ≅
      ((representedQuasicoherentSchemeEquivalence B S hS T).inverse.obj F).obj :=
  (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T) T.left.property).mapIso
    ((representedSmallEtaleModuleEquivalence B S hS T).inverse.mapIso
      ((ObjectProperty.ι _).mapIso
        ((representedQuasicoherentSchemeEquivalence B S hS T).counitIso.app F).symm)) ≪≫
    representedZariskiModuleQuasicoherentSchemeIso B S hS T _

/-- The restriction to the Zariski site of an injective quasi-coherent module on the small étale
site of a scheme is an injective quasi-coherent module. -/
theorem exists_injective_iso_representedZariskiModule (T : BigFppfOver B S hS)
    (F : QuasicoherentSheaves.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hF : Injective F) :
    ∃ G : (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf).FullSubcategory,
      Injective G ∧ Nonempty (representedZariskiModule B S hS T F.obj ≅ G.obj) :=
  ⟨_, (representedQuasicoherentSchemeEquivalence B S hS T).inverse.injective_obj_of_injective hF,
    ⟨representedZariskiModuleIsoInverseObj B S hS T F⟩⟩

/-- A quasi-coherent module on the small étale site of a scheme is injective if its restriction to
the Zariski site is an injective quasi-coherent module. -/
theorem injective_of_iso_representedZariskiModule (T : BigFppfOver B S hS)
    (F : QuasicoherentSheaves.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (G : (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf).FullSubcategory) (hG₀ : Injective G)
    (e : representedZariskiModule B S hS T F.obj ≅ G.obj) : Injective F :=
  have : Injective ((representedQuasicoherentSchemeEquivalence B S hS T).inverse.obj F) :=
    injective_of_iso_obj (G := G) ((representedZariskiModuleIsoInverseObj B S hS T F).symm ≪≫ e)
  Injective.of_iso ((representedQuasicoherentSchemeEquivalence B S hS T).counitIso.app F)
    ((representedQuasicoherentSchemeEquivalence B S hS T).functor.injective_obj_of_injective this)

/-- The pullback of quasi-coherent modules along an isomorphism of algebraic spaces is an
equivalence. -/
def quasicoherentEtaleModulePullbackEquivalence {Y Y' : AlgebraicSpaces B S hS} (e : Y ≅ Y') :
    QuasicoherentSheaves.{u, u} B S hS Y'.1 Y'.2 ≌ QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2 :=
  (etaleModulePullbackEquivalence B S hS e).congrFullSubcategory (by
    funext M
    refine propext ⟨fun h => ?_, fun h => isQuasicoherentOnSite_etaleModulePullback B S hS e.hom
      (isEtale_of_isIso B S hS e.hom.hom) M h⟩
    exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((etaleModulePullbackEquivalence B S hS e).unitIso.app M).symm
      (isQuasicoherentOnSite_etaleModulePullback B S hS e.inv
        (isEtale_of_isIso B S hS e.inv.hom) _ h))

/-- Let `g : T ⟶ W` be an étale morphism of affine schemes, `W` with Noetherian ring of functions,
and `J` an injective quasi-coherent module on `W`. Then `g^* J` is an injective quasi-coherent
module. -/
private theorem injective_modulePullback_representedSpaceMap_of_isEtale {T W : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)]
    (J : QuasicoherentSheaves.{u, u} B S hS (schemeSpace W).1 (schemeSpace W).2)
    (hJ : Injective J) (g : T ⟶ W) (hg : IsEtale B S hS (yoneda.map g)) :
    Injective (⟨(modulePullback B S hS (representedSpaceMap B S hS g)).obj J.obj,
      isQuasicoherentOnSite_modulePullback_representedSpaceMap B S hS g
        (relativelyRepresentable_yoneda_map B S hS g) J.obj J.2⟩ :
        QuasicoherentSheaves.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)) := by
  obtain ⟨G, hG, ⟨eG⟩⟩ := exists_injective_iso_representedZariskiModule B S hS W J hJ
  have : IsAffine (Over.left T).obj := ‹IsAffine ((BigFppfOver.toScheme B S hS).obj T)›
  have : IsAffine (Over.left W).obj := ‹IsAffine ((BigFppfOver.toScheme B S hS).obj W)›
  have : IsNoetherianRing Γ((Over.left W).obj, ⊤) :=
    ‹IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)›
  have : Etale (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) g.left) :=
    (presheaf_yoneda_map_etale_iff B S hS g).1 (presheaf_etale_of_isEtale B S hS hg)
  obtain ⟨G', hG', ⟨eG'⟩⟩ := exists_injective_iso_pullback_of_etale
    (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) g.left) G
  exact injective_of_iso_representedZariskiModule B S hS T _ G' hG'
    ((representedZariskiModulePullbackIso B S hS g (relativelyRepresentable_yoneda_map B S hS g)
      J.obj J.2).symm ≪≫ (Scheme.Modules.pullback _).mapIso eG ≪≫ eG')

/-- Let `W` be an affine scheme with Noetherian ring of functions, `V` an affine algebraic space
étale over `W`, and `J` an injective quasi-coherent module on `W`. Then the restriction of `J` to
`V` is an injective quasi-coherent module. -/
theorem injective_etaleModulePullback_of_isAffineSpace (W : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)]
    (J : QuasicoherentSheaves.{u, u} B S hS (schemeSpace W).1 (schemeSpace W).2)
    (hJ : Injective J) {V : AlgebraicSpaces B S hS} (hV : IsAffineSpace B S hS V.1)
    (e : V ⟶ schemeSpace W) (he : IsEtale B S hS e.hom) :
    Injective (⟨(etaleModulePullback.{u, u} B S hS e he).obj J.obj,
      isQuasicoherentOnSite_etaleModulePullback B S hS e he J.obj J.2⟩ :
        QuasicoherentSheaves.{u, u} B S hS V.1 V.2) := by
  obtain ⟨T, hT, ⟨ψ⟩⟩ := hV
  let ψ' : schemeSpace T ≅ V := ObjectProperty.isoMk _ ψ.symm
  let φ : schemeSpace T ⟶ schemeSpace W := ψ'.hom ≫ e
  have hφ : IsEtale B S hS φ.hom := isEtale_comp B S hS (isEtale_of_isIso B S hS ψ'.hom.hom) he
  let g : T ⟶ W := yoneda.preimage φ.hom
  have hgp : yoneda.map g = φ.hom := yoneda.map_preimage _
  have hgφ : representedSpaceMap B S hS g = φ := by
    ext1
    exact hgp
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj T) := hT
  let F : QuasicoherentSheaves.{u, u} B S hS (schemeSpace T).1 (schemeSpace T).2 :=
    ⟨(modulePullback B S hS (representedSpaceMap B S hS g)).obj J.obj,
      isQuasicoherentOnSite_modulePullback_representedSpaceMap B S hS g
        (relativelyRepresentable_yoneda_map B S hS g) J.obj J.2⟩
  have hF : Injective F :=
    injective_modulePullback_representedSpaceMap_of_isEtale B S hS J hJ g (hgp ▸ hφ)
  let EQ := quasicoherentEtaleModulePullbackEquivalence B S hS ψ'
  let X : QuasicoherentSheaves.{u, u} B S hS V.1 V.2 :=
    ⟨(etaleModulePullback.{u, u} B S hS e he).obj J.obj,
      isQuasicoherentOnSite_etaleModulePullback B S hS e he J.obj J.2⟩
  let χ : (EQ.functor.obj X).obj ≅ F.obj :=
    (etaleModulePullbackFactorIso B S hS ψ'.hom e (isEtale_of_isIso B S hS ψ'.hom.hom) he rfl
      hφ).app J.obj ≪≫ ((modulePullbackIsoEtaleModulePullback B S hS φ hφ).app J.obj).symm ≪≫
      eqToIso (congrArg (fun m : schemeSpace T ⟶ schemeSpace W =>
        (modulePullback B S hS m).obj J.obj) hgφ.symm)
  have hX : Injective (EQ.functor.obj X) :=
    injective_of_iso_obj (G := F) χ
  exact Injective.of_iso (EQ.unitIso.app X).symm (EQ.inverse.injective_obj_of_injective hX)

end AlgebraicGeometry.Space

end

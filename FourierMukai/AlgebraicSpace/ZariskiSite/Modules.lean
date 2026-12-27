/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.ZariskiSite.Equivalence
public import FourierMukai.DirectImageLocalization.ProperDirectImage
public import FourierMukai.Mates.EquivalenceOn
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAssociatedModuleExt
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAssociatedModuleFullyFaithful
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleChartCechVanishingUnconditional

/-!
# Quasi-coherent and coherent modules on the Zariski site and on the small étale site

Let `X` be a scheme and `ε_X` the morphism from its small étale site to its Zariski site. The
functor `ε_X^*` is an equivalence from the quasi-coherent modules on `X_Zar` to those on `X`, with
quasi-inverse `(ε_X)_*`; the value of `ε_X^*F` on an étale morphism `φ : U ⟶ X` is `Γ(U, φ_Zar^*F)`.
For `X` locally Noetherian, `ε_X^*` preserves and reflects coherence, and `Lε_X^*` restricts to
equivalences between the categories `D^-_coh` and between the categories `D^b_coh`.

## Main definitions

* `FourierMukai.AlgebraicSpace.schemeRestrictionModule`: the functor `(ε_X)_*`.
* `FourierMukai.AlgebraicSpace.schemeAssociatedModuleAdjunction`: the adjunction
  `ε_X^* ⊣ (ε_X)_*`.
* `FourierMukai.AlgebraicSpace.etaleSiteObject`, `FourierMukai.AlgebraicSpace.etaleSiteHom`: an
  étale morphism `U ⟶ X`, and a morphism `U' ⟶ U` over `X`, in the small étale site of `X`.
* `FourierMukai.AlgebraicSpace.etaleSiteObjectFunctions`: the functions on `U ⟶ X` are `Γ(U, 𝒪_U)`.

## Main results

* `FourierMukai.AlgebraicSpace.isEquivalenceOn_qcoh_and_isIso_unit_and_isIso_counit`: the
  equivalence on quasi-coherent modules and its quasi-inverse.
* `FourierMukai.AlgebraicSpace.exists_schemeAssociatedModule_sections_iso`: the sections of
  `ε_X^*F`.
* `FourierMukai.AlgebraicSpace.isEquivalenceOn_dminusCoh_and_boundedCoh`: the equivalences on
  complexes with coherent cohomology.
* `FourierMukai.AlgebraicSpace.isCoherent_iff_coh_schemeAssociatedModule`: coherence.

## References

* [Lan26m] P. Lank, Lemma 2.5.
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 05VG](https://stacks.math.columbia.edu/tag/05VG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open AlgebraicGeometry.BigFppfOver
open FourierMukai.CategoricalPreliminaries FourierMukai.Equivalence FourierMukai.Mates

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- If the unit of an adjunction `F ⊣ G` is invertible at `X` and `Y ≅ F(X)`, then `X ≅ G(Y)`, and
the counit is invertible at `Y`. -/
private theorem nonempty_iso_and_isIso_counit_app {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X : C} {Y : D} (e : Y ≅ F.obj X)
    (_ : IsIso (adj.unit.app X)) : Nonempty (X ≅ G.obj Y) ∧ IsIso (adj.counit.app Y) := by
  have : IsIso (adj.counit.app (F.obj X)) :=
    IsIso.of_isIso_fac_left (adj.left_triangle_components X)
  exact ⟨⟨asIso (adj.unit.app X) ≪≫ G.mapIso e.symm⟩,
    (NatTrans.isIso_app_iff_of_iso adj.counit e).2 this⟩

/-! ### Quasi-coherent modules -/

/-- The functor `(ε_X)_*` from the modules on the small étale site of a scheme `X` to the
`𝒪_X`-modules: AxiomMath's `representedZariskiDirectImageSchemeModules`. -/
def schemeRestrictionModule :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T)) ⥤
      ((toScheme B S hS).obj T).Modules :=
  representedZariskiDirectImageSchemeModules B S hS T

/-- The adjunction `ε_X^* ⊣ (ε_X)_*`, AxiomMath's `representedAssociatedModuleZariskiAdjunction`. -/
def schemeAssociatedModuleAdjunction : schemeAssociatedModule T ⊣ schemeRestrictionModule T :=
  representedAssociatedModuleZariskiAdjunction B S hS T

/-- The functor `ε_X^*` restricts to an equivalence from the quasi-coherent modules on `X_Zar` to
the quasi-coherent modules on `X`: AxiomMath's `representedQuasicoherentSchemeEquivalence`
([Stacks, Tag 03DX]). -/
theorem isEquivalenceOn_qcoh_schemeAssociatedModule :
    IsEquivalenceOn (SheafOfModules.isQuasicoherent ((toScheme B S hS).obj T).ringCatSheaf)
      (qcoh (schemeSpace T)) (schemeAssociatedModule T) := by
  refine isEquivalenceOn_of_fullyFaithfulOn (fullyFaithfulOn_of_bijective
    (fun F hF ↦ isQuasicoherentOnSite_representedAssociatedModule B S hS T
      (schemeSpace T).property F hF)
    fun F G hF hG ↦ bijective_representedAssociatedModule_map B S hS T
      (schemeSpace T).property F G) fun M hM ↦ ?_
  obtain ⟨F, hF, ⟨e⟩⟩ :=
    exists_isQuasicoherent_iso_representedAssociatedModule_of_isQuasicoherentOnSite B S hS T M hM
  exact ⟨F, hF, ⟨e.symm⟩⟩

/-- **Lemma 2.5** (`lem:sites-comparison`), (2), the equivalence: the functor `ε_X^*` restricts to
an equivalence from the quasi-coherent modules on `X_Zar` to those on `X`, and `(ε_X)_*` is a
quasi-inverse: it preserves quasi-coherence, and the unit and the counit of `ε_X^* ⊣ (ε_X)_*` are
isomorphisms on quasi-coherent modules.

Source statement: "The functor $\varepsilon_X^\ast$ is an equivalence from the quasi-coherent
modules on $X_{\textrm{Zar}}$ to the quasi-coherent modules on $X$. Its quasi-inverse is
$(\varepsilon_X)_\ast$. [...]" -/
@[paper Lan26m "lem:sites-comparison-modules"]
theorem isEquivalenceOn_qcoh_and_isIso_unit_and_isIso_counit :
    IsEquivalenceOn (SheafOfModules.isQuasicoherent ((toScheme B S hS).obj T).ringCatSheaf)
        (qcoh (schemeSpace T)) (schemeAssociatedModule T) ∧
      (∀ M, qcoh (schemeSpace T) M → ((schemeRestrictionModule T).obj M).IsQuasicoherent) ∧
      (∀ F : ((toScheme B S hS).obj T).Modules, F.IsQuasicoherent →
        IsIso ((schemeAssociatedModuleAdjunction T).unit.app F)) ∧
      ∀ M, qcoh (schemeSpace T) M → IsIso ((schemeAssociatedModuleAdjunction T).counit.app M) := by
  have h := isEquivalenceOn_qcoh_schemeAssociatedModule T
  have hu (F : ((toScheme B S hS).obj T).Modules) (hF : F.IsQuasicoherent) :
      IsIso ((schemeAssociatedModuleAdjunction T).unit.app F) :=
    isIso_representedAssociatedModuleZariskiAdjunction_unit_app B S hS T F hF
  refine ⟨h, fun M hM ↦ ?_, hu, fun M hM ↦ ?_⟩
  · obtain ⟨F, hF, ⟨e⟩⟩ := h.exists_iso hM
    obtain ⟨⟨i⟩, -⟩ := nonempty_iso_and_isIso_counit_app (schemeAssociatedModuleAdjunction T) e
      (hu F hF)
    exact (SheafOfModules.isQuasicoherent _).prop_of_iso i hF
  · obtain ⟨F, hF, ⟨e⟩⟩ := h.exists_iso hM
    exact (nonempty_iso_and_isIso_counit_app (schemeAssociatedModuleAdjunction T) e (hu F hF)).2

/-- The object of the small étale site of a scheme `X` given by an étale morphism `φ : U ⟶ X` of
schemes. -/
def etaleSiteObject {T V : BigFppfOver B S hS} (φ : V ⟶ T)
    (hφ : Etale ((toScheme B S hS).map φ)) : SmallEtale B S hS (schemeSpace T).1 :=
  ⟨CostructuredArrow.mk (yoneda.map φ),
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 (etale_yoneda B S hS φ hφ)⟩

/-- The morphism of the small étale site of `X` given by a morphism `U' ⟶ U` over `X`. -/
def etaleSiteHom {T V V' : BigFppfOver B S hS} {φ : V ⟶ T} {φ' : V' ⟶ T}
    (hφ : Etale ((toScheme B S hS).map φ)) (hφ' : Etale ((toScheme B S hS).map φ')) (g : V' ⟶ V)
    (hg : g ≫ φ = φ') : etaleSiteObject φ' hφ' ⟶ etaleSiteObject φ hφ :=
  ObjectProperty.homMk (CostructuredArrow.homMk g (by
    change yoneda.map g ≫ yoneda.map φ = yoneda.map φ'
    rw [← Functor.map_comp, hg]))

/-- The morphism of schemes over `X` underlying a morphism `U' ⟶ U` over `X`. -/
def schemeOverHom {T V V' : BigFppfOver B S hS} {φ : V ⟶ T} {φ' : V' ⟶ T} (g : V' ⟶ V)
    (hg : g ≫ φ = φ') :
    Over.mk ((toScheme B S hS).map φ') ⟶ Over.mk ((toScheme B S hS).map φ) :=
  Over.homMk ((toScheme B S hS).map g) (by simp [← hg])

/-- The restriction `Γ(U, φ^*F) ⟶ Γ(U', φ'^*F)` along a morphism `g : U' ⟶ U` over `X`, the
pullback of sections along `g` and the isomorphism `g^*φ^*F ≅ φ'^*F`: AxiomMath's
`pullbackSectionsMap`. -/
def pullbackSectionsRestriction {T V V' : BigFppfOver B S hS}
    (F : ((toScheme B S hS).obj T).Modules) {φ : V ⟶ T} {φ' : V' ⟶ T} (g : V' ⟶ V)
    (hg : g ≫ φ = φ') :
    Γ((Scheme.Modules.pullback ((toScheme B S hS).map φ)).obj F, ⊤) ⟶
      Γ((Scheme.Modules.pullback ((toScheme B S hS).map φ')).obj F, ⊤) :=
  pullbackSectionsMap (X := Over.mk ((toScheme B S hS).map φ'))
    (Y := Over.mk ((toScheme B S hS).map φ)) F (schemeOverHom g hg)

/-- The functor from the small étale site of `h_X` to the schemes over `X`. -/
private abbrev siteToOver :
    SmallEtale B S hS (schemeSpace T).1 ⥤ Over ((toScheme B S hS).obj T) :=
  (representedSmallEtaleEquivalence B S hS T).functor ⋙
    _root_.AlgebraicGeometry.SmallEtale.toOver (associatedBigEtaleSite B)
      ((toScheme B S hS).obj T) T.left.property

/-- The scheme over `X` underlying the object `φ : U ⟶ X` of the small étale site is `φ`. -/
private def siteToOverObjIso {T V : BigFppfOver B S hS} (φ : V ⟶ T)
    (hφ : Etale ((toScheme B S hS).map φ)) :
    (siteToOver T).obj (etaleSiteObject φ hφ) ≅ Over.mk ((toScheme B S hS).map φ) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (toScheme B S hS).map φ = (toScheme B S hS).map (yonedaEquiv (yoneda.map φ))
    rw [yonedaEquiv_yoneda_map, Category.id_comp])

/-- The identifications `siteToOverObjIso` are natural in `U`. -/
private theorem inv_comp_siteToOver_map {T V V' : BigFppfOver B S hS} {φ : V ⟶ T} {φ' : V' ⟶ T}
    (hφ : Etale ((toScheme B S hS).map φ)) (hφ' : Etale ((toScheme B S hS).map φ')) (g : V' ⟶ V)
    (hg : g ≫ φ = φ') :
    (siteToOverObjIso φ' hφ').inv ≫ (siteToOver T).map (etaleSiteHom hφ hφ' g hg) =
      schemeOverHom g hg ≫ (siteToOverObjIso φ hφ).inv := by
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (toScheme B S hS).map g = (toScheme B S hS).map g ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]

/-- The functions on the object `φ : U ⟶ X` of the small étale site of `X` are `Γ(U, 𝒪_U)`. -/
def etaleSiteObjectFunctions {T V : BigFppfOver B S hS} (φ : V ⟶ T)
    (hφ : Etale ((toScheme B S hS).map φ)) :
    Γ((toScheme B S hS).obj V, ⊤) ≃+*
      (ringedToposStructureRingSheaf B S hS (schemeSpace T)).obj.obj (op (etaleSiteObject φ hφ)) :=
  RingEquiv.refl _

/-- A presheaf on the small étale site of `X` isomorphic to the restriction of the presheaf
`(φ : U ⟶ X) ↦ Γ(U, φ^*F)` has the values `Γ(U, φ^*F)`. -/
private def sectionsIso {F : ((toScheme B S hS).obj T).Modules}
    (P : PullbackSectionsPresheaf ((toScheme B S hS).obj T) F)
    {M : (SmallEtale B S hS (schemeSpace T).1)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (a : M ≅ (siteToOver T).op ⋙ P.functor) {V : BigFppfOver B S hS} (φ : V ⟶ T)
    (hφ : Etale ((toScheme B S hS).map φ)) :
    M.obj (op (etaleSiteObject φ hφ)) ≅
      Γ((Scheme.Modules.pullback ((toScheme B S hS).map φ)).obj F, ⊤) :=
  a.app (op (etaleSiteObject φ hφ)) ≪≫ P.functor.mapIso (siteToOverObjIso φ hφ).symm.op ≪≫
    P.objIso (op (Over.mk ((toScheme B S hS).map φ)))

/-- The isomorphisms `sectionsIso` are compatible with the restrictions. -/
private theorem map_comp_sectionsIso_hom {F : ((toScheme B S hS).obj T).Modules}
    (P : PullbackSectionsPresheaf ((toScheme B S hS).obj T) F)
    {M : (SmallEtale B S hS (schemeSpace T).1)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (a : M ≅ (siteToOver T).op ⋙ P.functor) {V V' : BigFppfOver B S hS} {φ : V ⟶ T} {φ' : V' ⟶ T}
    (hφ : Etale ((toScheme B S hS).map φ)) (hφ' : Etale ((toScheme B S hS).map φ')) (g : V' ⟶ V)
    (hg : g ≫ φ = φ') :
    M.map (etaleSiteHom hφ hφ' g hg).op ≫ (sectionsIso T P a φ' hφ').hom =
      (sectionsIso T P a φ hφ).hom ≫ pullbackSectionsRestriction F g hg := by
  have h : P.functor.map ((siteToOver T).map (etaleSiteHom hφ hφ' g hg)).op ≫
      P.functor.map (siteToOverObjIso φ' hφ').inv.op =
        P.functor.map (siteToOverObjIso φ hφ).inv.op ≫ P.functor.map (schemeOverHom g hg).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      inv_comp_siteToOver_map hφ hφ' g hg]
  have h' := P.map_objIso (schemeOverHom g hg).op
  rw [Iso.inv_comp_eq] at h'
  have ha := a.hom.naturality (etaleSiteHom hφ hφ' g hg).op
  simp only [sectionsIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
    Category.assoc]
  rw [reassoc_of% ha]
  exact congrArg (a.hom.app _ ≫ ·) ((reassoc_of% h) _ |>.trans (congrArg (_ ≫ ·) h'))

/-- The presheaf of abelian groups underlying `ε_X^*F` is `(φ : U ⟶ X) ↦ Γ(U, φ^*F)`. -/
private def schemeAssociatedModulePresheafIso (F : ((toScheme B S hS).obj T).Modules)
    [F.IsQuasicoherent] : ((schemeAssociatedModule T).obj F).val.presheaf ≅
      (siteToOver T).op ⋙ (quasiCoherentPresheaf ((toScheme B S hS).obj T) F).functor :=
  Functor.isoWhiskerLeft (representedSmallEtaleEquivalence B S hS T).functor.op
      (_root_.AlgebraicGeometry.SmallEtale.associatedModulePresheafIso' (associatedBigEtaleSite B)
        ((toScheme B S hS).obj T) T.left.property F) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Functor.opComp _ _).symm _

/-- The restrictions of the presheaf `(T ⟶ X) ↦ Γ(T, T^*F)` are the pullbacks of sections. -/
private theorem map_comp_objIso_hom {X : Scheme.{u}} {F : X.Modules}
    (P : PullbackSectionsPresheaf X F) {W W' : (Over X)ᵒᵖ} (g : W ⟶ W') :
    P.functor.map g ≫ (P.objIso W').hom = (P.objIso W).hom ≫ pullbackSectionsMap F g.unop := by
  rw [← P.map_objIso g, Iso.hom_inv_id_assoc]

/-- The isomorphisms between the sections of `ε_X^*F` on `U` and `Γ(U, φ^*F)` are linear over
`Γ(U, 𝒪_U)`. -/
private theorem sectionsIso_hom_smul (F : ((toScheme B S hS).obj T).Modules) [F.IsQuasicoherent]
    {V : BigFppfOver B S hS} (φ : V ⟶ T) (hφ : Etale ((toScheme B S hS).map φ))
    (r : Γ((toScheme B S hS).obj V, ⊤))
    (x : ((schemeAssociatedModule T).obj F).val.obj (op (etaleSiteObject φ hφ))) :
    (sectionsIso T _ (schemeAssociatedModulePresheafIso T F) φ hφ).hom
        (etaleSiteObjectFunctions φ hφ r • x) =
      r • (sectionsIso T _ (schemeAssociatedModulePresheafIso T F) φ hφ).hom x := by
  let P := quasiCoherentPresheaf ((toScheme B S hS).obj T) F
  let W := (siteToOver T).obj (etaleSiteObject φ hφ)
  let y := ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleIsoSectionsSheaf
    (associatedBigEtaleSite B) ((toScheme B S hS).obj T) T.left.property F).hom.val.app
      (op ((representedSmallEtaleEquivalence B S hS T).functor.obj (etaleSiteObject φ hφ)))).hom
  let z (x : ((schemeAssociatedModule T).obj F).val.obj (op (etaleSiteObject φ hφ))) :
    Γ((Scheme.Modules.pullback W.hom).obj F, ⊤) := (P.objIso (op W)).hom (y x)
  let g := (siteToOverObjIso φ hφ).inv
  let r' : Γ(W.left, ⊤) := r
  have h₀ (x) : (sectionsIso T P (schemeAssociatedModulePresheafIso T F) φ hφ).hom x =
      pullbackSectionsMap F g (z x) := by
    have h : (schemeAssociatedModulePresheafIso T F).hom.app (op (etaleSiteObject φ hφ)) x = y x :=
      congrArg (fun k ↦ k (y x)) (P.functor.map_id (op W))
    exact (congrArg (P.functor.map g.op ≫ (P.objIso _).hom) h).trans
      (congrArg (fun k ↦ k (y x)) (map_comp_objIso_hom P g.op))
  have h₁ : z (etaleSiteObjectFunctions φ hφ r • x) = r' • z x :=
    (congrArg (P.objIso (op W)).hom (y.map_smul _ x)).trans
      (((P.objIso (op W)).addCommGroupIsoToAddEquiv.linearEquiv _).map_smul r' (y x))
  have h₂ : g.left.appTop r' = r :=
    congrArg (fun a ↦ a.hom r) (Scheme.Hom.id_appTop (X := (toScheme B S hS).obj V))
  exact (h₀ _).trans <| (congrArg (pullbackSectionsMap F g) h₁).trans <|
    (pullbackSectionsMap_smul F g r' (z x)).trans <|
      (congrArg (· • pullbackSectionsMap F g (z x)) h₂).trans (congrArg (r • ·) (h₀ x)).symm

/-- **Lemma 2.5** (`lem:sites-comparison`), (2), sections: for a quasi-coherent module `F` on
`X_Zar`, the value of `ε_X^*F` on an étale morphism `φ : U ⟶ X` is `Γ(U, φ_Zar^*F)`, compatibly with
the restriction along the morphisms `U' ⟶ U` over `X` and with the multiplication by functions on
`U`.

Source statement: "For a quasi-coherent module $\mathcal{F}$ on $X_{\textrm{Zar}}$, the value of
$\varepsilon_X^\ast\mathcal{F}$ on an étale morphism $\varphi\colon U \to X$ from a scheme is
$\Gamma(U, \varphi_{\textrm{Zar}}^\ast\mathcal{F})$." -/
@[paper Lan26m "lem:sites-comparison-modules" "(sections)"]
theorem exists_schemeAssociatedModule_sections_iso (F : ((toScheme B S hS).obj T).Modules)
    [F.IsQuasicoherent] :
    ∃ e : ∀ (V : BigFppfOver B S hS) (φ : V ⟶ T) (hφ : Etale ((toScheme B S hS).map φ)),
      ((schemeAssociatedModule T).obj F).val.presheaf.obj (op (etaleSiteObject φ hφ)) ≅
        Γ((Scheme.Modules.pullback ((toScheme B S hS).map φ)).obj F, ⊤),
      (∀ (V V' : BigFppfOver B S hS) (φ : V ⟶ T) (φ' : V' ⟶ T)
        (hφ : Etale ((toScheme B S hS).map φ)) (hφ' : Etale ((toScheme B S hS).map φ'))
        (g : V' ⟶ V) (hg : g ≫ φ = φ'),
        ((schemeAssociatedModule T).obj F).val.presheaf.map (etaleSiteHom hφ hφ' g hg).op ≫
            (e V' φ' hφ').hom =
          (e V φ hφ).hom ≫ pullbackSectionsRestriction F g hg) ∧
      ∀ (V : BigFppfOver B S hS) (φ : V ⟶ T) (hφ : Etale ((toScheme B S hS).map φ))
        (r : Γ((toScheme B S hS).obj V, ⊤))
        (x : ((schemeAssociatedModule T).obj F).val.obj (op (etaleSiteObject φ hφ))),
        (e V φ hφ).hom (etaleSiteObjectFunctions φ hφ r • x) = r • (e V φ hφ).hom x :=
  ⟨fun _ φ hφ ↦ sectionsIso T _ (schemeAssociatedModulePresheafIso T F) φ hφ,
    fun _ _ _ _ hφ hφ' g hg ↦ map_comp_sectionsIso_hom T _ _ hφ hφ' g hg,
    fun _ φ hφ ↦ sectionsIso_hom_smul T F φ hφ⟩

/-! ### Coherent modules -/

variable [IsLocallyNoetherian ((toScheme B S hS).obj T)]

/-- **Lemma 2.5** (`lem:sites-comparison`), (2), coherence: for `X` locally Noetherian, a
quasi-coherent module `F` on `X_Zar` is coherent if and only if `ε_X^*F` is coherent. This is
AxiomMath's `isCoherent_representedQuasicoherentSchemeEquivalence_iff` ([Stacks, Tag 05VG]).

Source statement: "If $X$ is locally Noetherian, then [...] $\mathcal{F}$ is coherent if, and only
if, $\varepsilon_X^\ast\mathcal{F}$ is coherent." -/
@[paper Lan26m "lem:sites-comparison-modules" "(coherence)"]
theorem isCoherent_iff_coh_schemeAssociatedModule (F : ((toScheme B S hS).obj T).Modules)
    (hF : F.IsQuasicoherent) :
    F.IsCoherent ↔ coh (schemeSpace T) ((schemeAssociatedModule T).obj F) :=
  ((Duality.coh_iff_isCoherent _ _).trans
    (isCoherent_representedQuasicoherentSchemeEquivalence_iff B S hS T ⟨F, hF⟩)).symm

/-- **Lemma 2.5** (`lem:sites-comparison`), (2), complexes: for `X` locally Noetherian, `Lε_X^*`
restricts to equivalences `D^-_coh(X_Zar) ⥤ D^-_coh(X)` and `D^b_coh(X_Zar) ⥤ D^b_coh(X)`, for the
complexes with coherent cohomology sheaves that are bounded above, respectively bounded.

Source statement: "If $X$ is locally Noetherian, then $\mathbf{L}\varepsilon_X^\ast$ restricts to
equivalences between the categories $D^-_{\operatorname{coh}}$ and between the categories
$D^b_{\operatorname{coh}}$, [...]" -/
@[paper Lan26m "lem:sites-comparison-modules" "(complexes)"]
theorem isEquivalenceOn_dminusCoh_and_boundedCoh :
    IsEquivalenceOn (DerivedCategoryB.derivedCategoryBMinus
        fun F : ((toScheme B S hS).obj T).Modules ↦ F.IsCoherent)
      (DminusCoh (schemeSpace T)) (schemeAssociated T) ∧
    IsEquivalenceOn (DerivedCategoryB.derivedCategoryBBounded
        fun F : ((toScheme B S hS).obj T).Modules ↦ F.IsCoherent)
      (DerivedCategoryB.derivedCategoryBBounded (coh (schemeSpace T))) (schemeAssociated T) := by
  have hzero (E : DerivedCategory ((toScheme B S hS).obj T).Modules)
      (hE : Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T) E) (n : ℤ) :
      IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS (schemeSpace T).1
        (schemeSpace T).2) n).obj ((schemeAssociated T).obj E)) ↔
        IsZero ((DerivedCategory.homologyFunctor ((toScheme B S hS).obj T).Modules n).obj E) :=
    have : ((DerivedCategory.homologyFunctor ((toScheme B S hS).obj T).Modules n).obj
      E).IsQuasicoherent := hE n
    ((schemeAssociatedHomologyIso T n).app E).isZero_iff.trans
      (isZero_representedAssociatedModule_iff B S hS T _)
  have := (DirectImageLocalization.isWeakSerre_coh (schemeSpace T)).isClosedUnderIsomorphisms
  have hcoh (E : DerivedCategory ((toScheme B S hS).obj T).Modules)
      (hE : Stacks.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T) E) (n : ℤ) :
      coh (schemeSpace T) ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS
        (schemeSpace T).1 (schemeSpace T).2) n).obj ((schemeAssociated T).obj E)) ↔
        ((DerivedCategory.homologyFunctor ((toScheme B S hS).obj T).Modules n).obj
          E).IsCoherent :=
    ((coh (schemeSpace T)).prop_iff_of_iso ((schemeAssociatedHomologyIso T n).app E)).trans
      (isCoherent_iff_coh_schemeAssociatedModule T _ (hE n)).symm
  have h := (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit T).1
  have hle := derivedCategoryB_isCoherent_le_isQuasicoherent ((toScheme B S hS).obj T)
  have : (DerivedCategoryB.derivedCategoryBBounded
      (coh (schemeSpace T))).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (DirectImageLocalization.isWeakSerre_coh _)
  refine ⟨isEquivalenceOn_of_le h (fun E hE ↦ hle E hE.2) (fun E hE n ↦ (hE.2 n).1)
    fun E hE ↦ ?_, isEquivalenceOn_of_le h (fun E hE ↦ hle E hE.2) (fun E hE n ↦ (hE.2 n).1)
    fun E hE ↦ ?_⟩
  · exact and_congr (exists_congr fun _ ↦ forall₂_congr fun n _ ↦ (hzero E hE n).symm)
      (forall_congr' fun n ↦ (hcoh E hE n).symm)
  · exact and_congr (and_congr
      (exists_congr fun _ ↦ forall₂_congr fun n _ ↦ (hzero E hE n).symm)
      (exists_congr fun _ ↦ forall₂_congr fun n _ ↦ (hzero E hE n).symm))
      (forall_congr' fun n ↦ (hcoh E hE n).symm)

end FourierMukai.AlgebraicSpace

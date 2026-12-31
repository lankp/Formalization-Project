/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackSections/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Sections of the pullback of a quasi-coherent module over an affine open

Let `f : Y ⟶ X` be a morphism of schemes, `F` a quasi-coherent module on `X`, and `U` and `V ≤ f⁻¹U`
affine opens of `X` and `Y`.  Then `Γ(Y, V) ⊗_{Γ(X, U)} Γ(F, U) ≅ Γ(f^*F, V)`, and `1 ⊗ a`
corresponds to the pullback of the section `a`.

## Main definitions

* `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso`: this isomorphism
* `AlgebraicGeometry.quasicoherentPullbackSectionsIso`: the case of affine schemes and global
  sections
* `AlgebraicGeometry.Scheme.Modules.pullbackSection`: the pullback of a section over `U` to a
  section over an open `V ≤ f⁻¹U`
* `AlgebraicGeometry.Scheme.Modules.sectionsLinearMap`: the map on sections over an open that a
  morphism of modules induces, as a linear map

## Main results

* `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso_one_tmul`,
  `AlgebraicGeometry.quasicoherentPullbackSectionsIso_hom_one_tmul`: the images of `1 ⊗ a`
* `AlgebraicGeometry.Scheme.Modules.pullbackSection_naturality`, `pullbackSection_comp`,
  `pullbackSection_congr`: the pullback of sections is natural and compatible with composition.
* `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection`: along an open
  immersion the pullback of a section is its restriction.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- The pullback of a section: a section of `F` over `U` becomes, through the unit of
`f^* ⊣ f_*`, a section of `f^*F` over `f⁻¹U`, and is restricted here to an open `V ≤ f⁻¹U`. -/
def pullbackSection {X Y : Scheme.{u}} (f : Y ⟶ X)
    (F : X.Modules) (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (a : F.val.obj (op U)) : ((Scheme.Modules.pullback f).obj F).val.obj (op V) :=
  ((Scheme.Modules.pullback f).obj F).val.map (homOfLE h).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val.app (op U) a)

/-- The unit of `f^* ⊣ f_*` is natural, read on sections over an open of the target. -/
theorem unit_app_val_app_naturality {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F G : X.Modules} (t : F ⟶ G) (U : X.Opens) (a : F.val.obj (op U)) :
    ((Scheme.Modules.pullback f).map t).val.app (op (f ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val.app (op U) a) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).val.app (op U)
        (t.val.app (op U) a) :=
  (congrArg (fun q : F ⟶ (Scheme.Modules.pushforward f).obj
    ((Scheme.Modules.pullback f).obj G) ↦ q.val.app (op U) a)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality t)).symm

/-- Pulling a section back is natural in the module. -/
theorem pullbackSection_naturality {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F G : X.Modules} (t : F ⟶ G) (U : X.Opens) (V : Y.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (a : F.val.obj (op U)) :
    ((Scheme.Modules.pullback f).map t).val.app (op V) (pullbackSection f F U V h a) =
      pullbackSection f G U V h (t.val.app (op U) a) :=
  (PresheafOfModules.naturality_apply ((Scheme.Modules.pullback f).map t).val
      (homOfLE h).op _).trans
    (congrArg (ConcreteCategory.hom
      (((Scheme.Modules.pullback f).obj G).val.map (homOfLE h).op))
      (unit_app_val_app_naturality f t U a))

/-- A morphism of modules is inverted by its inverse on sections. -/
private theorem inv_app_eq_iff {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (V : X.Opens)
    (x : M.val.obj (op V)) (y : N.val.obj (op V)) :
    e.inv.val.app (op V) y = x ↔ e.hom.val.app (op V) x = y := by
  constructor
  · rintro rfl
    exact congrArg (fun t ↦ t.val.app (op V) y) e.inv_hom_id
  · rintro rfl
    exact congrArg (fun t ↦ t.val.app (op V) x) e.hom_inv_id

/-- Restriction maps of the presheaf of a module compose, whatever the morphism `h` is called. -/
private theorem presheaf_map_map_apply {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (f : op U ⟶ op V) (g : op V ⟶ op W) (h : op U ⟶ op W) (a : M.presheaf.obj (op U)) :
    M.presheaf.map g (M.presheaf.map f a) = M.presheaf.map h a := by
  obtain rfl : h = f ≫ g := Subsingleton.elim _ _
  rw [Functor.map_comp, ConcreteCategory.comp_apply]

/-- The unit of `f^* ⊣ f_*` for a composite, read on sections: the comparison
`(f ≫ g)^* ⟶ f^* ∘ g^*` carries the unit of the composite to the composite of the units. -/
theorem pullbackComp_inv_unit {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (U : Z.Opens)
    (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).val.app (op ((f ≫ g) ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M).val.app
          (op U) a) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj M)).val.app (op (g ⁻¹ᵁ U))
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) a) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  exact (congrArg (fun t ↦ t.val.app (op U) a) h).symm

/-- Pulling a section back along a composite is pulling it back twice. -/
theorem pullbackSection_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (W : Y.Opens) (V : X.Opens)
    (hg : W ≤ g ⁻¹ᵁ U) (hf : V ≤ f ⁻¹ᵁ W) (h : V ≤ (f ≫ g) ⁻¹ᵁ U)
    (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).val.app (op V)
        (pullbackSection f ((Scheme.Modules.pullback g).obj M) W V hf
          (pullbackSection g M U W hg a)) =
      pullbackSection (f ≫ g) M U V h a := by
  refine (inv_app_eq_iff ((Scheme.Modules.pullbackComp f g).app M) _ _ _).1 ?_
  symm
  have hnat₁ := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackComp f g).inv.app M).val (homOfLE h).op
    (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M).val.app (op U) a)
  have hnat₂ := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.pullback g).obj M)).val (homOfLE hg).op
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) a)
  dsimp only [Functor.id_obj] at hnat₂
  unfold pullbackSection
  rw [Iso.app_inv, hnat₁, pullbackComp_inv_unit, hnat₂]
  change ConcreteCategory.hom (((Scheme.Modules.pullback f).obj
      ((Scheme.Modules.pullback g).obj M)).val.map (homOfLE hf).op)
    (ConcreteCategory.hom (((Scheme.Modules.pullback f).obj
      ((Scheme.Modules.pullback g).obj M)).val.map
        ((Opens.map f.base).map (homOfLE hg)).op) _) = _
  refine (PresheafOfModules.map_comp_apply
    (((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)).val)
    ((Opens.map f.base).map (homOfLE hg)).op (homOfLE hf).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj M)).val.app (op (g ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
        (op U) a))).symm.trans ?_
  congr 2

/-- Pulling a section back is compatible with transport along an equality of morphisms. -/
theorem pullbackSection_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (M : Y.Modules) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackCongr hfg).hom.app M).val.app (op V)
      (pullbackSection f M U V hf a) = pullbackSection g M U V hg a := by
  subst g
  rfl

/-- Over the whole preimage of the whole space the pullback of a section is just the image of
the section under the unit of `f^* ⊣ f_*`. -/
theorem pullbackSection_top {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ (⊤ : X.Opens)) (a : M.val.obj (op (⊤ : X.Opens))) :
    pullbackSection f M ⊤ ⊤ h a =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) a := by
  exact congrArg (fun g : ((Scheme.Modules.pullback f).obj M).presheaf.obj (op ⊤) ⟶ _ ↦ g
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) a))
    (((Scheme.Modules.pullback f).obj M).presheaf.map_id (op ⊤))

/-- Along an open immersion the comparison of the restriction with the pullback carries the
unit of `f^* ⊣ f_*` to the restriction map. -/
theorem restrictFunctorIsoPullback_inv_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : Y.Modules) (U : Y.Opens) (a : M.val.obj (op U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app M).val.app (op (f ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) a) =
      M.val.map (homOfLE (f.image_preimage_le U)).op a := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) M
  have hh := congrArg (fun t ↦ t ≫ (Scheme.Modules.pushforward f).map
    ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app M)) h
  simp only [Scheme.Modules.restrictFunctorIsoPullback, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app] at hh
  exact (congrArg (fun t ↦ t.val.app (op U) a) hh).symm

/-- Along an open immersion, pulling a section back and comparing with the restriction gives
the restriction of the section. -/
theorem restrictFunctorIsoPullback_inv_pullbackSection {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : Y.Modules) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (h' : f ''ᵁ V ≤ U) (a : M.val.obj (op U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app M).val.app (op V)
      (pullbackSection f M U V h a) = M.val.map (homOfLE h').op a := by
  have hnat := PresheafOfModules.naturality_apply
    ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app M).val (homOfLE h).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) a)
  unfold pullbackSection
  rw [hnat, restrictFunctorIsoPullback_inv_unit]
  change (M.restrict f).presheaf.map (homOfLE h).op
    (M.presheaf.map (homOfLE (f.image_preimage_le U)).op a) =
      M.presheaf.map (homOfLE h').op a
  rw [Scheme.Modules.restrict_map]
  exact presheaf_map_map_apply M _ _ _ a

/-- The map on sections over an open induced by a morphism of modules, as a linear map over the
ring of functions on that open. -/
def sectionsLinearMap {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) where
  toFun := φ.app U
  map_add' _ _ := map_add _ _ _
  map_smul' r x := Hom.app_smul φ r x

/-- The value of `sectionsLinearMap φ U` at a section. -/
@[simp]
lemma sectionsLinearMap_apply {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (x : Γ(M, U)) : sectionsLinearMap φ U x = φ.app U x := rfl

end Scheme.Modules

/-- `AlgebraicGeometry.affineSectionsLinearEquiv` is the transport along the equality
`hU.fromSpec ''ᵁ ⊤ = U`; `Scheme.Modules.restrictAppIso` is the identity. -/
theorem affineSectionsLinearEquiv_eq_map {X : Scheme.{u}} (M : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U)
    (he : hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U)
    (t : Γ(M.restrict hU.fromSpec, ⊤)) :
    affineSectionsLinearEquiv M hU t = M.presheaf.map (eqToHom he.symm).op t :=
  affineSectionsLinearEquiv_apply ..

/-- The affine comparison of sections undoes the pullback of a section along `hU.fromSpec`. -/
theorem affineSectionsLinearEquiv_pullbackSection {X : Scheme.{u}} (M : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U)
    (h : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U)
    (a : M.val.obj (op U)) :
    affineSectionsLinearEquiv M hU
      (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app M).val.app (op ⊤)
        (Scheme.Modules.pullbackSection hU.fromSpec M U ⊤ h a)) = a := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have he : hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have h₁ := Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection
    hU.fromSpec M U ⊤ h he.le a
  have h₂ := affineSectionsLinearEquiv_eq_map M hU he
    (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app M).val.app (op ⊤)
      (Scheme.Modules.pullbackSection hU.fromSpec M U ⊤ h a))
  rw [h₂, h₁]
  exact (Scheme.Modules.presheaf_map_map_apply M _ _ (𝟙 _) a).trans
    (congrArg (fun g : M.presheaf.obj (op U) ⟶ _ ↦ g a) (M.presheaf.map_id (op U)))

/-- Along `hU.fromSpec`, the comparison of the restriction with the pullback carries a section
to the pullback of the corresponding section over `U`. -/
theorem restrictFunctorIsoPullback_hom_app_pullbackSection {X : Scheme.{u}}
    (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (h : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U)
    (t : Γ(M.restrict hU.fromSpec, ⊤)) :
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app M).val.app (op ⊤) t =
      Scheme.Modules.pullbackSection hU.fromSpec M U ⊤ h
        (affineSectionsLinearEquiv M hU t) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  refine (Scheme.Modules.inv_app_eq_iff
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app M) _ _ _).1
    ((affineSectionsLinearEquiv M hU).injective ?_)
  exact affineSectionsLinearEquiv_pullbackSection M hU h _

/-- For a ring map `φ : R ⟶ S` and a
quasi-coherent module `G` on `Spec R`, extending the scalars of the global sections of `G`
along `φ` gives the global sections of the pullback of `G` along `Spec φ`. -/
def quasicoherentPullbackSectionsIso (R S : CommRingCat.{u}) (φ : R ⟶ S)
    (G : (Spec R).Modules) [G.IsQuasicoherent] :
    (ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj G) ≅
      moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map φ)).obj G) :=
  let eG : tilde ((moduleSpecΓFunctor (R := R)).obj G) ≅ G :=
    @CategoryTheory.asIso (Spec R).Modules (inferInstance : Category (Spec R).Modules)
      _ _ (Scheme.Modules.fromTildeΓ G)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent G)
  (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj
      ((moduleSpecΓFunctor (R := R)).obj G))) ≪≫
    (moduleSpecΓFunctor (R := S)).mapIso
      ((Scheme.Modules.pullback (Spec.map φ)).mapIso eG.symm ≪≫
        (pullbackTildeIso R S φ).app ((moduleSpecΓFunctor (R := R)).obj G)).symm

/-- `AlgebraicGeometry.quasicoherentPullbackSectionsIso` sends `1 ⊗ m`
to the image of `m` under the unit of `(Spec φ)^* ⊣ (Spec φ)_*`. -/
theorem quasicoherentPullbackSectionsIso_hom_one_tmul (R S : CommRingCat.{u})
    (φ : R ⟶ S) (G : (Spec R).Modules) [G.IsQuasicoherent]
    (m : (moduleSpecΓFunctor (R := R)).obj G) :
    (quasicoherentPullbackSectionsIso R S φ G).hom ((1 : S) ⊗ₜ[R, φ.hom] m) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app G).val.app
        (op ⊤) m := by
  let M := (moduleSpecΓFunctor (R := R)).obj G
  let u := (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit
  let eT := (pullbackTildeIso R S φ).app M
  have hT : (eT.inv.app ⊤)
      (tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj M) ⊤ ((1 : S) ⊗ₜ[R, φ.hom] m)) =
      (u.app (tilde M)).app ⊤ (tilde.toOpen M ⊤ m) := by
    refine (congrArg (eT.inv.app ⊤) (pullbackTildeIso_hom_app_unit_toOpen R S φ M m)).symm.trans ?_
    exact congrArg (fun q ↦ q.app ⊤ ((u.app (tilde M)).app ⊤ (tilde.toOpen M ⊤ m))) eT.hom_inv_id
  have hG : (Scheme.Modules.fromTildeΓ G).val.app (op ⊤) (tilde.toOpen M ⊤ m) = m :=
    congr($(tilde.adjunction.right_triangle_components (Y := G)).hom m)
  exact (congrArg (((Scheme.Modules.pullback (Spec.map φ)).map
      (Scheme.Modules.fromTildeΓ G)).app ⊤) hT).trans
    ((congr($(u.naturality (Scheme.Modules.fromTildeΓ G)).val.app (op ⊤)
      (tilde.toOpen M ⊤ m))).symm.trans (congrArg ((u.app G).val.app (op ⊤)) hG))

/-- The first step of the outer half of
`AlgebraicGeometry.affinePullbackSectionsBaseChangeIso`: the pullback to `Spec Γ(Y, V)` of the
restriction of `F` to `Spec Γ(X, U)` is the pullback along `hV.fromSpec` of `f^*F`. -/
def affinePullbackSectionsSquareIso
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) :
    (Scheme.Modules.pullback (Spec.map (f.appLE U V hVU))).obj (F.restrict hU.fromSpec) ≅
      (Scheme.Modules.pullback hV.fromSpec).obj ((Scheme.Modules.pullback f).obj F) :=
  haveI : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  haveI : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have hmaps : Spec.map (f.appLE U V hVU) ≫ hU.fromSpec = hV.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  (Scheme.Modules.pullback (Spec.map (f.appLE U V hVU))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app F) ≪≫
    (Scheme.Modules.pullbackComp (Spec.map (f.appLE U V hVU)) hU.fromSpec).app F ≪≫
    (Scheme.Modules.pullbackCongr hmaps).app F ≪≫
    ((Scheme.Modules.pullbackComp hV.fromSpec f).app F).symm

/-- The pullback to `Spec Γ(Y, V)` of a section of the restriction of `F` to `Spec Γ(X, U)` is the
pullback of the corresponding section over `U`. -/
private theorem pullbackSection_restrictFromSpec
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hVU : V ≤ f ⁻¹ᵁ U)
    (hg : (⊤ : (Spec Γ(Y, V)).Opens) ≤ Spec.map (f.appLE U V hVU) ⁻¹ᵁ ⊤)
    (hUtop : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U)
    (hcomp : (⊤ : (Spec Γ(Y, V)).Opens) ≤
      (Spec.map (f.appLE U V hVU) ≫ hU.fromSpec) ⁻¹ᵁ U)
    (t : Γ(F.restrict hU.fromSpec, ⊤)) :
    haveI : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    ((Scheme.Modules.pullbackComp (Spec.map (f.appLE U V hVU)) hU.fromSpec).hom.app F).val.app
        (op ⊤)
        (((Scheme.Modules.pullback (Spec.map (f.appLE U V hVU))).map
            ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app F)).val.app (op ⊤)
          (Scheme.Modules.pullbackSection (Spec.map (f.appLE U V hVU))
            (F.restrict hU.fromSpec) ⊤ ⊤ hg t)) =
      Scheme.Modules.pullbackSection (Spec.map (f.appLE U V hVU) ≫ hU.fromSpec) F U ⊤ hcomp
        (affineSectionsLinearEquiv F hU t) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  set bU := hU.fromSpec with hbU
  set g := Spec.map (f.appLE U V hVU) with hgdef
  set s := affineSectionsLinearEquiv F hU t with hs
  rw [Scheme.Modules.pullbackSection_naturality g
    ((Scheme.Modules.restrictFunctorIsoPullback bU).hom.app F) ⊤ ⊤ hg t]
  have hbUsec : ((Scheme.Modules.restrictFunctorIsoPullback bU).hom.app F).val.app (op ⊤) t =
      Scheme.Modules.pullbackSection bU F U ⊤ hUtop s :=
    restrictFunctorIsoPullback_hom_app_pullbackSection F hU hUtop t
  rw [hbUsec, Scheme.Modules.pullbackSection_comp g bU F U ⊤ ⊤ hUtop hg hcomp s]

/-- The pullback of a section along `Spec Γ(Y, V) ⟶ Y ⟶ X` is the pullback along `Spec Γ(Y, V) ⟶ Y`
of its pullback along `f`. -/
private theorem pullbackComp_inv_pullbackSection
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) {U : X.Opens}
    {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hVtop : (⊤ : (Spec Γ(Y, V)).Opens) ≤ hV.fromSpec ⁻¹ᵁ V)
    (hcomp' : (⊤ : (Spec Γ(Y, V)).Opens) ≤ (hV.fromSpec ≫ f) ⁻¹ᵁ U)
    (s : F.val.obj (op U)) :
    ((Scheme.Modules.pullbackComp hV.fromSpec f).inv.app F).val.app (op ⊤)
        (Scheme.Modules.pullbackSection (hV.fromSpec ≫ f) F U ⊤ hcomp' s) =
      Scheme.Modules.pullbackSection hV.fromSpec ((Scheme.Modules.pullback f).obj F) V ⊤ hVtop
        (Scheme.Modules.pullbackSection f F U V hVU s) := by
  exact (Scheme.Modules.inv_app_eq_iff ((Scheme.Modules.pullbackComp hV.fromSpec f).app F) _ _ _).2
    (Scheme.Modules.pullbackSection_comp hV.fromSpec f F U V ⊤ hVU hVtop hcomp' s)

/-- `AlgebraicGeometry.affinePullbackSectionsSquareIso` carries the pullback of a section of the
restriction of `F` to the pullback of the corresponding section of `f^*F`. -/
theorem affinePullbackSectionsSquareIso_hom_pullbackSection
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hg : (⊤ : (Spec Γ(Y, V)).Opens) ≤ Spec.map (f.appLE U V hVU) ⁻¹ᵁ ⊤)
    (hVtop : (⊤ : (Spec Γ(Y, V)).Opens) ≤ hV.fromSpec ⁻¹ᵁ V)
    (t : Γ(F.restrict hU.fromSpec, ⊤)) :
    (affinePullbackSectionsSquareIso f F hU hV hVU).hom.val.app (op ⊤)
        (Scheme.Modules.pullbackSection (Spec.map (f.appLE U V hVU))
          (F.restrict hU.fromSpec) ⊤ ⊤ hg t) =
      Scheme.Modules.pullbackSection hV.fromSpec ((Scheme.Modules.pullback f).obj F) V ⊤ hVtop
        (Scheme.Modules.pullbackSection f F U V hVU (affineSectionsLinearEquiv F hU t)) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  set bU := hU.fromSpec with hbU
  set bV := hV.fromSpec with hbV
  set g := Spec.map (f.appLE U V hVU) with hgdef
  have hmaps : g ≫ bU = bV ≫ f := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  have hUtop : (⊤ : (Spec Γ(X, U)).Opens) ≤ bU ⁻¹ᵁ U := by
    rw [hbU, hU.fromSpec_preimage_self]
  have hcomp : (⊤ : (Spec Γ(Y, V)).Opens) ≤ (g ≫ bU) ⁻¹ᵁ U := by
    simpa only [Scheme.Hom.comp_preimage] using
      (le_trans hg (Scheme.Hom.preimage_mono g hUtop))
  have hcomp' : (⊤ : (Spec Γ(Y, V)).Opens) ≤ (bV ≫ f) ⁻¹ᵁ U := by rw [← hmaps]; exact hcomp
  set s := affineSectionsLinearEquiv F hU t with hs
  change (((Scheme.Modules.pullbackComp bV f).app F).inv.val.app (op ⊤)
      (((Scheme.Modules.pullbackCongr hmaps).app F).hom.val.app (op ⊤)
      (((Scheme.Modules.pullbackComp g bU).app F).hom.val.app (op ⊤)
      (((Scheme.Modules.pullback g).map
        ((Scheme.Modules.restrictFunctorIsoPullback bU).app F).hom).val.app (op ⊤)
      (Scheme.Modules.pullbackSection g (F.restrict bU) ⊤ ⊤ hg t))))) = _
  simp only [Iso.app_hom, Iso.app_inv]
  rw [pullbackSection_restrictFromSpec f F hU hVU hg hUtop hcomp t,
    Scheme.Modules.pullbackSection_congr hmaps F U ⊤ hcomp hcomp' s,
    pullbackComp_inv_pullbackSection f F hV hVU hVtop hcomp' s]

/-- The outer half of `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso`: the sections of
the pullback to `Spec Γ(Y, V)` of the restriction of `F` to `Spec Γ(X, U)` are the sections of
`f^*F` over `V`. -/
def affinePullbackSectionsOuterIso
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) :
    (moduleSpecΓFunctor (R := CommRingCat.of Γ(Y, V))).obj
        ((Scheme.Modules.pullback (Spec.map (f.appLE U V hVU))).obj
          (F.restrict hU.fromSpec)) ≅
      ModuleCat.of Γ(Y, V) Γ((Scheme.Modules.pullback f).obj F, V) :=
  haveI : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  (moduleSpecΓFunctor (R := CommRingCat.of Γ(Y, V))).mapIso
      (affinePullbackSectionsSquareIso f F hU hV hVU) ≪≫
    (moduleSpecΓFunctor (R := CommRingCat.of Γ(Y, V))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app
        ((Scheme.Modules.pullback f).obj F)).symm ≪≫
    (affineSectionsLinearEquiv ((Scheme.Modules.pullback f).obj F) hV).toModuleIso

/-- The outer half of the base-change comparison carries the pullback of a section of the
restriction of `F` to the pullback of the corresponding section of `F` over `U`. -/
theorem affinePullbackSectionsOuterIso_hom_pullbackSection
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hg : (⊤ : (Spec Γ(Y, V)).Opens) ≤ Spec.map (f.appLE U V hVU) ⁻¹ᵁ ⊤)
    (t : Γ(F.restrict hU.fromSpec, ⊤)) :
    (affinePullbackSectionsOuterIso f F hU hV hVU).hom
        (Scheme.Modules.pullbackSection (Spec.map (f.appLE U V hVU))
          (F.restrict hU.fromSpec) ⊤ ⊤ hg t) =
      Scheme.Modules.pullbackSection f F U V hVU (affineSectionsLinearEquiv F hU t) := by
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have hVtop : (⊤ : (Spec Γ(Y, V)).Opens) ≤ hV.fromSpec ⁻¹ᵁ V := by
    rw [hV.fromSpec_preimage_self]
  change (affineSectionsLinearEquiv ((Scheme.Modules.pullback f).obj F) hV)
    (((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).inv.app
      ((Scheme.Modules.pullback f).obj F)).val.app (op ⊤)
      ((affinePullbackSectionsSquareIso f F hU hV hVU).hom.val.app (op ⊤)
        (Scheme.Modules.pullbackSection (Spec.map (f.appLE U V hVU))
          (F.restrict hU.fromSpec) ⊤ ⊤ hg t))) = _
  rw [affinePullbackSectionsSquareIso_hom_pullbackSection f F hU hV hVU hg hVtop t]
  exact affineSectionsLinearEquiv_pullbackSection ((Scheme.Modules.pullback f).obj F) hV hVtop _

/-- The inner half of `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso`. -/
def affinePullbackSectionsInnerIso
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hVU : V ≤ f ⁻¹ᵁ U) :
    (ModuleCat.extendScalars (f.appLE U V hVU).hom).obj
        (ModuleCat.of Γ(X, U) Γ(F, U)) ≅
      (moduleSpecΓFunctor (R := CommRingCat.of Γ(Y, V))).obj
        ((Scheme.Modules.pullback (Spec.map (f.appLE U V hVU))).obj
          (F.restrict hU.fromSpec)) :=
  haveI : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  (ModuleCat.extendScalars (f.appLE U V hVU).hom).mapIso
      (affineSectionsLinearEquiv F hU).toModuleIso.symm ≪≫
    quasicoherentPullbackSectionsIso (CommRingCat.of Γ(X, U)) (CommRingCat.of Γ(Y, V))
      (f.appLE U V hVU) (F.restrict hU.fromSpec)

/-- The inner half of the base-change comparison sends `1 ⊗ a` to the pullback of the section
of the restriction of `F` corresponding to `a`. -/
theorem affinePullbackSectionsInnerIso_hom_one_tmul
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hVU : V ≤ f ⁻¹ᵁ U)
    (hg : (⊤ : (Spec Γ(Y, V)).Opens) ≤ Spec.map (f.appLE U V hVU) ⁻¹ᵁ ⊤) (a : Γ(F, U)) :
    (affinePullbackSectionsInnerIso f F hU hVU).hom
        ((1 : Γ(Y, V)) ⊗ₜ[Γ(X, U), (f.appLE U V hVU).hom] a) =
      Scheme.Modules.pullbackSection (Spec.map (f.appLE U V hVU))
        (F.restrict hU.fromSpec) ⊤ ⊤ hg ((affineSectionsLinearEquiv F hU).symm a) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  change (quasicoherentPullbackSectionsIso (CommRingCat.of Γ(X, U)) (CommRingCat.of Γ(Y, V))
      (f.appLE U V hVU) (F.restrict hU.fromSpec)).hom
      ((ModuleCat.extendScalars (f.appLE U V hVU).hom).map
        (affineSectionsLinearEquiv F hU).toModuleIso.symm.hom
        ((1 : Γ(Y, V)) ⊗ₜ[Γ(X, U), (f.appLE U V hVU).hom] a)) = _
  rw [ModuleCat.ExtendScalars.map_tmul,
    Scheme.Modules.pullbackSection_top (Spec.map (f.appLE U V hVU))
      (F.restrict hU.fromSpec) hg ((affineSectionsLinearEquiv F hU).symm a)]
  exact quasicoherentPullbackSectionsIso_hom_one_tmul (CommRingCat.of Γ(X, U))
    (CommRingCat.of Γ(Y, V)) (f.appLE U V hVU) (F.restrict hU.fromSpec)
    ((affineSectionsLinearEquiv F hU).toModuleIso.symm.hom a)

/-- For `U ⊆ X` and
`V ⊆ Y` affine with `V ≤ f⁻¹U` and `F` quasi-coherent, extending the scalars of `Γ(F, U)` along
`f.appLE U V` gives the sections of `f^*F` over `V`. -/
def affinePullbackSectionsBaseChangeIso
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) :
    (ModuleCat.extendScalars (f.appLE U V hVU).hom).obj
        (ModuleCat.of Γ(X, U) Γ(F, U)) ≅
      ModuleCat.of Γ(Y, V) Γ((Scheme.Modules.pullback f).obj F, V) :=
  affinePullbackSectionsInnerIso f F hU hVU ≪≫ affinePullbackSectionsOuterIso f F hU hV hVU

/-- `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso` sends
`1 ⊗ a` to the pullback of the section `a`. -/
theorem affinePullbackSectionsBaseChangeIso_one_tmul
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (a : Γ(F, U)) :
    (affinePullbackSectionsBaseChangeIso f F hU hV hVU).hom
        ((1 : Γ(Y, V)) ⊗ₜ[Γ(X, U), (f.appLE U V hVU).hom] a) =
      Scheme.Modules.pullbackSection f F U V hVU a := by
  have hg : (⊤ : (Spec Γ(Y, V)).Opens) ≤ Spec.map (f.appLE U V hVU) ⁻¹ᵁ ⊤ := by simp
  change (affinePullbackSectionsOuterIso f F hU hV hVU).hom
    ((affinePullbackSectionsInnerIso f F hU hVU).hom
      ((1 : Γ(Y, V)) ⊗ₜ[Γ(X, U), (f.appLE U V hVU).hom] a)) = _
  rw [affinePullbackSectionsInnerIso_hom_one_tmul f F hU hVU hg a,
    affinePullbackSectionsOuterIso_hom_pullbackSection f F hU hV hVU hg _,
    (affineSectionsLinearEquiv F hU).apply_symm_apply]

end AlgebraicGeometry

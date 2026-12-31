/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CotangentAppIsoGenerator/Engine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.CotangentAppIsoGenerator.PullbackTop
public import SchemeTheory.MorphismsOfSchemes.CotangentAppIso.Sections
public import SchemeTheory.MorphismsOfSchemes.ConormalUnitTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.LocalityGenerator

/-!
# The class of a section of the ideal sheaf in `I / I²`

Let `j : A ⟶ B` be a morphism of schemes, `V` an affine open of `B` with `j⁻¹V ≅ Spec (Γ(B, V) ⧸
I)`, and `ℳ` a module on `A` with `ℳ|_{j⁻¹V} ≅ (j ∣_ V)^* ℐ(j ∣_ V)`. Under the isomorphism `Γ(V,
j_* ℳ) ≅ I / I²`, the section given by an element of `I` goes to its class.

## Main results

* `DCAG.Conormal.CotangentAppIsoGenerator.restrictAffineModelIso_val_app_top`: the statement for the
  isomorphism of sheaves.
* `DCAG.Conormal.CotangentAppIsoGenerator.affineSectionsIsoCotangent_apply`: the statement for the
  isomorphism of sections.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal.CotangentAppIsoGenerator

/-! ### Isomorphisms of modules on sections -/

/-- A composite of isomorphisms of modules on sections is the composite of the maps on sections. -/
theorem trans_val_app {X : Scheme.{u}} {P Q R : X.Modules} (p : P ≅ Q) (q : Q ≅ R)
    (W : X.Opens) (x : Γ(P, W)) :
    ((p ≪≫ q).hom.val.app (.op W)).hom x =
      ((q.hom.val.app (.op W)).hom ((p.hom.val.app (.op W)).hom x)) :=
  rfl

/-- An isomorphism of modules takes equal sections to equal sections. -/
private theorem hom_val_app_congr {X : Scheme.{u}} {P Q : X.Modules} (p : P ≅ Q) {W : X.Opens}
    {x y : Γ(P, W)} (h : x = y) :
    (p.hom.val.app (.op W)).hom x = (p.hom.val.app (.op W)).hom y :=
  congrArg _ h

/-- The direct image of an isomorphism of modules is, on global sections, that isomorphism. -/
theorem pushforward_mapIso_val_app_top {X Y : Scheme.{u}} (f : X ⟶ Y) {P Q : X.Modules}
    (g : P ≅ Q) (s : Γ((Scheme.Modules.pushforward f).obj P, (⊤ : Y.Opens))) :
    (((Scheme.Modules.pushforward f).mapIso g).hom.val.app (.op ⊤)).hom s =
      (g.hom.val.app (.op (⊤ : X.Opens))).hom s :=
  rfl

/-- The pullback along `g` of an isomorphism `ψ` takes the pullback of a global section `t` to that
of `ψ t`. -/
theorem pullback_mapIso_unit_val_app_top {A B : Scheme.{u}} (g : A ⟶ B) {P Q : B.Modules}
    (ψ : P ≅ Q) (t : Γ(P, (⊤ : B.Opens))) :
    ((((Scheme.Modules.pullback g).mapIso ψ).hom.val.app (.op (⊤ : A.Opens))).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P).val.app (.op ⊤)).hom t)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app Q).val.app (.op ⊤)).hom
        ((ψ.hom.val.app (.op ⊤)).hom t) :=
  Locality.unit_naturality_app g ψ.hom ⊤ t

/-- The isomorphism `g_* f_* 𝒩 ≅ (f ≫ g)_* 𝒩` is the identity on sections. -/
theorem pushforwardComp_val_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (N : X.Modules)
    (W : Z.Opens) (s : Γ((Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g).obj N, W)) :
    (((Scheme.Modules.pushforwardComp f g).hom.app N).val.app (.op W)).hom s = s := by
  exact congr($(Scheme.Modules.pushforwardComp_hom_app_app f g (M := N) W) s)

/-- The isomorphism `(f ≫ g)_* 𝒩 ≅ g_* f_* 𝒩` is the identity on sections. -/
theorem pushforwardComp_inv_val_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (N : X.Modules)
    (W : Z.Opens) (s : Γ((Scheme.Modules.pushforward (f ≫ g)).obj N, W)) :
    (((Scheme.Modules.pushforwardComp f g).inv.app N).val.app (.op W)).hom s = s := by
  exact congr($(Scheme.Modules.pushforwardComp_inv_app_app f g (M := N) W) s)

/-- For `f = g`, the isomorphism `f_* 𝒩 ≅ g_* 𝒩` is the identity on global sections. -/
theorem pushforwardCongr_val_app_top {X Y : Scheme.{u}} {f g : X ⟶ Y} (hf : f = g)
    (N : X.Modules) (s : Γ((Scheme.Modules.pushforward f).obj N, (⊤ : Y.Opens))) :
    (((Scheme.Modules.pushforwardCongr hf).hom.app N).val.app (.op ⊤)).hom s = s := by
  have h : ((Scheme.Modules.pushforwardCongr hf).hom.app N).app ⊤ s = s := by
    simp only [Scheme.Modules.pushforwardCongr_hom_app_app]
    exact AffineShape.map_eqToHom_self N _ s
  exact h

/-- For `g = g'`, the isomorphism `g^* 𝒩 ≅ g'^* 𝒩` takes the pullback of a global section along `g`
to its pullback along `g'`. -/
theorem pullbackObjCongr_val_app_top {A D : Scheme.{u}} {g g' : A ⟶ D} (h : g = g')
    (N : D.Modules) (t : Γ(N, (⊤ : D.Opens))) :
    (((AffineShape.pullbackObjCongr h N).hom.val.app (.op ⊤)).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app
          (.op ⊤)).hom t)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app N).val.app (.op ⊤)).hom t := by
  subst h
  rfl

/-- Let `V` be an affine open of `B` with `j⁻¹V ≅ Spec (Γ(B, V) ⧸ I)` and `k : Spec (Γ(B, V) ⧸ I) ⟶
Spec Γ(B, V)`. If global sections `y` of `ℐ(j ∣_ V)` and `x` of `ℐ(k)` have the same image in the
structure sheaf of `V ≅ Spec Γ(B, V)`, then the isomorphism of `ℐ(j ∣_ V)` with the pullback of
`ℐ(k)` takes `y` to the pullback of `x`. -/
theorem junction_val_app_top {A B : Scheme.{u}} (j : A ⟶ B) (V : B.Opens) (hV : IsAffineOpen V)
    (I : Ideal Γ(B, V)) (e : Limits.pullback j V.ι ≅ Spec (.of (Γ(B, V) ⧸ I)))
    (he : Limits.pullback.snd j V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (x : Γ(DCAG.ClosedImmersion.idealSheaf
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom, ⊤))
    (y : Γ(DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom, ⊤))
    (hxy : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom (j ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom y =
          ((SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom hV.isoSpec.hom.toLRSHom.toShHom)).val.app (.op ⊤)).hom
            (((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom)
                )).val.app (.op ⊤)).hom x)) :
    ((AffineCotangent.SourceTransport.idealSheafIsoAffineModelOfMorphismRestrict
          j V hV I e he).hom.val.app (.op ⊤)).hom y =
      (((Scheme.Modules.pullbackPushforwardAdjunction hV.isoSpec.hom).unit.app
        (DCAG.ClosedImmersion.idealSheaf
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom)).val.app
            (.op ⊤)).hom x := by
  have hunit := AffineCotangent.SourceTransport.idealSheafIsoPullbackOfSquare_unit
    (j ∣_ V) ((pullbackRestrictIsoRestrict j V).symm ≪≫ e)
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) hV.isoSpec
    (AffineShape.morphismRestrict_isoSpec_eq j V hV I e he)
  have h1 := congrArg (fun g ↦ ModuleCat.Hom.hom g x) (congr($(hunit).val.app (.op ⊤)))
  have h2 : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (j ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom
        (((AffineCotangent.SourceTransport.idealSheafIsoAffineModelOfMorphismRestrict
            j V hV I e he).inv.val.app (.op ⊤)).hom
          ((((Scheme.Modules.pullbackPushforwardAdjunction hV.isoSpec.hom).unit.app
            (DCAG.ClosedImmersion.idealSheaf
              (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom)).val.app
                (.op ⊤)).hom x)) =
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom (j ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom y :=
    h1.trans hxy.symm
  have h3 := Locality.idealSheaf_section_injective (j ∣_ V) ⊤ h2
  refine Eq.trans (congrArg (fun z ↦
    ((AffineCotangent.SourceTransport.idealSheafIsoAffineModelOfMorphismRestrict
      j V hV I e he).hom.val.app (.op ⊤)).hom z) h3.symm) ?_
  exact congrArg (fun g ↦ ModuleCat.Hom.hom g _)
    (congr($((AffineCotangent.SourceTransport.idealSheafIsoAffineModelOfMorphismRestrict
      j V hV I e he).inv_hom_id).val.app (.op ⊤)))

/-- Let `V` be an affine open of `B` with `j⁻¹V ≅ Spec (Γ(B, V) ⧸ I)`, let `k : Spec (Γ(B, V) ⧸ I) ⟶
Spec Γ(B, V)`, and let `c : ℳ|_{j⁻¹V} ≅ (j ∣_ V)^* ℐ(j ∣_ V)`. If `c` takes a section `m` to the
pullback of a section `y` of `ℐ(j ∣_ V)`, and `y` and a section `x` of `ℐ(k)` have the same image in
the structure sheaf, then `restrictAffineModelIso` takes `m` to the pullback of `x` along `k`. -/
theorem restrictAffineModelIso_val_app_top {A B : Scheme.{u}} (j : A ⟶ B) (M : A.Modules)
    (V : B.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(B, V))
    (e : Limits.pullback j V.ι ≅ Spec (.of (Γ(B, V) ⧸ I)))
    (he : Limits.pullback.snd j V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (c : (Scheme.Modules.restrictFunctor (j ⁻¹ᵁ V).ι).obj M ≅
      (modulePullback (j ∣_ V).toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom))
    (x : Γ(DCAG.ClosedImmersion.idealSheaf
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom, ⊤))
    (y : Γ(DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom, ⊤))
    (hxy : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom (j ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom y =
          ((SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom hV.isoSpec.hom.toLRSHom.toShHom)).val.app (.op ⊤)).hom
            (((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom)
                )).val.app (.op ⊤)).hom x))
    (m : Γ((Scheme.Modules.pushforward j ⋙ Scheme.Modules.restrictFunctor V.ι).obj M,
      (⊤ : V.toScheme.Opens)))
    (hc : (c.hom.val.app (.op ⊤)).hom
            ((((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso
              j V).app M).hom.val.app (.op ⊤)).hom m) =
          (((Scheme.Modules.pullbackPushforwardAdjunction (j ∣_ V)).unit.app
            (DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom)).val.app
              (.op ⊤)).hom y) :
    ((CotangentAppIso.restrictAffineModelIso j M V hV I e he c).hom.val.app (.op ⊤)).hom m =
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).unit.app
          (DCAG.ClosedImmersion.idealSheaf
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom)).val.app
              (.op ⊤)).hom x := by
  iterate 4 refine Eq.trans (trans_val_app _ _ _ _) ?_
  refine Eq.trans (pushforwardComp_inv_val_app _ _ _ _ _) ?_
  refine Eq.trans (pushforwardCongr_val_app_top
    (CotangentAppIso.isoSpec_inv_comp_eq j V hV I e he) _ _) ?_
  refine Eq.trans (pushforwardComp_val_app _ _ _ _ _) ?_
  refine Eq.trans (pushforward_mapIso_val_app_top _ _ _) ?_
  iterate 4 refine Eq.trans (trans_val_app _ _ _ _) ?_
  refine Eq.trans (trans_val_app _ _ _ _) ?_
  simp only [hc]
  refine Eq.trans (hom_val_app_congr _ (hom_val_app_congr _ (hom_val_app_congr _
    (hom_val_app_congr _ ((pullback_mapIso_unit_val_app_top (j ∣_ V)
      (AffineCotangent.SourceTransport.idealSheafIsoAffineModelOfMorphismRestrict
        j V hV I e he) y).trans
      (congrArg (fun a ↦ (((Scheme.Modules.pullbackPushforwardAdjunction (j ∣_ V)).unit.app
          _).val.app (.op ⊤)).hom a) (junction_val_app_top j V hV I e he x y hxy))))))) ?_
  refine Eq.trans (hom_val_app_congr _ (hom_val_app_congr _ (hom_val_app_congr _
    (PullbackPseudofunctor.unit_comp_map_modulePullbackCompIso_inv_app hV.isoSpec.hom
      (j ∣_ V) _ ⊤ x)))) ?_
  refine Eq.trans (hom_val_app_congr _ (hom_val_app_congr _
    (pullbackObjCongr_val_app_top (AffineShape.morphismRestrict_isoSpec_eq j V hV I e he)
      _ x))) ?_
  refine Eq.trans (hom_val_app_congr _
    (PullbackPseudofunctor.unit_comp_map_modulePullbackCompIso_app
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      ((pullbackRestrictIsoRestrict j V).symm ≪≫ e).hom _ ⊤ x)) ?_
  exact AffineShape.pullbackIsoPushforwardInv_hom_val_app_top _ _ _

/-! ### The isomorphism of sections with `I / I²` -/

/-- A composite of isomorphisms of modules takes `z` to the image of its image. -/
theorem trans_apply {R : CommRingCat.{u}} {P Q S : ModuleCat.{u} R} (p : P ≅ Q) (q : Q ≅ S)
    (z : P) : (p ≪≫ q).hom.hom z = q.hom.hom (p.hom.hom z) :=
  rfl

/-- Taking global sections and restricting scalars does not change the map of
`restrictAffineModelIso` on elements. -/
theorem evaluation_mapIso_apply {A B : Scheme.{u}} (j : A ⟶ B) (M : A.Modules) (V : B.Opens)
    (hV : IsAffineOpen V) (I : Ideal Γ(B, V))
    (e : Limits.pullback j V.ι ≅ Spec (.of (Γ(B, V) ⧸ I)))
    (he : Limits.pullback.snd j V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (c : (Scheme.Modules.restrictFunctor (j ⁻¹ᵁ V).ι).obj M ≅
      (modulePullback (j ∣_ V).toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom))
    (z : (ModuleCat.restrictScalars V.topIso.inv.hom).obj
      (((Scheme.Modules.restrictFunctor V.ι).obj
        ((Scheme.Modules.pushforward j).obj M)).val.obj (.op ⊤))) :
    (((ModuleCat.restrictScalars V.topIso.inv.hom).mapIso
        ((SheafOfModules.evaluation V.toScheme.ringCatSheaf (.op ⊤)).mapIso
          (CotangentAppIso.restrictAffineModelIso j M V hV I e he c))).hom).hom z =
      ((CotangentAppIso.restrictAffineModelIso j M V hV I e he c).hom.val.app (.op ⊤)).hom z :=
  rfl

/-- Let `V` be an affine open of `B` with `j⁻¹V ≅ Spec (Γ(B, V) ⧸ I)`, and `c : ℳ|_{j⁻¹V} ≅ (j ∣_
V)^* ℐ(j ∣_ V)`. If `c` takes a section `s` of `j_* ℳ` over `V` to the pullback of the section of
`ℐ(j ∣_ V)` given by `a ∈ I`, then the isomorphism `Γ(V, j_* ℳ) ≅ I / I²` takes `s` to the class of
`a`. -/
theorem affineSectionsIsoCotangent_apply {A B : Scheme.{u}} (j : A ⟶ B)
    (M : A.Modules) (V : B.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(B, V))
    (e : Limits.pullback j V.ι ≅ Spec (.of (Γ(B, V) ⧸ I)))
    (he : Limits.pullback.snd j V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (c : (Scheme.Modules.restrictFunctor (j ⁻¹ᵁ V).ι).obj M ≅
      (modulePullback (j ∣_ V).toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom))
    (a : I)
    (x : Γ(DCAG.ClosedImmersion.idealSheaf
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom, ⊤))
    (y : Γ(DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom, ⊤))
    (s : ((Scheme.Modules.pushforward j).obj M).val.obj (.op V))
    (hxy : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom (j ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom y =
          ((SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom hV.isoSpec.hom.toLRSHom.toShHom)).val.app (.op ⊤)).hom
            (((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom
                (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom)
                )).val.app (.op ⊤)).hom x))
    (hax : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom)
            )).val.app (.op ⊤)).hom x = (Scheme.ΓSpecIso Γ(B, V)).inv (a : Γ(B, V)))
    (hc : (c.hom.val.app (.op ⊤)).hom
            ((((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso
              j V).app M).hom.val.app (.op ⊤)).hom
              ((((Scheme.Modules.pushforward j).obj M).val.map
                (eqToHom V.ι_image_top).op).hom s)) =
          (((Scheme.Modules.pullbackPushforwardAdjunction (j ∣_ V)).unit.app
            (DCAG.ClosedImmersion.idealSheaf (j ∣_ V).toLRSHom.toShHom)).val.app
              (.op ⊤)).hom y) :
    (CotangentAppIso.affineSectionsIsoCotangent j M V hV I e he c).hom.hom s =
      I.toCotangent a := by
  refine Eq.trans (trans_apply _ _ s) ?_
  refine Eq.trans (congrArg (fun z ↦ (((ModuleCat.restrictScalars V.topIso.inv.hom).mapIso
      ((SheafOfModules.evaluation V.toScheme.ringCatSheaf (.op ⊤)).mapIso
        (CotangentAppIso.restrictAffineModelIso j M V hV I e he c)) ≪≫
      CotangentAppIso.isoSpecPushforwardTopSectionsIso V hV _ ≪≫
      (AffineModel.exists_idealSheafΓIsoCotangent Γ(B, V) I).choose).hom).hom z)
    (CotangentAppIso.sectionsRestrictTopIso_hom_apply
      ((Scheme.Modules.pushforward j).obj M) V s)) ?_
  refine Eq.trans (trans_apply _ _ _) ?_
  refine Eq.trans (congrArg (fun z ↦ ((CotangentAppIso.isoSpecPushforwardTopSectionsIso V hV _ ≪≫
      (AffineModel.exists_idealSheafΓIsoCotangent Γ(B, V) I).choose).hom).hom z)
    (evaluation_mapIso_apply j M V hV I e he c _)) ?_
  refine Eq.trans (trans_apply _ _ _) ?_
  refine Eq.trans (congrArg
    (fun z ↦ (AffineModel.exists_idealSheafΓIsoCotangent Γ(B, V) I).choose.hom.hom z)
    (CotangentAppIso.isoSpecPushforwardTopSectionsIso_hom_apply V hV _ _)) ?_
  refine Eq.trans (congrArg
    (fun z ↦ (AffineModel.exists_idealSheafΓIsoCotangent Γ(B, V) I).choose.hom.hom z)
    (restrictAffineModelIso_val_app_top j M V hV I e he c x y hxy _ hc)) ?_
  exact (AffineModel.exists_idealSheafΓIsoCotangent Γ(B, V) I).choose_spec a x hax

end DCAG.Conormal.CotangentAppIsoGenerator

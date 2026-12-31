/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleImageSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedToposHom

/-!
# The inverse image of the structure sheaf on the small étale site

Let `S` be a scheme of a big étale site and `ε` the morphism of ringed sites from the small étale
site of `S` to its small Zariski site. An étale morphism `f : V ⟶ S` is open, and the inverse image
`ε⁻¹𝒪_{S_Zar}` is the sheafification of the presheaf `(f : V ⟶ S) ↦ 𝒪_S(f(V))` on the small étale
site.

## Main definitions

* `AlgebraicGeometry.SmallEtale.imageOpenFunctor`: the functor `(f : V ⟶ S) ↦ f(V)` to the opens of
  `S`.
* `AlgebraicGeometry.SmallEtale.imageOpenAdjunction`: it is left adjoint to the inclusion of the
  opens.
* `AlgebraicGeometry.SmallEtale.imageSectionsPresheaf`: the presheaf `(f : V ⟶ S) ↦ 𝒪_S(f(V))`.
* `AlgebraicGeometry.SmallEtale.inverseImageCommRing`: the functor `ε⁻¹` on sheaves of commutative
  rings.
* `AlgebraicGeometry.SmallEtale.imageSectionsToInverseImage`: the comparison map from the presheaf
  `(f : V ⟶ S) ↦ 𝒪_S(f(V))` to `ε⁻¹𝒪_{S_Zar}`.
* `AlgebraicGeometry.SmallEtale.inverseImageStructureMap`: the structure map from `ε⁻¹𝒪_{S_Zar}` to
  the structure sheaf of the small étale site.

## Main results

* `AlgebraicGeometry.SmallEtale.isLocallyInjective_imageSectionsToInverseImage` and
  `AlgebraicGeometry.SmallEtale.isLocallySurjective_imageSectionsToInverseImage`: the comparison map
  is locally bijective.
* `AlgebraicGeometry.SmallEtale.imageSectionsToInverseImage_comp_inverseImageStructureMap`: the
  comparison map followed by the structure map is the restriction `𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)`.

## References

* [Stacks Project, Tag 03WT](https://stacks.math.columbia.edu/tag/03WT)
* [Stacks Project, Tag 070S](https://stacks.math.columbia.edu/tag/070S)
* [Stacks Project, Tag 0GNA](https://stacks.math.columbia.edu/tag/0GNA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The structure sheaf of a scheme `S`, as a sheaf of commutative rings on the small Zariski
site. -/
noncomputable def Scheme.zariskiCommRingSheaf (S : Scheme.{u}) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology ↥S) CommRingCat.{u} :=
  S.sheaf

/-- The presheaf underlying `zariskiCommRingSheaf`. -/
@[simp]
theorem Scheme.zariskiCommRingSheaf_obj (S : Scheme.{u}) :
    S.zariskiCommRingSheaf.obj = S.presheaf := rfl

/-- The structure sheaf of the small Zariski ringed topos of `S`. -/
theorem Scheme.zariskiRingedTopos_O_eq (S : Scheme.{u}) :
    S.zariskiRingedTopos.O = S.zariskiCommRingSheaf := rfl

namespace SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The image of an object of the small étale site -/

/-- The structure morphism of an object of the small étale site of `S` is universally open. -/
instance universallyOpen_structureMorphism (V : SmallEtale B S hS) :
    UniversallyOpen V.obj.hom.hom :=
  inferInstanceAs (UniversallyOpen (B.inclusion.map V.obj.hom))

/-- The image in `S` of an object of the small étale site, as an open. -/
def imageOpen (V : SmallEtale B S hS) : S.Opens :=
  ⟨Set.range ⇑V.obj.hom.hom, (Scheme.Hom.isOpenMap V.obj.hom.hom).isOpen_range⟩

/-- The set underlying `imageOpen`. -/
@[simp]
theorem imageOpen_coe (V : SmallEtale B S hS) :
    (imageOpen B S hS V : Set S) = Set.range ⇑V.obj.hom.hom := rfl

/-- The image of an open of `S`, as an object of the small étale site, is this open. -/
@[simp]
theorem imageOpen_opensObj (U : S.Opens) :
    imageOpen B S hS (opensObj B S hS U) = U :=
  TopologicalSpace.Opens.ext (by
    change Set.range ⇑(BigEtaleOver.opensObj B S hS U).hom.hom = _
    rw [BigEtaleOver.opensObj_hom_hom, Scheme.Opens.range_ι])

/-- A morphism `V ⟶ W` of the small étale site gives an inclusion of the images of `V` and `W` in
`S`. -/
theorem imageOpen_le_imageOpen {V W : SmallEtale B S hS} (g : V ⟶ W) :
    imageOpen B S hS V ≤ imageOpen B S hS W := by
  have h : V.obj.hom.hom = g.hom.left.hom ≫ W.obj.hom.hom := by
    rw [← ObjectProperty.FullSubcategory.comp_hom]
    exact congrArg (fun k : V.obj.left ⟶ B.obj S hS ↦ k.hom) (Over.w g.hom).symm
  rintro x ⟨y, rfl⟩
  exact ⟨g.hom.left.hom y, by rw [h]; simp⟩

/-- The functor `(f : V ⟶ S) ↦ f(V)` from the small étale site to the opens of `S`. -/
def imageOpenFunctor : SmallEtale B S hS ⥤ S.Opens where
  obj V := imageOpen B S hS V
  map g := homOfLE (imageOpen_le_imageOpen B S hS g)

/-- The value of `imageOpenFunctor` at an object. -/
@[simp]
theorem imageOpenFunctor_obj (V : SmallEtale B S hS) :
    (imageOpenFunctor B S hS).obj V = imageOpen B S hS V := rfl

/-- The morphism from an object of the small étale site to its image in `S`. -/
noncomputable def toImageOpen (V : SmallEtale B S hS) :
    V ⟶ (opensToSmallEtale B S hS).obj (imageOpen B S hS V) :=
  homOfRangeLe B S hS _ (le_refl _)

/-- The functor `(f : V ⟶ S) ↦ f(V)` is left adjoint to the inclusion of the opens of `S` into
the small étale site. -/
noncomputable def imageOpenAdjunction :
    imageOpenFunctor B S hS ⊣ opensToSmallEtale B S hS where
  unit := { app := fun V ↦ toImageOpen B S hS V
            naturality := fun _ _ _ ↦
              (subsingleton_hom_opensToSmallEtale B S hS _ _).elim _ _ }
  counit := { app := fun U ↦ homOfLE (imageOpen_opensObj B S hS U).le
              naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := (subsingleton_hom_opensToSmallEtale B S hS _ _).elim _ _

/-- The presheaf of commutative rings `(f : V ⟶ S) ↦ 𝒪_S(f(V))` on the small étale site. -/
def imageSectionsPresheaf : (SmallEtale B S hS)ᵒᵖ ⥤ CommRingCat.{u} :=
  (imageOpenFunctor B S hS).op ⋙ S.presheaf

/-- The value of `imageSectionsPresheaf` at an object. -/
@[simp]
theorem imageSectionsPresheaf_obj (V : (SmallEtale B S hS)ᵒᵖ) :
    (imageSectionsPresheaf B S hS).obj V
      = S.presheaf.obj (Opposite.op (imageOpen B S hS V.unop)) := rfl

/-- Presheaves of commutative rings on the small étale site have a left exact sheafification. -/
instance hasSheafify_commRing : HasSheafify (topology B S hS) CommRingCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- The weak equivalences of presheaves of commutative rings on the small étale site are the
locally bijective morphisms. -/
instance wEqualsLocallyBijective_commRing :
    (topology B S hS).WEqualsLocallyBijective CommRingCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-! ### The inverse image -/

/-- The functor from sheaves of commutative rings on `S` to those on the small étale site that
sends `𝒜` to the sheafification of `(f : V ⟶ S) ↦ 𝒜(f(V))`. -/
noncomputable def inverseImageAux :
    Sheaf (Opens.grothendieckTopology ↥S) CommRingCat.{u} ⥤
      Sheaf (topology B S hS) CommRingCat.{u} :=
  sheafToPresheaf (Opens.grothendieckTopology ↥S) CommRingCat.{u} ⋙
    (whiskeringLeft _ _ _).obj (imageOpenFunctor B S hS).op ⋙
      presheafToSheaf (topology B S hS) CommRingCat.{u}

/-- The functor `inverseImageAux` is left adjoint to the pushforward of sheaves of commutative
rings to the small Zariski site. -/
noncomputable def inverseImageAuxAdjunction :
    inverseImageAux B S hS ⊣
      (opensToSmallEtale B S hS).sheafPushforwardContinuous CommRingCat.{u}
        (Opens.grothendieckTopology ↥S) (topology B S hS) :=
  ((Adjunction.whiskerLeft CommRingCat.{u} (imageOpenAdjunction B S hS).op).comp
      (sheafificationAdjunction (topology B S hS) CommRingCat.{u})).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (FullyFaithful.id _)
    (Iso.refl (sheafToPresheaf (Opens.grothendieckTopology ↥S) CommRingCat.{u} ⋙
      ((whiskeringLeft _ _ _).obj (imageOpenFunctor B S hS).op ⋙
        presheafToSheaf (topology B S hS) CommRingCat.{u})))
    (Iso.refl _)

/-- The pushforward of sheaves of commutative rings from the small étale site to the small
Zariski site has a left adjoint. -/
instance isRightAdjoint_sheafPushforwardContinuous :
    ((opensToSmallEtale B S hS).sheafPushforwardContinuous CommRingCat.{u}
      (Opens.grothendieckTopology ↥S) (topology B S hS)).IsRightAdjoint :=
  (inverseImageAuxAdjunction B S hS).isRightAdjoint

/-- The inverse image functor `ε⁻¹` from sheaves of commutative rings on `S` to those on the
small étale site. -/
noncomputable def inverseImageCommRing :
    Sheaf (Opens.grothendieckTopology ↥S) CommRingCat.{u} ⥤
      Sheaf (topology B S hS) CommRingCat.{u} :=
  (opensToSmallEtale B S hS).sheafPullback CommRingCat.{u}
    (Opens.grothendieckTopology ↥S) (topology B S hS)

/-- The functor `ε⁻¹` is left adjoint to `ε_*` on sheaves of commutative rings. -/
noncomputable def inverseImageCommRingAdjunction :
    inverseImageCommRing B S hS ⊣
      (opensToSmallEtale B S hS).sheafPushforwardContinuous CommRingCat.{u}
        (Opens.grothendieckTopology ↥S) (topology B S hS) :=
  Functor.sheafAdjunctionContinuous _ _ _ _

/-- The inverse image `ε⁻¹𝒜` of a sheaf of commutative rings is the sheafification of
`(f : V ⟶ S) ↦ 𝒜(f(V))`. -/
noncomputable def inverseImageAuxIso :
    inverseImageAux B S hS ≅ inverseImageCommRing B S hS :=
  Adjunction.leftAdjointUniq (inverseImageAuxAdjunction B S hS)
    (inverseImageCommRingAdjunction B S hS)

/-- The isomorphism from the sheafification of `(f : V ⟶ S) ↦ 𝒪_S(f(V))` to `ε⁻¹𝒪_{S_Zar}`, as a
morphism of presheaves. -/
noncomputable def inverseImageIso :
    sheafify (topology B S hS) (imageSectionsPresheaf B S hS) ⟶
      ((inverseImageCommRing B S hS).obj S.zariskiCommRingSheaf).obj :=
  ((inverseImageAuxIso B S hS).app S.zariskiCommRingSheaf).hom.hom

/-- The morphism `inverseImageIso` is an isomorphism. -/
instance isIso_inverseImageIso : IsIso (inverseImageIso B S hS) :=
  inferInstanceAs (IsIso ((sheafToPresheaf (topology B S hS) CommRingCat.{u}).mapIso
    ((inverseImageAuxIso B S hS).app S.zariskiCommRingSheaf)).hom)

/-- The comparison map from the presheaf `(f : V ⟶ S) ↦ 𝒪_S(f(V))` to `ε⁻¹𝒪_{S_Zar}`. -/
noncomputable def imageSectionsToInverseImage :
    imageSectionsPresheaf B S hS ⟶
      ((inverseImageCommRing B S hS).obj S.zariskiCommRingSheaf).obj :=
  toSheafify (topology B S hS) (imageSectionsPresheaf B S hS) ≫ inverseImageIso B S hS

/-- The comparison map from the presheaf `(f : V ⟶ S) ↦ 𝒪_S(f(V))` to `ε⁻¹𝒪_{S_Zar}` is locally
injective. -/
instance isLocallyInjective_imageSectionsToInverseImage :
    Presheaf.IsLocallyInjective (topology B S hS) (imageSectionsToInverseImage B S hS) :=
  inferInstanceAs (Presheaf.IsLocallyInjective (topology B S hS)
    (toSheafify (topology B S hS) (imageSectionsPresheaf B S hS) ≫ inverseImageIso B S hS))

/-- The comparison map from the presheaf `(f : V ⟶ S) ↦ 𝒪_S(f(V))` to `ε⁻¹𝒪_{S_Zar}` is locally
surjective. -/
instance isLocallySurjective_imageSectionsToInverseImage :
    Presheaf.IsLocallySurjective (topology B S hS) (imageSectionsToInverseImage B S hS) :=
  inferInstanceAs (Presheaf.IsLocallySurjective (topology B S hS)
    (toSheafify (topology B S hS) (imageSectionsPresheaf B S hS) ≫ inverseImageIso B S hS))

/-- The comparison map `imageSectionsToInverseImage`, as a morphism of presheaves of rings. -/
noncomputable def imageSectionsToInverseImageRing :
    imageSectionsPresheaf B S hS ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⟶
      ((sheafCompose (topology B S hS) (forget₂ CommRingCat.{u} RingCat.{u})).obj
        ((inverseImageCommRing B S hS).obj S.zariskiCommRingSheaf)).obj :=
  whiskerRight (imageSectionsToInverseImage B S hS) (forget₂ CommRingCat.{u} RingCat.{u})

/-- The comparison map `imageSectionsToInverseImageRing` is locally injective. -/
instance isLocallyInjective_imageSectionsToInverseImageRing :
    Presheaf.IsLocallyInjective (topology B S hS)
      (imageSectionsToInverseImageRing B S hS) := by
  rw [← Presheaf.isLocallyInjective_forget_iff]
  exact inferInstanceAs (Presheaf.IsLocallyInjective (topology B S hS)
    (whiskerRight (imageSectionsToInverseImage B S hS) (forget CommRingCat.{u})))

/-- The comparison map `imageSectionsToInverseImageRing` is locally surjective. -/
instance isLocallySurjective_imageSectionsToInverseImageRing :
    Presheaf.IsLocallySurjective (topology B S hS)
      (imageSectionsToInverseImageRing B S hS) := by
  rw [Presheaf.isLocallySurjective_iff_whisker_forget]
  exact inferInstanceAs (Presheaf.IsLocallySurjective (topology B S hS)
    (whiskerRight (imageSectionsToInverseImage B S hS) (forget CommRingCat.{u})))

/-! ### The structure map -/

/-- The structure map of `ε` from `ε⁻¹𝒪_{S_Zar}` to the structure sheaf of the small étale site. -/
noncomputable def inverseImageStructureMap :
    (inverseImageCommRing B S hS).obj S.zariskiCommRingSheaf ⟶ (commRingStructureSheaf B S hS) :=
  ((inverseImageCommRingAdjunction B S hS).homEquiv _ _).symm (commRingStructureMap B S hS)

/-- The structure map of `ε` on the sheafification of `(f : V ⟶ S) ↦ 𝒪_S(f(V))`. -/
noncomputable def inverseImageAuxStructureMap :
    (inverseImageAux B S hS).obj S.zariskiCommRingSheaf ⟶ (commRingStructureSheaf B S hS) :=
  ((inverseImageAuxAdjunction B S hS).homEquiv _ _).symm (commRingStructureMap B S hS)

/-- The isomorphism `inverseImageAuxIso` followed by the structure map of `ε` is
`inverseImageAuxStructureMap`. -/
theorem inverseImageAuxIso_hom_app_comp_inverseImageStructureMap :
    ((inverseImageAuxIso B S hS).app S.zariskiCommRingSheaf).hom ≫
        inverseImageStructureMap B S hS
      = inverseImageAuxStructureMap B S hS := by
  refine (Adjunction.homEquiv_apply_eq _ _ _).1 ?_
  simp only [inverseImageStructureMap, inverseImageAuxIso, Adjunction.homEquiv_unit,
    Functor.map_comp, Iso.app_hom, Adjunction.unit_leftAdjointUniq_hom_app_assoc]
  rw [← Adjunction.homEquiv_unit]
  exact Equiv.apply_symm_apply _ _

/-- The restriction `𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)`, natural in the object `f : V ⟶ S` of the small étale
site. -/
noncomputable def imageSectionsRestriction :
    imageSectionsPresheaf B S hS ⟶ (commRingStructureSheaf B S hS).obj :=
  ((Adjunction.whiskerLeft CommRingCat.{u} (imageOpenAdjunction B S hS).op).homEquiv
    S.zariskiCommRingSheaf.obj (commRingStructureSheaf B S hS).obj).symm
      (commRingStructureMap B S hS).hom

/-- The restriction `𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)` is the identification of `𝒪_S(f(V))` with the
functions on the open subscheme `f(V)`, followed by the pullback along `V ⟶ f(V)`. -/
@[simp]
theorem imageSectionsRestriction_app (V : (SmallEtale B S hS)ᵒᵖ) :
    (imageSectionsRestriction B S hS).app V
      = (commRingStructureMap B S hS).hom.app
            (Opposite.op (imageOpen B S hS V.unop)) ≫
          (commRingStructureSheaf B S hS).obj.map (toImageOpen B S hS V.unop).op :=
  rfl

/-- The map to the sheafification of `(f : V ⟶ S) ↦ 𝒪_S(f(V))` followed by the structure map of
`ε` is the restriction `𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)`. -/
theorem toSheafify_comp_inverseImageAuxStructureMap :
    toSheafify (topology B S hS) (imageSectionsPresheaf B S hS) ≫
        (inverseImageAuxStructureMap B S hS).hom
      = imageSectionsRestriction B S hS := by
  refine (Adjunction.homEquiv_apply_eq
    (Adjunction.whiskerLeft CommRingCat.{u} (imageOpenAdjunction B S hS).op) _ _).1 ?_
  have h : (inverseImageAuxAdjunction B S hS).homEquiv
      S.zariskiCommRingSheaf (commRingStructureSheaf B S hS)
      (inverseImageAuxStructureMap B S hS) = commRingStructureMap B S hS :=
    Equiv.apply_symm_apply _ _
  exact congrArg (fun f ↦ f.hom) h

/-- The comparison map to `ε⁻¹𝒪_{S_Zar}` followed by the structure map of `ε` is the restriction
`𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)`. -/
theorem imageSectionsToInverseImage_comp_inverseImageStructureMap :
    imageSectionsToInverseImage B S hS ≫ (inverseImageStructureMap B S hS).hom
      = imageSectionsRestriction B S hS := by
  have h : inverseImageIso B S hS ≫ (inverseImageStructureMap B S hS).hom
      = (inverseImageAuxStructureMap B S hS).hom :=
    congrArg (fun f ↦ f.hom)
      (inverseImageAuxIso_hom_app_comp_inverseImageStructureMap B S hS)
  rw [imageSectionsToInverseImage, Category.assoc, h]
  exact toSheafify_comp_inverseImageAuxStructureMap B S hS

end SmallEtale

end AlgebraicGeometry

end

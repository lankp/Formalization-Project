/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecEssSurj/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.IsIsoOfEqIsoHom
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Full
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The anti-equivalence of affine morphisms and quasi-coherent algebras

Let `A` be a quasi-coherent sheaf of commutative algebras over a scheme `S`. The structure morphism
`π : Spec_S A ⟶ S` satisfies `π_* 𝒪 ≅ A` [Stacks, Tag 01LX]. Hence `X ↦ f_* 𝒪_X` is an
anti-equivalence between the schemes affine over `S` and the quasi-coherent `𝒪_S`-algebras [Stacks,
Tag 01SA].

## Main definitions

* `sectionsIso`: the isomorphism `Γ(Spec_S A, π⁻¹ U) ≅ A(U)` for an affine open `U` of the base.
* `pushforwardSheafIso`: the isomorphism of sheaves of rings `π_* 𝒪 ≅ A`.
* `affineQuasicoherentEquivalence`: the anti-equivalence between the schemes affine over `S` and the
  quasi-coherent `𝒪_S`-algebras.

## Main results

* `essSurj_affineQuasicoherentPushforwardFunctor`: every quasi-coherent `𝒪_S`-algebra is isomorphic
  to `f_* 𝒪_X` for a scheme `X` affine over `S`.

## References

* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.AffineAlgebraEquivalence

/-! ### Generalities -/

/-- The restriction between two equal opens is an isomorphism. -/
theorem isIso_map_homOfLE {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) (h' : V ≤ U) :
    IsIso (X.presheaf.map (homOfLE h).op) :=
  ⟨⟨X.presheaf.map (homOfLE h').op,
    DCAG.RelativeSpec.map_homOfLE_comp_self X.presheaf h' h,
    DCAG.RelativeSpec.map_homOfLE_comp_self X.presheaf h h'⟩⟩

/-- The map from the sections over an open to the global sections of the open subscheme is inverse
to `Scheme.Opens.topIso`. -/
theorem ιTopIso_comp_topIso_hom {X : Scheme.{u}} (U : X.Opens) :
    ιTopIso U ≫ U.topIso.hom = 𝟙 Γ(X, U) := by
  have h : ∀ f : op U ⟶ op U, X.presheaf.map f = 𝟙 Γ(X, U) := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 (op U)), X.presheaf.map_id]
  simp only [Scheme.Opens.ι_appLE, homOfLE_leOfHom, Scheme.Opens.topIso_hom]
  exact Eq.trans (X.presheaf.map_comp _ _).symm (h _)

/-- `ιTopIso_comp_topIso_hom`, composed with a further homomorphism. -/
theorem ιTopIso_comp_topIso_hom_comp {X : Scheme.{u}} (U : X.Opens)
    {P : CommRingCat.{u}} (g : Γ(X, U) ⟶ P) : ιTopIso U ≫ U.topIso.hom ≫ g = g := by
  rw [← Category.assoc, ιTopIso_comp_topIso_hom, Category.id_comp]

/-- For an affine open `U` of `X`, the morphism `Spec R ⟶ U` attached to `φ : Γ(X, U) ⟶ R` induces
`φ` on sections over `U`. -/
theorem ιTopIso_comp_specMap_isoSpec_inv_appTop {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {R : CommRingCat.{u}} (φ : Γ(X, U) ⟶ R) :
    ιTopIso U ≫ (Spec.map φ ≫ hU.isoSpec.inv).appTop ≫ (Scheme.ΓSpecIso R).hom = φ := by
  rw [show (Spec.map φ ≫ hU.isoSpec.inv).appTop
      = hU.isoSpec.inv.appTop ≫ (Spec.map φ).appTop from rfl]
  simp only [Category.assoc]
  rw [Scheme.ΓSpecIso_naturality, IsAffineOpen.isoSpec_inv_appTop]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, ιTopIso_comp_topIso_hom_comp]

/-! ### Sections of a relative gluing datum over the preimage of an affine open -/

section

variable {S : Scheme.{u}} (d : Scheme.Cover.RelativeGluingData S.directedAffineCover)

/-- The affine opens of `S` form a basis. -/
theorem isBasis_coverOpen :
    Opens.IsBasis (Set.range (fun U : S.directedAffineCover.I₀ ↦ (coverOpen U : S.Opens))) := by
  convert S.isBasis_affineOpens using 2
  exact Subtype.range_coe

/-- The preimage of an affine open of the base in a glued scheme is the image of the corresponding
piece. -/
theorem toBase_preimage_eq_opensRange (U : S.directedAffineCover.I₀) :
    d.toBase ⁻¹ᵁ (coverOpen U : S.Opens) = (colimit.ι d.functor U).opensRange := by
  have h2 : (S.directedAffineCover.f U).opensRange = (coverOpen U : S.Opens) :=
    Scheme.Opens.opensRange_ι _
  have h := d.toBase_preimage_eq_opensRange_ι U
  rwa [h2] at h

/-- The piece over an affine open `U` of the base maps into the preimage of `U`. -/
theorem le_ι_preimage (U : S.directedAffineCover.I₀) :
    (⊤ : (d.functor.obj U).Opens) ≤
      colimit.ι d.functor U ⁻¹ᵁ (d.toBase ⁻¹ᵁ (coverOpen U : S.Opens)) := by
  rw [toBase_preimage_eq_opensRange, Scheme.Hom.preimage_opensRange]

/-- The sections of the glued scheme over the preimage of an affine open `U` are the global sections
of the piece over `U`. -/
theorem isIso_ι_appLE (U : S.directedAffineCover.I₀) :
    IsIso ((colimit.ι d.functor U).appLE (d.toBase ⁻¹ᵁ (coverOpen U : S.Opens)) ⊤
      (le_ι_preimage d U)) := by
  have h1 : IsIso ((colimit.ι d.functor U).app (d.toBase ⁻¹ᵁ (coverOpen U : S.Opens))) :=
    Scheme.Hom.isIso_app _ _ (toBase_preimage_eq_opensRange d U).le
  have h2 : IsIso ((d.functor.obj U).presheaf.map (homOfLE (le_ι_preimage d U)).op) :=
    isIso_map_homOfLE _ le_top
  exact IsIso.comp_isIso

/-- The structure morphism of a glued scheme on sections over an affine open `U` of the base,
restricted to the piece over `U`, is the structure morphism of the piece. -/
@[reassoc]
theorem toBase_app_comp_ι_appLE (U : S.directedAffineCover.I₀) :
    d.toBase.app (coverOpen U : S.Opens) ≫ (colimit.ι d.functor U).appLE
          (d.toBase ⁻¹ᵁ (coverOpen U : S.Opens)) ⊤ (le_ι_preimage d U)
      = ιTopIso (coverOpen U : S.Opens) ≫ (d.natTrans.app U).appTop := by
  have e₂ : (⊤ : (d.functor.obj U).Opens) ≤ d.natTrans.app U ⁻¹ᵁ ⊤ :=
    (Scheme.Hom.preimage_top _).symm.le
  calc d.toBase.app (coverOpen U : S.Opens) ≫ (colimit.ι d.functor U).appLE
          (d.toBase ⁻¹ᵁ (coverOpen U : S.Opens)) ⊤ (le_ι_preimage d U)
      = (colimit.ι d.functor U ≫ d.toBase).appLE (coverOpen U : S.Opens) ⊤
          (le_ι_preimage d U) := (Scheme.Hom.comp_appLE _ _ _ _ _).symm
    _ = (d.natTrans.app U ≫ (coverOpen U : S.Opens).ι).appLE (coverOpen U : S.Opens) ⊤
          (le_preimage_of_comp_ι _) := appLE_congr_hom (d.ι_toBase U) _ _
    _ = ιTopIso (coverOpen U : S.Opens) ≫ (d.natTrans.app U).appLE ⊤ ⊤ e₂ :=
          (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
    _ = ιTopIso (coverOpen U : S.Opens) ≫ (d.natTrans.app U).appTop := by
          rw [appLE_top_top]

/-- The isomorphisms between the sections over the preimages of affine opens and the global sections
of the pieces are natural. -/
@[reassoc]
theorem ι_appLE_naturality {U V : S.directedAffineCover.I₀} (h : U ⟶ V) :
    d.glued.presheaf.map ((Opens.map d.toBase.base).map
          (homOfLE (leOfHom h) : (coverOpen U : S.Opens) ⟶ (coverOpen V : S.Opens))).op ≫
        (colimit.ι d.functor U).appLE (d.toBase ⁻¹ᵁ (coverOpen U : S.Opens)) ⊤
          (le_ι_preimage d U)
      = (colimit.ι d.functor V).appLE (d.toBase ⁻¹ᵁ (coverOpen V : S.Opens)) ⊤
            (le_ι_preimage d V) ≫ (d.functor.map h).appTop := by
  have e₂ : (⊤ : (d.functor.obj U).Opens) ≤ d.functor.map h ⁻¹ᵁ ⊤ :=
    (Scheme.Hom.preimage_top _).symm.le
  rw [Scheme.Hom.map_appLE, ← appLE_top_top (d.functor.map h) e₂,
    Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr_hom (colimit.w d.functor h).symm _ _

end

/-! ### The identification of the pushed-forward structure sheaf with the algebra -/

section

variable {S : Scheme.{u}} (A : DCAG.RelativeSpec.AlgebraSheaf S)
  [DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent A]

/-- The isomorphism `Γ(Spec_S A, π⁻¹ U) ≅ A(U)` for an affine open `U` of the base. -/
noncomputable def sectionsIso (U : S.directedAffineCover.I₀) :
    Γ((relativeSpecGluingData A).glued,
        (relativeSpecGluingData A).toBase ⁻¹ᵁ (coverOpen U : S.Opens)) ≅
      A.right.obj.obj (op (coverOpen U : S.Opens)) :=
  letI := isIso_ι_appLE (relativeSpecGluingData A) U
  asIso ((colimit.ι (relativeSpecGluingData A).functor U).appLE
      ((relativeSpecGluingData A).toBase ⁻¹ᵁ (coverOpen U : S.Opens)) ⊤
      (le_ι_preimage (relativeSpecGluingData A) U)) ≪≫
    Scheme.ΓSpecIso (A.right.obj.obj (op (coverOpen U : S.Opens)))

/-- The isomorphisms `sectionsIso` are natural in the affine open. -/
theorem sectionsIso_naturality {U V : S.directedAffineCover.I₀} (h : U ⟶ V) :
    ((TopCat.Presheaf.pushforward CommRingCat (relativeSpecGluingData A).toBase.base).obj
        (relativeSpecGluingData A).glued.presheaf).map
          (homOfLE (leOfHom h) : (coverOpen U : S.Opens) ⟶ (coverOpen V : S.Opens)).op ≫
        (sectionsIso A U).hom
      = (sectionsIso A V).hom ≫ secRes A h :=
  have hmap : ((relativeSpecGluingData A).functor.map h).appTop ≫
        (Scheme.ΓSpecIso (A.right.obj.obj (op (coverOpen U : S.Opens)))).hom
      = (Scheme.ΓSpecIso (A.right.obj.obj (op (coverOpen V : S.Opens)))).hom ≫ secRes A h :=
    Scheme.ΓSpecIso_naturality (secRes A h)
  Eq.trans
    (ι_appLE_naturality_assoc (relativeSpecGluingData A) h
      (Scheme.ΓSpecIso (A.right.obj.obj (op (coverOpen U : S.Opens)))).hom)
    (Eq.trans (whisker_eq _ hmap) (Category.assoc _ _ _).symm)

/-- The isomorphism `sectionsIso` is one of `Γ(S, U)`-algebras. -/
theorem structureMap_comp_sectionsIso (U : S.directedAffineCover.I₀) :
    (relativeSpecGluingData A).toBase.app (coverOpen U : S.Opens) ≫ (sectionsIso A U).hom
      = A.hom.hom.app (op (coverOpen U : S.Opens)) :=
  Eq.trans
    (toBase_app_comp_ι_appLE_assoc (relativeSpecGluingData A) U
      (Scheme.ΓSpecIso (A.right.obj.obj (op (coverOpen U : S.Opens)))).hom)
    (ιTopIso_comp_specMap_isoSpec_inv_appTop (coverOpen U).2
      (A.hom.hom.app (op (coverOpen U : S.Opens))))

/-- The pushforward to the base of the structure sheaf of the relative spectrum. -/
noncomputable abbrev relativeSpecPushforward : TopCat.Sheaf CommRingCat.{u} S :=
  (TopCat.Sheaf.pushforward CommRingCat (relativeSpecGluingData A).toBase.base).obj
    (relativeSpecGluingData A).glued.sheaf

/-- The homomorphism `π_* 𝒪 ⟶ A` which is `sectionsIso` over the affine opens. -/
noncomputable def pushforwardSheafHom :
    (relativeSpecPushforward A).obj ⟶ A.right.obj :=
  TopCat.Sheaf.restrictHomEquivHom (relativeSpecPushforward A).obj A.right isBasis_coverOpen
    { app := fun U ↦ (sectionsIso A U.unop).hom
      naturality := fun _ _ φ ↦ sectionsIso_naturality A (homOfLE (leOfHom φ.unop.hom)) }

/-- Over an affine open of the base, `pushforwardSheafHom` is `sectionsIso`. -/
theorem pushforwardSheafHom_app (U : S.directedAffineCover.I₀) :
    (pushforwardSheafHom A).app (op (coverOpen U : S.Opens)) = (sectionsIso A U).hom :=
  TopCat.Sheaf.extend_hom_app _ _ _ _ U

/-- The isomorphism of sheaves of rings `π_* 𝒪 ≅ A`. -/
noncomputable def pushforwardSheafIso : relativeSpecPushforward A ≅ A.right :=
  haveI : IsIso (⟨pushforwardSheafHom A⟩ : relativeSpecPushforward A ⟶ A.right) :=
    TopCat.Sheaf.isIso_iff_isIso_basis isBasis_coverOpen
      fun U ↦ CategoryTheory.isIso_of_eq_iso_hom (sectionsIso A U) (pushforwardSheafHom_app A U)
  asIso (⟨pushforwardSheafHom A⟩ : relativeSpecPushforward A ⟶ A.right)

/-- Over an affine open of the base, `pushforwardSheafIso` is `sectionsIso`. -/
theorem pushforwardSheafIso_hom_app (U : S.directedAffineCover.I₀) :
    (pushforwardSheafIso A).hom.hom.app (op (coverOpen U : S.Opens)) = (sectionsIso A U).hom :=
  pushforwardSheafHom_app A U

/-- The isomorphism `π_* 𝒪 ≅ A` is compatible with the structure morphisms from `𝒪_S`. -/
theorem structureMap_comp_pushforwardSheafIso :
    (pushforwardAlgebra (relativeSpecGluingData A).toBase).hom ≫ (pushforwardSheafIso A).hom
      = A.hom := by
  apply CategoryTheory.Sheaf.hom_ext
  refine TopCat.Sheaf.hom_ext S.presheaf A.right isBasis_coverOpen fun U ↦ ?_
  exact Eq.trans
    (congrArg (fun k ↦ (relativeSpecGluingData A).toBase.app (coverOpen U : S.Opens) ≫ k)
      (pushforwardSheafIso_hom_app A U))
    (structureMap_comp_sectionsIso A U)

/-- [Stacks, Tag 01LX (3)] The isomorphism of `𝒪_S`-algebras `π_* 𝒪 ≅ A`. -/
@[stacks 01LX "universal_map_iso", sga "3 I 4.2" "A ≅ π_*O_Spec(A)"]
noncomputable def pushforwardAlgebraIso : pushforwardAlgebra (relativeSpecToBase A) ≅ A :=
  Under.isoMk (pushforwardSheafIso A) (structureMap_comp_pushforwardSheafIso A)

end

/-! ### The anti-equivalence -/

/-- Every quasi-coherent `𝒪_S`-algebra is isomorphic to `f_* 𝒪_X` for a scheme `X` affine over `S`.
-/
instance essSurj_affineQuasicoherentPushforwardFunctor (S : Scheme.{u}) :
    (affineQuasicoherentPushforwardFunctor S).EssSurj where
  mem_essImage A :=
    letI := A.property
    ⟨op (relativeSpecAffineOver A.obj),
      ⟨(IsQuasicoherentAlgebra S).ι.preimageIso (pushforwardAlgebraIso A.obj)⟩⟩

/-- The anti-equivalence between the schemes affine over `S` and the quasi-coherent `𝒪_S`-algebras.
-/
@[sga "3 I 4.2"]
noncomputable def affineQuasicoherentEquivalence (S : Scheme.{u}) :
    (AffineOver S)ᵒᵖ ≌ QuasicoherentAlgebra S :=
  equivalenceOfEssSurj S

end DCAG.AffineAlgebraEquivalence

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlgebraSheafImageQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafFiniteType
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafUnder
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeSubalgebras
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralClosureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import SchemeTheory.Descent.BigSiteColimits.AffineEssentialSurjectivity
public import SchemeTheory.Descent.BigSiteColimits.AffineFamilyDatum
public import SchemeTheory.PropertiesOfSchemes.AlgebraImageSurjective.Sheaf

/-!
# Images of algebra sheaves on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.underlyingModuleFunctor`: the underlying module of an
  algebra sheaf.
* `AlgebraicGeometry.Space.AlgebraSheaf.underlyingModuleImageIso`: the underlying module of the
  image is the image of the morphism of modules.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.isQuasicoherent_image`,
  `AlgebraicGeometry.Space.AlgebraSheaf.isFiniteType_image`: the image of a morphism of
  quasi-coherent algebras is quasi-coherent, and of finite type if the source is.
* `AlgebraicGeometry.Space.nonempty_finiteTypeSubalgebra_of_isQuasicoherent`: a quasi-coherent
  algebra has a quasi-coherent subalgebra of finite type.

## References

* [Stacks Project, Tag 082B](https://stacks.math.columbia.edu/tag/082B)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Quasi-coherence of the image of a morphism of modules -/

/-- The image of a morphism of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherentOnSite_image {M N : Modules.{u, u} B S hS F hF}
    (f : M ⟶ N) (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) :
    (image f).IsQuasicoherentOnSite :=
  ObjectProperty.prop_of_iso _ (imageSubobjectIso f)
    (isQuasicoherentOnSite_imageSubobject B S hS F hF
      (isClosedUnderKernels_quasicoherentSheaves_smallEtale B S hS F hF)
      (isClosedUnderCokernels_quasicoherentSheaves B S hS F hF) f hM hN)

namespace AlgebraSheaf

variable {B S hS F hF}

/-! ### The underlying module of an algebra sheaf, as a functor -/

/-- A morphism of algebra sheaves commutes with restriction. -/
theorem app_map {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    {U V : (SmallEtale B S hS F)ᵒᵖ} (i : U ⟶ V) (x : A.right.obj.obj U) :
    f.right.hom.app V (A.right.obj.map i x) = C.right.obj.map i (f.right.hom.app U x) :=
  congrArg (fun φ : A.right.obj.obj U ⟶ C.right.obj.obj V ↦ φ.hom x)
    (f.right.hom.naturality i)

/-- A morphism of algebra sheaves is linear on sections. -/
theorem app_mul_algebraMap {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (U : (SmallEtale B S hS F)ᵒᵖ) (r : (structureSheaf B S hS F hF).obj.obj U)
    (x : A.right.obj.obj U) :
    f.right.hom.app U (A.algebraMap U r * x) = C.algebraMap U r * f.right.hom.app U x := by
  rw [map_mul, f.comm]

/-- A morphism of algebra sheaves on the sections over a chart, as a linear map. -/
noncomputable def underlyingModuleLinear {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (U : (SmallEtale B S hS F)ᵒᵖ) :
    (underlyingModule A).val.obj U →ₗ[(DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O).obj.obj U] (underlyingModule C).val.obj U where
  toFun x := (f.right.hom.app U).hom x
  map_add' x y := map_add (f.right.hom.app U).hom x y
  map_smul' r x := app_mul_algebraMap f U r x

/-- The morphism of presheaves of modules of a morphism of algebra sheaves. -/
noncomputable def underlyingModuleValMap {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C) :
    (underlyingModule A).val ⟶ (underlyingModule C).val where
  app U := ConcreteCategory.ofHom
    (C := ModuleCat
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).obj.obj U))
    (underlyingModuleLinear f U)
  naturality i := ModuleCat.hom_ext (LinearMap.ext fun x ↦ app_map f i x)

/-- `underlyingModuleValMap` on sections. -/
@[simp]
theorem underlyingModuleValMap_app_apply {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (U : (SmallEtale B S hS F)ᵒᵖ) (x : (underlyingModule A).val.obj U) :
    (underlyingModuleValMap f).app U x = f.right.hom.app U x :=
  rfl

/-- The morphism of modules of a morphism of algebra sheaves. -/
noncomputable def underlyingModuleMap {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C) :
    underlyingModule A ⟶ underlyingModule C :=
  show SheafOfModules.Hom _ _ from { val := underlyingModuleValMap f }

/-- `underlyingModuleMap` on sections. -/
@[simp]
theorem underlyingModuleMap_app_apply {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (U : (SmallEtale B S hS F)ᵒᵖ) (x : (underlyingModule A).val.obj U) :
    (underlyingModuleMap f).val.app U x = f.right.hom.app U x :=
  rfl

/-- The underlying module of an algebra sheaf, as a functor. -/
noncomputable def underlyingModuleFunctor :
    AlgebraSheaf.{u, m} B S hS F hF ⥤ Modules.{u, m} B S hS F hF where
  obj A := underlyingModule A
  map f := underlyingModuleMap f
  map_id _ := SheafOfModules.hom_ext <|
    PresheafOfModules.hom_ext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := SheafOfModules.hom_ext <|
    PresheafOfModules.hom_ext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- The morphism of modules of a monomorphism of algebra sheaves is a monomorphism. -/
theorem mono_underlyingModuleMap_of_mono {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (hf : Mono f) : Mono (underlyingModuleMap f) :=
  have : (SheafOfModules.forget.{m}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).Faithful :=
    (SheafOfModules.fullyFaithfulForget _).faithful
  have hinj : ∀ ⦃U : (SmallEtale B S hS F)ᵒᵖ⦄,
      Function.Injective ((underlyingModuleValMap f).app U) :=
    fun U ↦ injective_app_of_mono f U
  (SheafOfModules.forget.{m} (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).mono_of_mono_map
    (PresheafOfModules.mono_of_injective hinj)

/-- The morphism of modules of a locally surjective morphism of algebra sheaves is an epimorphism.
-/
theorem epi_underlyingModuleMap_of_isLocallySurjective
    {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (hf : Sheaf.IsLocallySurjective f.right) :
    Epi (underlyingModuleMap f) :=
  DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun s ↦ hf.imageSieve_mem s⟩

/-! ### Isomorphism invariance -/

/-- The morphism of sheaves of rings of an isomorphism of algebra sheaves is an isomorphism. -/
private theorem isIso_hom_right {A C : AlgebraSheaf.{u, m} B S hS F hF} (e : A ≅ C) :
    IsIso e.hom.right :=
  inferInstanceAs (IsIso ((forget (B := B) (S := S) (hS := hS) (F := F) (hF := hF)).map e.hom))

/-- An isomorphism of algebra sheaves is bijective on sections. -/
theorem bijective_iso_right_app {A C : AlgebraSheaf.{u, m} B S hS F hF} (e : A ≅ C)
    (U : (SmallEtale B S hS F)ᵒᵖ) : Function.Bijective (e.hom.right.hom.app U).hom := by
  have h1 := isIso_hom_right e
  have h2 : IsIso e.hom.right.hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf (SmallEtale.topology B S hS F)
      CommRingCat.{m}).map e.hom.right))
  have h3 : IsIso (e.hom.right.hom.app U) := NatIso.isIso_app_of_isIso _ U
  exact ConcreteCategory.bijective_of_isIso _

/-- Finite type is invariant under isomorphism. -/
theorem IsFiniteType.of_iso {A C : AlgebraSheaf.{u, m} B S hS F hF} (e : A ≅ C)
    (hA : A.IsFiniteType) : C.IsFiniteType :=
  IsFiniteType.of_surjective_app e.hom (fun U _ ↦ (bijective_iso_right_app e (op U)).2) hA

/-- Quasi-coherence is invariant under isomorphism. -/
theorem IsQuasicoherent.of_iso {A C : AlgebraSheaf.{u, m} B S hS F hF} (e : A ≅ C)
    (hA : A.IsQuasicoherent) : C.IsQuasicoherent :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso (underlyingModuleFunctor.mapIso e) hA

/-- Quasi-coherent algebra sheaves are closed under isomorphism. -/
instance isClosedUnderIsomorphisms_isQuasicoherent :
    ObjectProperty.IsClosedUnderIsomorphisms
      (IsQuasicoherent : ObjectProperty (AlgebraSheaf.{u, m} B S hS F hF)) where
  of_iso e hA := IsQuasicoherent.of_iso e hA

/-! ### The image on the sheaves of rings -/

noncomputable section

/-- A mono factorization of algebra sheaves as one of sheaves of rings. -/
@[reducible]
private def rightMonoFactorisation {A C : AlgebraSheaf.{u, u} B S hS F hF} {φ : A ⟶ C}
    (F' : MonoFactorisation φ) : MonoFactorisation φ.right where
  I := F'.I.right
  m := F'.m.right
  m_mono := by
    have := F'.m_mono
    exact mono_right_of_mono F'.m
  e := F'.e.right
  fac := congrArg Hom.right F'.fac

/-- The factorization of a morphism of algebra sheaves through the image of its morphism of sheaves
of rings. -/
@[reducible]
private def monoFactorisation {A C : AlgebraSheaf.{u, u} B S hS F hF} (φ : A ⟶ C) :
    MonoFactorisation φ :=
  have := hasImages_sheafSmallEtale B S hS F
  { I := ofHom (A.hom ≫ factorThruImage φ.right)
    m :=
      { right := image.ι φ.right
        comm := fun U r ↦ by
          change ((factorThruImage φ.right ≫ image.ι φ.right).hom.app U)
            (A.algebraMap U r) = _
          rw [image.fac]
          exact φ.comm U r }
    m_mono := Functor.mono_of_mono_map
      (forget (B := B) (S := S) (hS := hS) (F := F) (hF := hF))
      (show Mono (image.ι φ.right) from inferInstance)
    e :=
      { right := factorThruImage φ.right
        comm := fun _ _ ↦ rfl }
    fac := Hom.ext (image.fac φ.right) }

/-- `monoFactorisation` is the image. -/
private def isImage {A C : AlgebraSheaf.{u, u} B S hS F hF} (φ : A ⟶ C) :
    IsImage (monoFactorisation φ) :=
  have := hasImages_sheafSmallEtale B S hS F
  { lift := fun F' ↦
      { right := image.lift (rightMonoFactorisation F')
        comm := fun U r ↦ by
          change ((factorThruImage φ.right ≫ image.lift (rightMonoFactorisation F')).hom.app U)
            (A.algebraMap U r) = _
          rw [image.fac_lift]
          exact F'.e.comm U r }
    lift_fac := fun F' ↦ Hom.ext (image.lift_fac (rightMonoFactorisation F')) }

end

/-- The morphism onto the image of a morphism of algebra sheaves is locally surjective. -/
theorem isLocallySurjective_factorThruImage_right
    {A C : AlgebraSheaf.{u, u} B S hS F hF} (φ : A ⟶ C) :
    Sheaf.IsLocallySurjective (factorThruImage φ).right := by
  have := hasImages_sheafSmallEtale B S hS F
  have h : (monoFactorisation φ).e ≫ (IsImage.isoExt (isImage φ) (Image.isImage φ)).hom
      = factorThruImage φ := IsImage.e_isoExt_hom _ _
  have hr : factorThruImage φ.right
      ≫ (IsImage.isoExt (isImage φ) (Image.isImage φ)).hom.right
      = (factorThruImage φ).right := congrArg Hom.right h
  have ha := DCAG.AlgebraImageSurjective.sheaf_isLocallySurjective_of_isIso
    (SmallEtale.topology B S hS F) _
    (isIso_hom_right (IsImage.isoExt (isImage φ) (Image.isImage φ)))
  exact DCAG.AlgebraImageSurjective.sheaf_isLocallySurjective_of_fac
    (SmallEtale.topology B S hS F) hr
    (DCAG.AlgebraImageSurjective.sheaf_isLocallySurjective_factorThruImage
      (SmallEtale.topology B S hS F) φ.right
      (DCAG.AlgebraImageSurjective.presheaf_isLocallySurjective_factorThruImage
        (SmallEtale.topology B S hS F) φ.right.hom)) ha

/-- The underlying module of the image of a morphism of algebra sheaves is the image of the
morphism of modules. -/
noncomputable def underlyingModuleImageIso {A C : AlgebraSheaf.{u, u} B S hS F hF} (φ : A ⟶ C) :
    image (underlyingModuleMap φ) ≅ underlyingModule (image φ) :=
  have : Epi (underlyingModuleMap (factorThruImage φ)) :=
    epi_underlyingModuleMap_of_isLocallySurjective (factorThruImage φ)
      (isLocallySurjective_factorThruImage_right φ)
  have : Mono (underlyingModuleMap (image.ι φ)) :=
    mono_underlyingModuleMap_of_mono (image.ι φ) inferInstance
  have : StrongEpi (underlyingModuleMap (factorThruImage φ)) := strongEpi_of_epi _
  (image.isoStrongEpiMono (underlyingModuleMap (factorThruImage φ))
    (underlyingModuleMap (image.ι φ))
    ((underlyingModuleFunctor.map_comp (factorThruImage φ) (image.ι φ)).symm.trans
      (congrArg underlyingModuleFunctor.map (image.fac φ)))).symm

/-! ### Quasi-coherence and finite type of the image -/

/-- The image of a morphism of quasi-coherent algebras is quasi-coherent. -/
theorem isQuasicoherent_image {A C : AlgebraSheaf.{u, u} B S hS F hF} (φ : A ⟶ C)
    (hA : A.IsQuasicoherent) (hC : C.IsQuasicoherent) : (image φ).IsQuasicoherent :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso (underlyingModuleImageIso φ)
    (isQuasicoherentOnSite_image B S hS F hF (underlyingModuleMap φ) hA hC)

/-- The image of a morphism of quasi-coherent algebras is of finite type if the source is. -/
theorem isFiniteType_image {A C : AlgebraSheaf.{u, u} B S hS F hF} (φ : A ⟶ C)
    (hA : A.IsQuasicoherent) (hC : C.IsQuasicoherent) (hAft : A.IsFiniteType) :
    (image φ).IsFiniteType := by
  refine IsFiniteType.of_surjective_app (factorThruImage φ) (fun W hW ↦ ?_) hAft
  have hepi : Epi (underlyingModuleMap (factorThruImage φ)) :=
    epi_underlyingModuleMap_of_isLocallySurjective (factorThruImage φ)
      (isLocallySurjective_factorThruImage_right φ)
  exact surjective_val_app_of_epi_of_isQuasicoherentOnSite
    (underlyingModuleMap (factorThruImage φ)) hepi hA (isQuasicoherent_image φ hA hC) W hW

end AlgebraSheaf

/-! ### Quasi-coherent subalgebras of finite type -/

/-- A quasi-coherent algebra has a quasi-coherent subalgebra of finite type. -/
theorem nonempty_finiteTypeSubalgebra_of_isQuasicoherent (Y : AlgebraicSpaces B S hS)
    (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) (hA : A.IsQuasicoherent) :
    Nonempty (FiniteTypeSubalgebra B S hS Y.1 Y.2 A) := by
  have hqc : (image (unitAlgebraHom B S hS Y A)).IsQuasicoherent :=
    AlgebraSheaf.isQuasicoherent_image _ (isQuasicoherent_unitAlgebra B S hS Y) hA
  have hft : (image (unitAlgebraHom B S hS Y A)).IsFiniteType :=
    AlgebraSheaf.isFiniteType_image _ (isQuasicoherent_unitAlgebra B S hS Y) hA
      (isFiniteType_unitAlgebra B S hS Y)
  exact ⟨⟨imageSubobject (unitAlgebraHom B S hS Y A),
    AlgebraSheaf.IsQuasicoherent.of_iso
      (imageSubobjectIso (unitAlgebraHom B S hS Y A)).symm hqc,
    AlgebraSheaf.IsFiniteType.of_iso
      (imageSubobjectIso (unitAlgebraHom B S hS Y A)).symm hft⟩⟩

/-- The quasi-coherent subalgebras of finite type of a quasi-coherent algebra are filtered if any
two have an upper bound. -/
theorem isFiltered_finiteTypeSubalgebra_of_exists_sup (Y : AlgebraicSpaces B S hS)
    (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) (hA : A.IsQuasicoherent)
    (h : ∀ C D : FiniteTypeSubalgebra B S hS Y.1 Y.2 A,
      ∃ (E : FiniteTypeSubalgebra B S hS Y.1 Y.2 A) (_ : C ⟶ E) (_ : D ⟶ E), True) :
    IsFiltered (FiniteTypeSubalgebra B S hS Y.1 Y.2 A) :=
  isFiltered_finiteTypeSubalgebra_of_cocone_objs B S hS Y.1 Y.2 A
    (nonempty_finiteTypeSubalgebra_of_isQuasicoherent B S hS Y A hA) h

end AlgebraicGeometry.Space

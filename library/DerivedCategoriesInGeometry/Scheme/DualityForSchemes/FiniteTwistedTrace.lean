/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/FiniteTwistedTrace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.TowerHoms
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorDegreeZero
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineMorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeNoetherian
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Exactness
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularRightAdjoint.SheafHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.ProperRestriction
public import SchemeTheory.PropertiesOfSchemes.AffineOpenHomOfUnit

/-!
# The trace of the twisted inverse image of an affine morphism

Let `g : Y ⟶ X` be an affine morphism of quasi-compact quasi-separated schemes and `a` the right
adjoint of `Rg_* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)`. For `E ∈ D_QCoh(𝒪_X)` with `E` and `a(E)` in
`D^{≥0}`, the counit `Rg_* a(E) ⟶ E` induces in degree `0` a map
`t_E : g_* H⁰(a(E)) ⟶ H⁰(E)`, and `φ ↦ t_E ∘ g_*φ` is a bijection
`Hom(M, H⁰(a(E))) ≃ Hom(g_*M, H⁰(E))` for every quasi-coherent `𝒪_Y`-module `M`.
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory

universe u

namespace DCAG.Duality.FiniteTrace

section Restriction

open OpenImmersion

variable {X Y : Scheme.{u}} (g : Y ⟶ X) [IsProper g] [IsNoetherian X] [IsNoetherian Y]
  (U : X.Opens)

/-- An open subscheme of a Noetherian scheme is quasi-compact. -/
instance (U : X.Opens) : CompactSpace U :=
  haveI := isNoetherian_of_isOpenImmersion U.ι
  inferInstance

/-- The inclusion of an open subscheme of a Noetherian scheme is quasi-compact. -/
instance (U : X.Opens) : QuasiCompact U.ι := quasiCompact_of_compactSpace _

/-- An open subscheme of a Noetherian scheme is quasi-compact. -/
instance (V : Y.Opens) : CompactSpace V :=
  haveI := isNoetherian_of_isOpenImmersion V.ι
  inferInstance

/-- The inclusion of an open subscheme of a Noetherian scheme is quasi-compact. -/
instance (V : Y.Opens) : QuasiCompact V.ι := quasiCompact_of_compactSpace _

/-- The restriction `j^*` along `U ⟶ X` on `D_QCoh`. -/
abbrev restrictU : quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory U :=
  quasiCoherentDerivedRestrict U.ι (isQuasicoherent_homology_derivedRestrict U.ι)

/-- `Rj_*` for `U ⟶ X` on `D_QCoh`. -/
abbrev pushU : quasiCoherentDerivedCategory U ⥤ quasiCoherentDerivedCategory X :=
  quasiCoherentDerivedPushforward U.ι (isQuasicoherent_homology_derivedPushforward_of_qcqs U.ι)

/-- The adjunction `j^* ⊣ Rj_*` for `U ⟶ X`. -/
abbrev adjU : restrictU U ⊣ pushU U :=
  quasiCoherentDerivedRestrictAdjunction U.ι (isQuasicoherent_homology_derivedRestrict U.ι)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs U.ι)

/-- The restriction `j'^*` along `g⁻¹U ⟶ Y`. -/
abbrev restrictV : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory (g ⁻¹ᵁ U) :=
  quasiCoherentDerivedRestrict (g ⁻¹ᵁ U).ι (isQuasicoherent_homology_derivedRestrict _)

omit [IsProper g] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
/-- The base change square of `U ⟶ X` along `g`. -/
theorem isPullback_restrict : IsPullback (g ⁻¹ᵁ U).ι (g ∣_ U) g U.ι :=
  (isPullback_morphismRestrict g U).flip

/-- The restriction `g⁻¹U ⟶ U` of a proper morphism is proper. -/
instance : IsProper (g ∣_ U) :=
  MorphismProperty.of_isPullback (isPullback_restrict g U) inferInstance

/-- The comparison `ξ : Rj'_* a' ⟶ a Rj_*` of [Stacks, Tag 0A9K] for the square over `U`. -/
abbrev baseChangeMap :=
  twistedInverseImagePushforwardBaseChange (g ⁻¹ᵁ U).ι (g ∣_ U) g U.ι
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _) (isPullback_restrict g U)

/-- The structure sheaf, placed in degree `0`, lies in `D^{≥0}`. -/
instance isGE_derivedStructureSheaf (Z : Scheme.{u}) :
    (DerivedPushforward.derivedStructureSheaf Z).obj.IsGE 0 := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0
    (SheafOfModules.unit Z.ringCatSheaf) i (ne_of_lt hi)).of_iso
    ((homologyFunctor Z.Modules i).mapIso
        ((singleFunctorIsoCompQ Z.Modules 0).app (SheafOfModules.unit Z.ringCatSheaf)) ≪≫
      (homologyFunctorFactors Z.Modules i).app _)

/-- `Rj_* j^*𝒪_X` lies in `D^{≥0}`. -/
instance isGE_unitTarget :
    ((pushU U).obj ((restrictU U).obj
      (DerivedPushforward.derivedStructureSheaf X))).obj.IsGE 0 := by
  have : TStructure.t.IsGE ((ObjectProperty.ι _).obj
      ((restrictU U).obj (DerivedPushforward.derivedStructureSheaf X))) 0 :=
    @isGE_derivedRestrict_obj _ _ _ _ _ 0 (isGE_derivedStructureSheaf X)
  exact @isGE_derivedPushforward_obj' _ _ _ _ 0 this

omit [IsProper g] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
/-- A sheaf of modules isomorphic to a pushforward along an open immersion is recovered from its
restriction: the unit of `ι^* ⊣ ι_*` is invertible at it. -/
theorem isIso_restrictAdjunction_unit_of_iso {Z : Scheme.{u}} (V : Z.Opens) {F : Z.Modules}
    {Q : V.toScheme.Modules} (e : F ≅ (Scheme.Modules.pushforward V.ι).obj Q) :
    IsIso ((Scheme.Modules.restrictAdjunction V.ι).unit.app F) := by
  have h₁ : IsIso ((Scheme.Modules.restrictAdjunction V.ι).unit.app
      ((Scheme.Modules.pushforward V.ι).obj Q)) := by
    have h := (Scheme.Modules.restrictAdjunction V.ι).right_triangle_components Q
    have hu : (Scheme.Modules.restrictAdjunction V.ι).unit.app
        ((Scheme.Modules.pushforward V.ι).obj Q) = inv ((Scheme.Modules.pushforward V.ι).map
          ((Scheme.Modules.restrictAdjunction V.ι).counit.app Q)) := by
      exact IsIso.eq_inv_of_inv_hom_id h
    rw [hu]
    infer_instance
  have hn := (Scheme.Modules.restrictAdjunction V.ι).unit.naturality e.hom
  simp only [Functor.id_map, Functor.comp_map] at hn
  have h₂ : IsIso (e.hom ≫ (Scheme.Modules.restrictAdjunction V.ι).unit.app
      ((Scheme.Modules.pushforward V.ι).obj Q)) := inferInstance
  rw [hn] at h₂
  exact IsIso.of_isIso_comp_right _
    ((Scheme.Modules.pushforward V.ι).map ((Scheme.Modules.restrictFunctor V.ι).map e.hom))

omit [IsProper g] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
/-- A morphism of sheaves of modules whose restriction to an open is invertible is bijective on
sections over that open. -/
theorem bijective_app_of_isIso_restrict {Z : Scheme.{u}} {M N : Z.Modules} (φ : M ⟶ N)
    (V : Z.Opens) [IsIso ((Scheme.Modules.restrictFunctor V.ι).map φ)] :
    Function.Bijective (φ.app V) := by
  have h :=
    DCAG.Algebraization.bijective_app_of_isIso ((Scheme.Modules.restrictFunctor V.ι).map φ) ⊤
  change Function.Bijective (φ.app (V.ι ''ᵁ ⊤)) at h
  rwa [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι] at h

/-- `j^*𝒪_X` lies in `D^{≥0}`. -/
instance isGE_restrictU_structureSheaf :
    ((restrictU U).obj (DerivedPushforward.derivedStructureSheaf X)).obj.IsGE 0 :=
  @isGE_derivedRestrict_obj _ _ _ _ _ 0 (isGE_derivedStructureSheaf X)

omit [IsProper g] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
/-- The unit section of the structure sheaf, as a section of the unit sheaf of modules. -/
def unitOne {Z : Scheme.{u}} (V : Z.Opens) : Γ(SheafOfModules.unit Z.ringCatSheaf, V) :=
  (1 : Γ(Z, V))

omit [IsProper g] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
/-- A morphism `ψ : 𝒪_Z ⟶ M` sends a section `b` over `V` to `b • ψ(1)`. -/
theorem app_eq_smul_app_one {Z : Scheme.{u}} {M : Z.Modules}
    (ψ : (SheafOfModules.unit Z.ringCatSheaf : Z.Modules) ⟶ M) (V : Z.Opens) (b : Γ(Z, V)) :
    Scheme.Modules.Hom.app ψ V b = b • Scheme.Modules.Hom.app ψ V (unitOne V) :=
  (congrArg (fun z : Γ(Z, V) => Scheme.Modules.Hom.app ψ V z) (mul_one b)).symm.trans
    (Scheme.Modules.Hom.app_smul ψ b (unitOne V))

omit [IsProper g] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
/-- The action of a morphism of sheaves of modules on sections over `V`, as a linear map. -/
def appLinear {Z : Scheme.{u}} {M N : Z.Modules} (φ : M ⟶ N) (V : Z.Opens) :
    Γ(M, V) →ₗ[Γ(Z, V)] Γ(N, V) where
  toFun := φ.app V
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul φ

end Restriction

end DCAG.Duality.FiniteTrace

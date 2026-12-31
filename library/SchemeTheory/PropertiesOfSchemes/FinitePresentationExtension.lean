/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/FinitePresentationExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.PropertiesOfSchemes.AlgebraFibreProductQcoh.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.Descent.Modules.FpqcFinitePresentation
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension

/-!
# Extension of finitely presented modules

Let `X` be a quasi-compact and quasi-separated scheme, `U` a quasi-compact open and `F` a
quasi-coherent module.

## Main results

* `AlgebraicGeometry.exists_finitePresentation_extension_of_hom`: a morphism `G ⟶ F|_U` from a
  finitely presented module is the restriction of a morphism to `F` from a finitely presented module
  ([Stacks, Tag 01PI]).
* `AlgebraicGeometry.exists_finitePresentation_epi_isIso_restrict_of_epi`: if `F` is a quotient of a
  finitely presented module and is finitely presented on `U`, then it is a quotient of a finitely
  presented module by a submodule that is zero on `U`.
* `AlgebraicGeometry.isFinitePresentation_of_isOpenCover`: finite presentation is local.

## References

* [Stacks Project, Tag 01PI](https://stacks.math.columbia.edu/tag/01PI)
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 05B0](https://stacks.math.columbia.edu/tag/05B0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SheafOfModules Opposite TopologicalSpace
open scoped ZeroObject
open AlgebraicGeometry.Scheme.Modules

universe u u₁ v₁

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Images of generating sections -/

section Explicit

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M N : SheafOfModules.{u} R}

/-- The images of generating sections under an epimorphism, given as an argument. -/
noncomputable def generatingSectionsOfEpi (σ : M.GeneratingSections) (p : M ⟶ N) (hp : Epi p) :
    N.GeneratingSections :=
  have := hp
  σ.ofEpi p

/-- The image of a finite family of generating sections is finite. -/
theorem isFiniteType_generatingSectionsOfEpi (σ : M.GeneratingSections) (hσ : σ.IsFiniteType)
    (p : M ⟶ N) (hp : Epi p) : (generatingSectionsOfEpi σ p hp).IsFiniteType :=
  have := hσ
  have := hp
  inferInstanceAs (σ.ofEpi p).IsFiniteType

variable {C' : Type u₁} [Category.{v₁} C'] {J' : GrothendieckTopology C'}
  {S : Sheaf J' RingCat.{u}} [HasSheafify J' AddCommGrpCat.{u}]
  [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The images of generating sections under a functor that preserves colimits, given as an argument.
-/
noncomputable def generatingSectionsMap (σ : M.GeneratingSections)
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    (hF : PreservesColimitsOfSize.{u, u} F) (η : unit S ≅ F.obj (unit R)) :
    (F.obj M).GeneratingSections :=
  have := hF
  σ.map F η

/-- The image of a finite family of generating sections under a functor is finite. -/
theorem isFiniteType_generatingSectionsMap (σ : M.GeneratingSections) (hσ : σ.IsFiniteType)
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    (hF : PreservesColimitsOfSize.{u, u} F) (η : unit S ≅ F.obj (unit R)) :
    (generatingSectionsMap σ F hF η).IsFiniteType :=
  have := hσ
  have := hF
  inferInstanceAs (σ.map F η).IsFiniteType

end Explicit

/-- A finitely presented module is of finite type. -/
private lemma isFiniteType_of_isFinitePresentation {Y : Scheme.{u}} (M : Y.Modules)
    [M.IsFinitePresentation] : SheafOfModules.IsFiniteType.{u, u, u} M :=
  SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M

/-- A module isomorphic to one of finite type is of finite type. -/
private lemma isFiniteType_of_sheafIso {Y : Scheme.{u}}
    {A B : SheafOfModules.{u} Y.ringCatSheaf} (e : A ≅ B)
    (hA : SheafOfModules.IsFiniteType.{u, u, u} A) :
    SheafOfModules.IsFiniteType.{u, u, u} B :=
  have := hA
  DCAG.SheafOfModules.isFiniteType_of_iso.{u} e

/-- The kernel of an epimorphism from a module of finite type to a finitely presented module is of
finite type ([Stacks, Tag 01BP (2)]). -/
private lemma isFiniteType_kernel_of_epi {Y : Scheme.{u}}
    {A B : SheafOfModules.{u} Y.ringCatSheaf} (f : A ⟶ B) (hf : Epi f)
    (hB : B.IsFinitePresentation) (hA : SheafOfModules.IsFiniteType.{u, u, u} A) :
    SheafOfModules.IsFiniteType.{u, u, u} (kernel f) :=
  have := hf
  have := hB
  have := hA
  DCAG.SheafOfModules.LocalKernel.kernel_isFiniteType_of_epi_from_finiteType f

/-- A module isomorphic to a finitely presented one is finitely presented. -/
private lemma isFinitePresentation_of_modulesIso {Y : Scheme.{u}} {A B : Y.Modules} (e : A ≅ B)
    (hA : A.IsFinitePresentation) : B.IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso e hA

/-- The zero module is finitely presented. -/
theorem isFinitePresentation_zero (X : Scheme.{u}) : (0 : X.Modules).IsFinitePresentation :=
  have : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
    DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit X
  have : SheafOfModules.IsFiniteType.{u, u, u} (SheafOfModules.unit X.ringCatSheaf) :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (SheafOfModules.unit X.ringCatSheaf)
  have : (cokernel (𝟙 (SheafOfModules.unit X.ringCatSheaf))).IsFinitePresentation :=
    DCAG.SheafOfModules.isFinitePresentation_cokernel _
  isFinitePresentation_of_modulesIso
    (isZero_cokernel_of_epi (𝟙 (SheafOfModules.unit X.ringCatSheaf))).isoZero this

/-! ### Finite presentation is local on the base -/

/-- A quasi-coherent module is finitely presented if its restrictions to the members of an open
cover are. -/
theorem isFinitePresentation_of_isOpenCover (F : X.Modules)
    [F.IsQuasicoherent] {I : Type*} (U : I → X.Opens) (hU : IsOpenCover U)
    (h : ∀ i, (F.restrict (U i).ι).IsFinitePresentation) : F.IsFinitePresentation := by
  let C := X.openCoverOfIsOpenCover U hU
  refine isFinitePresentation_of_pullback_fpqcCover F
    (C.weaken Scheme.zariskiPrecoverage_le_fpqcPrecoverage) fun i ↦ ?_
  exact isFinitePresentation_of_modulesIso ((restrictFunctorIsoPullback (U i).ι).app F) (h i)

/-! ### Finite generation on an affine scheme -/

/-- A quasi-coherent module of finite type on `Spec R` is generated by finitely many global
sections. -/
private lemma exists_isFiniteType_generatingSections_spec (R : CommRingCat.{u})
    (M : (Spec R).Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ σ : M.GeneratingSections, σ.IsFiniteType := by
  have hft : (tilde (moduleSpecΓFunctor.obj M)).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} (asIso M.fromTildeΓ).symm
  have : Module.Finite R (moduleSpecΓFunctor.obj M) := (tilde_isFiniteType_iff _).mp hft
  have hiso : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  have hepi : Epi M.fromTildeΓ := inferInstance
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := moduleSpecΓFunctor.obj M)
  have hfin : Finite (s : Set (moduleSpecΓFunctor.obj M)) := inferInstance
  have hσ : ((presentationTilde (moduleSpecΓFunctor.obj M) (s : Set _) hs _
      (Submodule.span_eq _)).generators).IsFiniteType := ⟨hfin⟩
  exact ⟨generatingSectionsOfEpi _ M.fromTildeΓ hepi,
    isFiniteType_generatingSectionsOfEpi _ hσ M.fromTildeΓ hepi⟩

/-- A quasi-coherent module of finite type on an affine scheme is generated by finitely many global
sections. -/
private lemma exists_isFiniteType_generatingSections_of_isAffine (X : Scheme.{u}) [IsAffine X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ σ : M.GeneratingSections, σ.IsFiniteType := by
  have hft : (M.restrict X.isoSpec.inv).IsFiniteType := by
    have : ((Scheme.Modules.pullback X.isoSpec.inv).obj M).IsFiniteType :=
      SheafOfModules.pullback_isFiniteType X.isoSpec.inv.toLRSHom.toShHom M
    exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      ((restrictFunctorIsoPullback X.isoSpec.inv).app M).symm
  obtain ⟨σ, hσ⟩ := exists_isFiniteType_generatingSections_spec _ (M.restrict X.isoSpec.inv)
  have hpres : PreservesColimitsOfSize.{u, u} (restrictFunctor X.isoSpec.hom) :=
    (restrictAdjunction X.isoSpec.hom).leftAdjoint_preservesColimits
  have hepi : Epi (((restrictFunctorComp X.isoSpec.hom X.isoSpec.inv).symm ≪≫
    restrictFunctorCongr X.isoSpec.hom_inv_id ≪≫ restrictFunctorId).app M).hom := inferInstance
  have hτ := isFiniteType_generatingSectionsMap σ hσ (restrictFunctor X.isoSpec.hom) hpres
    (restrictUnitIso X.isoSpec.hom).symm
  exact ⟨generatingSectionsOfEpi _ _ hepi, isFiniteType_generatingSectionsOfEpi _ hτ _ hepi⟩

/-! ### Restriction to an open -/

/-- A morphism that is an isomorphism on sections over the opens of `U` is an isomorphism on `U`. -/
private lemma isIso_restrict_of_isIso_app {A B : X.Modules} (p : A ⟶ B) (U : X.Opens)
    (h : ∀ W : U.toScheme.Opens, IsIso (p.app (U.ι ''ᵁ W))) :
    IsIso ((restrictFunctor U.ι).map p) := by
  have : IsIso ((toPresheaf U.toScheme).map ((restrictFunctor U.ι).map p)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun W ↦ h W.unop
  exact isIso_of_reflects_iso _ (toPresheaf U.toScheme)

/-- A morphism that is an isomorphism on `U` is an isomorphism on sections over the opens of `U`. -/
private lemma isIso_app_of_isIso_restrict {A B : X.Modules} (p : A ⟶ B) (U W : X.Opens)
    (hWU : W ≤ U) [IsIso ((restrictFunctor U.ι).map p)] : IsIso (p.app W) := by
  have hW : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hWU]
  have h : IsIso (p.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ W))) :=
    inferInstanceAs (IsIso (((toPresheaf U.toScheme).map
      ((restrictFunctor U.ι).map p)).app (op (U.ι ⁻¹ᵁ W))))
  rwa [hW] at h

/-- A morphism that is an isomorphism on `V` is one on every smaller open. -/
private lemma isIso_restrict_of_le {A B : X.Modules} (p : A ⟶ B) {U V : X.Opens} (hUV : U ≤ V)
    [IsIso ((restrictFunctor V.ι).map p)] : IsIso ((restrictFunctor U.ι).map p) :=
  isIso_restrict_of_isIso_app p U fun W ↦ isIso_app_of_isIso_restrict p V _
    ((Scheme.Opens.ι_image_le U W).trans hUV)

/-- The restriction along an open immersion of a module that is finitely presented on `U` is
finitely presented on the preimage of `U`. -/
private lemma isFinitePresentation_restrict_preimage {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (F : X.Modules) (U : X.Opens)
    [(F.restrict U.ι).IsFinitePresentation] :
    ((F.restrict f).restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation := by
  let g := f.resLE U (f ⁻¹ᵁ U) le_rfl
  have : IsOpenImmersion g := by dsimp [g, Scheme.Hom.resLE]; infer_instance
  have h := DCAG.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_restrict g
    (F.restrict U.ι)
  let e : (F.restrict U.ι).restrict g ≅ (F.restrict f).restrict (f ⁻¹ᵁ U).ι :=
    ((restrictFunctorComp g U.ι).symm ≪≫
      restrictFunctorCongr (f.resLE_comp_ι (U := U) (V := f ⁻¹ᵁ U) le_rfl) ≪≫
      restrictFunctorComp (f ⁻¹ᵁ U).ι f).app F
  exact isFinitePresentation_of_modulesIso e h

/-- A quasi-coherent module that is finitely presented on `U` and on `V` is so on `U ⊔ V`. -/
private lemma isFinitePresentation_restrict_sup (F : X.Modules) [F.IsQuasicoherent]
    (U V : X.Opens)
    [(F.restrict U.ι).IsFinitePresentation] [(F.restrict V.ι).IsFinitePresentation] :
    (F.restrict (U ⊔ V).ι).IsFinitePresentation := by
  let W := U ⊔ V
  let T : Bool → W.toScheme.Opens := fun b ↦ W.ι ⁻¹ᵁ (if b then U else V)
  apply isFinitePresentation_of_isOpenCover (F.restrict W.ι) T
  · change (⨆ b : Bool, W.ι ⁻¹ᵁ (if b then U else V)) = ⊤
    rw [← W.ι.preimage_iSup, iSup_bool_eq]
    exact W.ι_preimage_self
  · rintro (_ | _)
    · exact isFinitePresentation_restrict_preimage W.ι F V
    · exact isFinitePresentation_restrict_preimage W.ι F U

/-! ### Quotients of finitely presented modules -/

/-- Let `F` be a quasi-coherent module that is of finite type on a quasi-compact open `U`. Then `F`
has a quasi-coherent submodule of finite type that is equal to `F` on `U`. -/
private lemma exists_isFiniteType_subobject_isIso_restrict [CompactSpace X]
    [QuasiSeparatedSpace X] (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens) (hU : IsCompact U.1)
    (hF : (F.restrict U.ι).IsFiniteType) :
    ∃ K : Subobject F, (K : X.Modules).IsQuasicoherent ∧ (K : X.Modules).IsFiniteType ∧
      IsIso ((restrictFunctor U.ι).map K.arrow) := by
  let S : Subobject (F.restrict U.ι) := ⊤
  let i : F.restrict U.ι ≅ (S : U.toScheme.Modules) := (asIso S.arrow).symm
  have : (S : U.toScheme.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso i
      (inferInstanceAs (F.restrict U.ι).IsQuasicoherent)
  have : (S : U.toScheme.Modules).IsFiniteType := isFiniteType_of_sheafIso i hF
  obtain ⟨K, hKqc, hKft, e, he⟩ := exists_finiteTypeQuasicoherentSubobject_extension F U hU S
  exact ⟨K, hKqc, hKft, he ▸ inferInstance⟩

/-- Let `R` be a functor of abelian categories that preserves epimorphisms, `f : A ⟶ F` an
epimorphism and `a : K ⟶ A` with `a ≫ f = 0` such that the kernel of `R.map f` factors through
`R.map a`. Then `R` takes the morphism from the cokernel of `a` to `F` to an isomorphism. -/
private lemma isIso_map_cokernelDesc {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (R : C ⥤ D) [R.PreservesZeroMorphisms] [R.PreservesEpimorphisms] {K A F : C}
    (f : A ⟶ F) [Epi f] (a : K ⟶ A) (w : a ≫ f = 0) (k : kernel (R.map f) ⟶ R.obj K)
    (hk : k ≫ R.map a = kernel.ι (R.map f)) : IsIso (R.map (cokernel.desc a f w)) := by
  have hb : kernel.ι (R.map f) ≫ R.map (cokernel.π a) = 0 := by
    rw [← hk, Category.assoc, ← R.map_comp, cokernel.condition, R.map_zero, comp_zero]
  have hπ : R.map (cokernel.π a) ≫ R.map (cokernel.desc a f w) = R.map f := by
    rw [← R.map_comp, cokernel.π_desc]
  refine ⟨Abelian.epiDesc (R.map f) _ hb, ?_, ?_⟩
  · rw [← cancel_epi (R.map (cokernel.π a)), reassoc_of% hπ, Abelian.comp_epiDesc,
      Category.comp_id]
  · rw [← cancel_epi (R.map f), Abelian.comp_epiDesc_assoc, hπ, Category.comp_id]

/-- Let `f : A ⟶ F` be an epimorphism from a finitely presented module to a quasi-coherent module
that is finitely presented on a quasi-compact open `U`. There is an epimorphism to `F` from a
finitely presented module that is an isomorphism on `U`. -/
theorem exists_finitePresentation_epi_isIso_restrict_of_epi [CompactSpace X]
    [QuasiSeparatedSpace X]
    {A F : X.Modules} [A.IsFinitePresentation] [F.IsQuasicoherent]
    (f : A ⟶ F) (hf : Epi f) (U : X.Opens) (hU : IsCompact U.1)
    [hFU : (F.restrict U.ι).IsFinitePresentation] :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (p : G ⟶ F),
      Epi p ∧ IsIso ((restrictFunctor U.ι).map p) := by
  have := hf
  have hAU : (A.restrict U.ι).IsFinitePresentation :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_restrict U.ι A
  have : A.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation A
  have : (kernel f).IsQuasicoherent := DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel f
  let R := restrictFunctor U.ι
  have : PreservesFiniteLimits R := inferInstance
  have : (R.obj A).IsQuasicoherent := inferInstanceAs (A.restrict U.ι).IsQuasicoherent
  have : (R.obj F).IsQuasicoherent := inferInstanceAs (F.restrict U.ι).IsQuasicoherent
  have hKU : (R.obj (kernel f)).IsFiniteType :=
    isFiniteType_of_sheafIso (PreservesKernel.iso R f).symm
      (isFiniteType_kernel_of_epi (R.map f) (R.map_epi f) hFU
        (isFiniteType_of_isFinitePresentation (R.obj A)))
  obtain ⟨K, _, _, hK⟩ := exists_isFiniteType_subobject_isIso_restrict (kernel f) U hU hKU
  have : IsIso (R.map K.arrow) := hK
  let a : (K : X.Modules) ⟶ A := K.arrow ≫ kernel.ι f
  have ha : a ≫ f = 0 := by simp [a]
  refine ⟨cokernel a, DCAG.SheafOfModules.isFinitePresentation_cokernel a, cokernel.desc a f ha,
    epi_of_epi_fac (cokernel.π_desc a f ha), isIso_map_cokernelDesc R f a ha
      ((PreservesKernel.iso R f).inv ≫ inv (R.map K.arrow)) ?_⟩
  simp [a]

/-- On an affine scheme, a morphism `G ⟶ F|_U` from a finitely presented module on a quasi-compact
open is the restriction of a morphism to `F` from a finitely presented module. -/
private lemma affineExtension [IsAffine X] (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (hU : IsCompact U.1)
    (G : U.toScheme.Modules) [G.IsFinitePresentation] (φ : G ⟶ F.restrict U.ι) :
    ∃ (G' : X.Modules) (_ : G'.IsFinitePresentation)
      (φ' : G' ⟶ F) (e : G'.restrict U.ι ≅ G),
      e.hom ≫ φ = (restrictFunctor U.ι).map φ' := by
  have := quasiCompact_opens_ι hU
  have : G.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation G
  obtain ⟨H, hH, ψ, e, he⟩ := exists_quasicoherent_extension U.ι F G φ
  have hHU : (H.restrict U.ι).IsFiniteType :=
    isFiniteType_of_sheafIso e.symm (isFiniteType_of_isFinitePresentation G)
  obtain ⟨K, _, _, hK⟩ := exists_isFiniteType_subobject_isIso_restrict H U hU hHU
  let eK : (K : X.Modules).restrict U.ι ≅ G := asIso ((restrictFunctor U.ι).map K.arrow) ≪≫ e
  have : ((K : X.Modules).restrict U.ι).IsFinitePresentation :=
    isFinitePresentation_of_modulesIso eK.symm inferInstance
  obtain ⟨σ, hσ⟩ := exists_isFiniteType_generatingSections_of_isAffine X (K : X.Modules)
  have : Finite σ.I := hσ.finite
  have : (free (R := X.ringCatSheaf) σ.I).IsFinitePresentation :=
    DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_free_of_finite X σ.I
  obtain ⟨G', hG', p, _, hpU⟩ :=
    exists_finitePresentation_epi_isIso_restrict_of_epi σ.π σ.epi U hU
  refine ⟨G', hG', p ≫ K.arrow ≫ ψ, asIso ((restrictFunctor U.ι).map p) ≪≫ eK, ?_⟩
  simp only [eK, Iso.trans_hom, asIso_hom, Category.assoc, he, Functor.map_comp]

/-! ### Enlarging the locus of finite presentation -/

/-- A functor that preserves finite limits takes the first projection of a pullback to an
isomorphism if it takes the second morphism to one. -/
private lemma isIso_map_pullbackFst {C D : Type*} [Category* C] [Category* D] [HasPullbacks C]
    [HasPullbacks D] (T : C ⥤ D) [PreservesFiniteLimits T] {A B S : C} (f : A ⟶ S) (g : B ⟶ S)
    [IsIso (T.map g)] : IsIso (T.map (Limits.pullback.fst f g)) := by
  rw [← PreservesPullback.iso_hom_fst T f g]
  infer_instance

/-- A functor that preserves finite limits takes the second projection of a pullback to an
isomorphism if it takes the first morphism to one. -/
private lemma isIso_map_pullbackSnd {C D : Type*} [Category* C] [Category* D] [HasPullbacks C]
    [HasPullbacks D] (T : C ⥤ D) [PreservesFiniteLimits T] {A B S : C} (f : A ⟶ S) (g : B ⟶ S)
    [IsIso (T.map f)] : IsIso (T.map (Limits.pullback.snd f g)) := by
  rw [← PreservesPullback.iso_hom_snd T f g]
  infer_instance

/-- Let `F` be quasi-coherent, and finitely presented on a quasi-compact open `U`, and let `V` be an
affine open. There is a morphism to `F` from a quasi-coherent module that is finitely presented on
`V`, which is an isomorphism on `U`. -/
private lemma extendFinitePresentationLocus [QuasiSeparatedSpace X] (F : X.Modules)
    [F.IsQuasicoherent] (U V : X.Opens) (hU : IsCompact U.1) (hV : IsAffineOpen V)
    [(F.restrict U.ι).IsFinitePresentation] :
    ∃ (H : X.Modules) (_ : H.IsQuasicoherent) (p : H ⟶ F),
      IsIso ((restrictFunctor U.ι).map p) ∧ (H.restrict V.ι).IsFinitePresentation := by
  have : IsAffine V.toScheme := hV
  have := quasiCompact_opens_ι hV.isCompact
  let W := V.ι ⁻¹ᵁ U
  have : ((F.restrict V.ι).restrict W.ι).IsFinitePresentation :=
    isFinitePresentation_restrict_preimage V.ι F U
  obtain ⟨A, hA, a, e, he⟩ := affineExtension (F.restrict V.ι) W
    (V.ι.isCompact_preimage hU) ((F.restrict V.ι).restrict W.ι) (𝟙 _)
  have : A.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation A
  have : IsIso ((restrictFunctor W.ι).map a) := by
    rw [← he, Category.comp_id]
    infer_instance
  let R := restrictFunctor V.ι
  let η : F ⟶ (Scheme.Modules.pushforward V.ι).obj (R.obj F) := (restrictAdjunction V.ι).unit.app F
  let b := (Scheme.Modules.pushforward V.ι).map a
  have := AlgebraicGeometry.pushforward_isQuasicoherent V.ι A
  have := AlgebraicGeometry.pushforward_isQuasicoherent V.ι (R.obj F)
  have : PreservesFiniteLimits R := inferInstance
  have : IsIso ((restrictFunctor U.ι).map b) :=
    isIso_restrict_of_isIso_app _ _ fun Z ↦ isIso_app_of_isIso_restrict a W _
      (Scheme.Hom.preimage_mono _ (Scheme.Opens.ι_image_le U Z))
  have : IsIso (R.map η) := by
    rw [(IsIso.inv_eq_of_inv_hom_id
      ((restrictAdjunction V.ι).left_triangle_components F)).symm]
    infer_instance
  have := isIso_map_pullbackSnd R η b
  exact ⟨Limits.pullback η b, inferInstance, Limits.pullback.fst η b,
    isIso_map_pullbackFst (restrictFunctor U.ι) η b, isFinitePresentation_of_modulesIso
      (asIso (R.map (Limits.pullback.snd η b)) ≪≫ (restrictFunctorAdjCounitIso V.ι).app A).symm hA⟩

/-- Let `F` be a quasi-coherent module that is finitely presented on a quasi-compact open `U`, and
let `S` be a finite set of affine opens. There is a morphism to `F` from a quasi-coherent module
that is an isomorphism on `U` and whose source is finitely presented on the union of `U` and `S`. -/
private lemma exists_isFinitePresentation_restrict_sup_iSup [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens) (hU : IsCompact U.1)
    [(F.restrict U.ι).IsFinitePresentation] (S : Finset X.affineOpens) :
    ∃ (H : X.Modules) (_ : H.IsQuasicoherent) (p : H ⟶ F),
      IsIso ((restrictFunctor U.ι).map p) ∧
      (H.restrict (U ⊔ ⨆ V ∈ S, (V : X.Opens)).ι).IsFinitePresentation := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F, inferInstance, 𝟙 F, by infer_instance, ?_⟩
    rw [show U ⊔ ⨆ V ∈ (∅ : Finset X.affineOpens), (V : X.Opens) = U by simp]
    infer_instance
  | @insert V S _ ih =>
    obtain ⟨H, hH, p, hp, hfp⟩ := ih
    let W : X.Opens := U ⊔ ⨆ V ∈ S, (V : X.Opens)
    have hW : IsCompact W.1 := hU.union <| by
      simpa only [Opens.coe_iSup] using S.isCompact_biUnion fun V _ ↦ V.2.isCompact
    have : (H.restrict W.ι).IsFinitePresentation := hfp
    obtain ⟨K, hK, q, hq, hKV⟩ := extendFinitePresentationLocus H W V.1 hW V.2
    have : IsIso ((restrictFunctor U.ι).map q) :=
      isIso_restrict_of_le q (show U ≤ W from le_sup_left)
    have : (K.restrict W.ι).IsFinitePresentation :=
      isFinitePresentation_of_modulesIso (asIso ((restrictFunctor W.ι).map q)).symm hfp
    refine ⟨K, hK, q ≫ p, by rw [Functor.map_comp]; infer_instance, ?_⟩
    rw [Finset.iSup_insert, sup_left_comm, sup_comm]
    exact isFinitePresentation_restrict_sup K W V.1

/-- Let `F` be quasi-coherent, and finitely presented on a quasi-compact open `U`. There is a
morphism to `F` from a finitely presented module that is an isomorphism on `U`. -/
private lemma exists_finitePresentation_model [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens) (hU : IsCompact U.1)
    [(F.restrict U.ι).IsFinitePresentation] :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (p : G ⟶ F),
      IsIso ((restrictFunctor U.ι).map p) := by
  obtain ⟨S, hS, hcover⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact (⊤ : X.Opens).1 from isCompact_univ)
  obtain ⟨H, hH, p, hp, hfp⟩ := exists_isFinitePresentation_restrict_sup_iSup F U hU hS.toFinset
  have htop : (U ⊔ ⨆ V ∈ hS.toFinset, (V : X.Opens)) = ⊤ := by
    simpa using congrArg (fun W : X.Opens ↦ U ⊔ W) hcover.symm
  have : (H.restrict (⊤ : X.Opens).ι).IsFinitePresentation := by rwa [htop] at hfp
  exact ⟨H, isFinitePresentation_of_isOpenCover H (fun _ : Bool ↦ ⊤)
    (by simp [IsOpenCover]) (fun _ ↦ inferInstance), p, hp⟩

/-- Let `F` be a quasi-coherent module on a quasi-compact and quasi-separated scheme, `U` a
quasi-compact open and `φ : G ⟶ F|_U` a morphism from a finitely presented module. Then `φ` is the
restriction of a morphism `G' ⟶ F` from a finitely presented module `G'` that restricts to `G`
([Stacks, Tag 01PI], [EGA, I 9.4.8]). -/
@[stacks 01PI]
theorem exists_finitePresentation_extension_of_hom [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens) (hU : IsCompact U.1)
    (G : U.toScheme.Modules) [G.IsFinitePresentation] (φ : G ⟶ F.restrict U.ι) :
    ∃ (G' : X.Modules) (_ : G'.IsFinitePresentation)
      (φ' : G' ⟶ F) (e : G'.restrict U.ι ≅ G),
      e.hom ≫ φ = (restrictFunctor U.ι).map φ' := by
  have := quasiCompact_opens_ι hU
  have hG : G.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation G
  obtain ⟨H, hH, ψ, ⟨e, he⟩⟩ := exists_quasicoherent_extension U.ι F G φ
  have : H.IsQuasicoherent := hH
  have : (H.restrict U.ι).IsFinitePresentation :=
    isFinitePresentation_of_modulesIso e.symm inferInstance
  obtain ⟨K, hK, p, hp⟩ := exists_finitePresentation_model H U hU
  have : IsIso ((restrictFunctor U.ι).map p) := hp
  refine ⟨K, hK, p ≫ ψ, asIso ((restrictFunctor U.ι).map p) ≪≫ e, ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Category.assoc, he, Functor.map_comp]

end AlgebraicGeometry

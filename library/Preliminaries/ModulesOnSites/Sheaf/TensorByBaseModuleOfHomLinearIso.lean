/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorByBaseModuleOfHomLinearIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.DifferentialGradedAlgebra.DifferentialGraded.HomRepresentation
public import Preliminaries.DifferentialGradedAlgebra.Module.Product
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.ModulesOnSites.ComplexesDGCategoryBaseRing
public import Preliminaries.ModulesOnSites.Sheaf.TensorByBaseModuleLinearIso

/-!
# The functor `M ↦ F ⊗_R M` is linear
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory TensorProduct
open DCAG.PresheafOfModules.ChangeOfRings
open scoped IsMulCommutative

universe v u w

namespace DCAG.TensorByBaseModule

open DCAG.Presheaf (isLocallyInjective_of_injective_app isLocallySurjective_of_surjective_app)

variable {C : Type u} [Category.{v} C]

section MultOfHom

variable (R : Type w) [CommRing R] (O : Cᵒᵖ ⥤ CommRingCat.{w})

/-- A morphism from the constant presheaf `R` respects restriction. -/
theorem app_eq_comp_map (θ : constantRingPresheaf (C := C) R ⟶ O) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    θ.app Y = θ.app X ≫ O.map f :=
  (Category.id_comp (θ.app Y)).symm.trans (θ.naturality f)

/-- The restriction of the image of `r` is the image of `r`. -/
theorem map_app_apply (θ : constantRingPresheaf (C := C) R ⟶ O) {X Y : Cᵒᵖ} (f : X ⟶ Y) (r : R) :
    (O.map f).hom ((θ.app X).hom r) = (θ.app Y).hom r :=
  (ConcreteCategory.congr_hom (app_eq_comp_map R O θ f) r).symm

/-- Multiplication by `r` on a presheaf of modules. -/
def presheafMultOfHom (θ : constantRingPresheaf (C := C) R ⟶ O) (r : R) (N : PMod O) : N ⟶ N where
  app X := ModuleCat.ofHom
    { toFun := fun x ↦ ((θ.app X).hom r) • x
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun c x ↦ by
        dsimp
        rw [smul_comm] }
  naturality {X Y} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change ((θ.app Y).hom r) • N.map f x = N.map f (((θ.app X).hom r) • x)
    rw [PresheafOfModules.map_smul]
    congr 1
    change _ = ((ringPresheaf O).map f).hom _
    exact (map_app_apply R O θ f r).symm

/-- `presheafMultOfHom R O θ r N` takes `x` to `θ(r) • x`. -/
@[simp]
theorem presheafMultOfHom_app_apply (θ : constantRingPresheaf (C := C) R ⟶ O) (r : R) (N : PMod O)
    (X : Cᵒᵖ) (x : N.obj X) :
    ((presheafMultOfHom R O θ r N).app X).hom x = ((θ.app X).hom r) • x :=
  rfl

/-- Multiplication by `r` commutes with morphisms. -/
theorem presheafMultOfHom_comp (θ : constantRingPresheaf (C := C) R ⟶ O) (r : R)
    {N N' : PMod O} (f : N ⟶ N') :
    presheafMultOfHom R O θ r N ≫ f = f ≫ presheafMultOfHom R O θ r N' := by
  ext X x
  change (f.app X).hom (((θ.app X).hom r) • x) = ((θ.app X).hom r) • (f.app X).hom x
  exact (f.app X).hom.map_smul _ x

/-- The tensor product with `F` respects multiplication by `r`. -/
theorem tensorLeft_map_presheafMultOfHom (θ : constantRingPresheaf (C := C) R ⟶ O) (r : R)
    (F : PMod O) (N : PMod O) :
    (tensorLeft F).map (presheafMultOfHom R O θ r N)
      = presheafMultOfHom R O θ r ((tensorLeft F).obj N) := by
  refine PresheafOfModules.hom_ext fun X ↦ ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun s t ↦ ?_)
  change s ⊗ₜ[O.obj X] (((θ.app X).hom r) • t) = ((θ.app X).hom r) • (s ⊗ₜ[O.obj X] t)
  exact TensorProduct.tmul_smul _ s t

end MultOfHom

section Site

variable (R : Type w) [CommRing R] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] (O : Sheaf J CommRingCat.{w})
  (𝓕 : SheafOfModules.{w} (ringSheaf J O)) (θ : constantRingPresheaf (C := C) R ⟶ O.obj)

attribute [local instance] isMulCommutativeRingSheafObj

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Extension of scalars of constant presheaves respects multiplication by `r`. -/
theorem changeOfRings_constantModulePresheaf_map_smul_id_ofHom (N : ModuleCat.{w} R) (r : R) :
    (changeOfRings θ).map ((constantModulePresheaf (C := C) R).map (r • 𝟙 N))
      = presheafMultOfHom R O.obj θ r
          ((changeOfRings θ).obj ((constantModulePresheaf (C := C) R).obj N)) := by
  refine (homEquivCore θ _ _).injective ?_
  ext X x
  let := (θ.app X).hom.toAlgebra
  let r' : ((constantRingPresheaf (C := C) R).obj X : Type w) := r
  have hc : ((θ.app X).hom r : O.obj.obj X) = r' • (1 : O.obj.obj X) :=
    ((Algebra.smul_def ..).trans (mul_one _)).symm
  have h1 : ((θ.app X).hom r) •
        ((1 : O.obj.obj X) ⊗ₜ[(constantRingPresheaf (C := C) R).obj X] x)
      = (1 : O.obj.obj X) ⊗ₜ[(constantRingPresheaf (C := C) R).obj X] (r' • x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hc, TensorProduct.smul_tmul]
  change (unitApp θ ((changeOfRings θ).map
      ((constantModulePresheaf (C := C) R).map (r • 𝟙 N))) X).hom x
    = (unitApp θ (presheafMultOfHom R O.obj θ r _) X).hom x
  rw [unitApp_apply, unitApp_apply]
  change (((changeOfRings θ).map
      ((constantModulePresheaf (C := C) R).map (r • 𝟙 N))).app X).hom
        ((1 : O.obj.obj X) ⊗ₜ[(constantRingPresheaf (C := C) R).obj X] x)
    = ((θ.app X).hom r) •
      ((1 : O.obj.obj X) ⊗ₜ[(constantRingPresheaf (C := C) R).obj X] x)
  rw [h1, show (((changeOfRings θ).map
          ((constantModulePresheaf (C := C) R).map (r • 𝟙 N))).app X).hom
            ((1 : O.obj.obj X) ⊗ₜ[(constantRingPresheaf (C := C) R).obj X] x)
        = (1 : O.obj.obj X) ⊗ₜ[(constantRingPresheaf (C := C) R).obj X]
          ((((constantModulePresheaf (C := C) R).map (r • 𝟙 N)).app X).hom x) from
      cofHom_app_tmul _ _ X _ x]
  refine congrArg (fun y ↦ (1 : O.obj.obj X) ⊗ₜ[(constantRingPresheaf (C := C) R).obj X] y) ?_
  exact congrArg (fun φ ↦ φ x) (ModuleCat.hom_smul r (𝟙 N))

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The functor `M ↦ F ⊗_R M` on presheaves respects multiplication by `r`. -/
theorem tensorByBaseModulePresheafOfHom_map_smul_id (N : ModuleCat.{w} R) (r : R) :
    (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).map (r • 𝟙 N)
      = presheafMultOfHom R O.obj θ r
          ((tensorByBaseModulePresheafOfHom R J O 𝓕 θ).obj N) := by
  change (tensorLeft 𝓕.val).map ((changeOfRings θ).map
      ((constantModulePresheaf (C := C) R).map (r • 𝟙 N))) = _
  rw [changeOfRings_constantModulePresheaf_map_smul_id_ofHom,
    tensorLeft_map_presheafMultOfHom]
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The functor `M ↦ F ⊗_R M` on presheaves takes `r • φ` to `r` times the image of `φ`. -/
theorem tensorByBaseModulePresheafOfHom_map_smul {M N : ModuleCat.{w} R} (r : R) (φ : M ⟶ N) :
    (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).map (r • φ) =
      presheafMultOfHom R O.obj θ r ((tensorByBaseModulePresheafOfHom R J O 𝓕 θ).obj M) ≫
        (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).map φ := by
  have key : r • φ = φ ≫ (r • 𝟙 N) := by
    rw [Linear.comp_smul, Category.comp_id]
  rw [key, Functor.map_comp, tensorByBaseModulePresheafOfHom_map_smul_id,
    presheafMultOfHom_comp]

/-- The ring homomorphism from `R` to the global sections of `O`. -/
def globalSectionRingHomOfHom :
    R →+* ↥(DCAG.Cohomology.SiteModules.GlobalSectionRing (ringSheaf J O)) where
  toFun r := ⟨fun X ↦ (θ.app X).hom r, fun {_ _} f ↦ map_app_apply R O.obj θ f r⟩
  map_one' := Subtype.ext (funext fun X ↦ map_one (θ.app X).hom)
  map_mul' r s := Subtype.ext (funext fun X ↦ map_mul (θ.app X).hom r s)
  map_zero' := Subtype.ext (funext fun X ↦ map_zero (θ.app X).hom)
  map_add' r s := Subtype.ext (funext fun X ↦ map_add (θ.app X).hom r s)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The value of the global section of `r` over `X` is `θ_X(r)`. -/
@[simp]
theorem globalSectionRingHomOfHom_val (r : R) (X : Cᵒᵖ) :
    (globalSectionRingHomOfHom R J O θ r).val X = (θ.app X).hom r :=
  rfl

section Sheafify

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- Multiplication by the global section of `r` on a sheaf is multiplication by `r` on the presheaf.
-/
theorem forget_map_globalSmulOfHom (r : R) (G : SheafOfModules.{w} (ringSheaf J O)) :
    (SheafOfModules.forget (ringSheaf J O) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).map
        (DCAG.Cohomology.SiteModules.globalSmul (ringSheaf J O)
          (globalSectionRingHomOfHom R J O θ r) G)
      = presheafMultOfHom R O.obj θ r
        ((SheafOfModules.forget (ringSheaf J O) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).obj G) := by
  ext X x
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Sheafification respects multiplication by `r`. -/
theorem sheafify_map_presheafMultOfHom (r : R) (N : PMod O.obj) :
    (sheafify J O).map (presheafMultOfHom R O.obj θ r N)
      = DCAG.Cohomology.SiteModules.globalSmul (ringSheaf J O)
        (globalSectionRingHomOfHom R J O θ r) ((sheafify J O).obj N) := by
  change (PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).map
      (presheafMultOfHom R O.obj θ r N)
    = DCAG.Cohomology.SiteModules.globalSmul (ringSheaf J O)
      (globalSectionRingHomOfHom R J O θ r)
      ((PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).obj N)
  refine ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf J O).obj)).homEquiv N _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, forget_map_globalSmulOfHom]
  exact Eq.trans
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).unit.naturality
      (presheafMultOfHom R O.obj θ r N)).symm)
    (presheafMultOfHom_comp R O.obj θ r
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).unit.app N))

/-- Sheaves of `O`-modules form an `R`-linear category. -/
@[instance_reducible]
def linearOfHom : Linear R (SheafOfModules.{w} (ringSheaf J O)) :=
  letI : Linear ↥(DCAG.Cohomology.SiteModules.GlobalSectionRing (ringSheaf J O))
      (SheafOfModules.{w} (ringSheaf J O)) :=
    DCAG.Cohomology.SiteModules.linearSheafOfModules (ringSheaf J O)
  Linear.ofRingHom (globalSectionRingHomOfHom R J O θ)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The functor `M ↦ F ⊗_R M` is `R`-linear. -/
theorem tensorByBaseModuleOfHom_linear :
    letI := linearOfHom R J O θ
    Functor.Linear R (tensorByBaseModuleOfHom R J O 𝓕 θ) := by
  let := linearOfHom R J O θ
  refine ⟨fun {M N} φ r ↦ ?_⟩
  change (sheafify J O).map ((tensorByBaseModulePresheafOfHom R J O 𝓕 θ).map (r • φ)) = _
  rw [tensorByBaseModulePresheafOfHom_map_smul, Functor.map_comp,
    sheafify_map_presheafMultOfHom]
  rfl

/-! ### Gluing a comparison into the tensor product -/

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- A locally bijective morphism from the presheaf `F ⊗_R M` to a sheaf `G` gives an isomorphism
from the sheaf. -/
theorem isIso_sheafificationHomEquiv_symm_ofHom (M : ModuleCat.{w} R)
    (G : SheafOfModules.{w} (ringSheaf J O))
    (Φ : (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).obj M ⟶
      (PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).obj
        ((SheafOfModules.forget (ringSheaf J O)).obj G))
    [Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringSheaf J O).obj).map Φ)]
    [Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (ringSheaf J O).obj).map Φ)] :
    IsIso ((PresheafOfModules.sheafificationHomEquiv (𝟙 (ringSheaf J O).obj)).symm Φ) := by
  have hiso : IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf (ringSheaf J O).obj).map Φ)) :=
    (J.W_iff _).mp (J.W_of_isLocallyBijective _)
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{w} (ringSheaf J O)),
    PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  change IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf (ringSheaf J O).obj).map Φ) ≫
    (sheafificationAdjunction J AddCommGrpCat.{w}).counit.app
      ((SheafOfModules.toSheaf (ringSheaf J O)).obj G))
  exact IsIso.comp_isIso' hiso (isIso_sheafificationAdjunction_counit _)

/-- A sheaf `G` with a locally bijective morphism from the presheaf `F ⊗_R M` is the sheaf `F ⊗_R
M`. -/
noncomputable def tensorByBaseModuleIsoOfHom (M : ModuleCat.{w} R)
    (G : SheafOfModules.{w} (ringSheaf J O))
    (Φ : (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).obj M ⟶
      (PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).obj
        ((SheafOfModules.forget (ringSheaf J O)).obj G))
    [Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringSheaf J O).obj).map Φ)]
    [Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (ringSheaf J O).obj).map Φ)] :
    (tensorByBaseModuleOfHom R J O 𝓕 θ).obj M ≅ G :=
  @asIso _ _ _ _ ((PresheafOfModules.sheafificationHomEquiv (𝟙 (ringSheaf J O).obj)).symm Φ)
    (isIso_sheafificationHomEquiv_symm_ofHom R J O 𝓕 θ M G Φ)

/-- A sheaf `G` with a morphism from the presheaf `F ⊗_R M` that is bijective over a family of
objects that cover all others is the sheaf `F ⊗_R M`. -/
noncomputable def tensorByBaseModuleIsoOfBijectiveAppOfHom (M : ModuleCat.{w} R)
    (G : SheafOfModules.{w} (ringSheaf J O))
    (Φ : (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).obj M ⟶
      (PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).obj
        ((SheafOfModules.forget (ringSheaf J O)).obj G))
    (P : C → Prop)
    (hcov : ∀ X : C, Sieve.generate (fun {W : C} (_ : W ⟶ X) ↦ P W) ∈ J X)
    (hbij : ∀ W : C, P W → Function.Bijective (Φ.app (op W)).hom) :
    (tensorByBaseModuleOfHom R J O 𝓕 θ).obj M ≅ G :=
  haveI := isLocallyInjective_of_injective_app J
    ((PresheafOfModules.toPresheaf (ringSheaf J O).obj).map Φ) P hcov
    (fun W hW ↦ (hbij W hW).1)
  haveI := isLocallySurjective_of_surjective_app J
    ((PresheafOfModules.toPresheaf (ringSheaf J O).obj).map Φ) P hcov
    (fun W hW ↦ (hbij W hW).2)
  tensorByBaseModuleIsoOfHom R J O 𝓕 θ M G Φ

end Sheafify

end Site

end DCAG.TensorByBaseModule

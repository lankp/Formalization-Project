/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineQuasicoherentDerivedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChangeEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChangeUnderived
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.DerivedCategories.BaseChangePathComparison
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent

/-!
# Affine base change for derived associated modules

Let `g : U' ⟶ U` be a morphism of affine schemes in the big fppf site over `S`, with rings of global
functions `R` and `R'`, and let `Φ_R : D(R) ⥤ D(𝒪_U)` be the derived associated-module functor on
the algebraic space that `U` represents.  Then `Lg^*(Φ_R K) ≅ Φ_{R'}(K ⊗^L_R R')`, naturally in `K ∈
D(R)`.

## Main definitions

* `AlgebraicGeometry.Space.representedAffineAssociatedPullbackIso`: `g^*(M^~) ≅ (R' ⊗_R M)^~`
* `AlgebraicGeometry.Space.representedAffineDerivedBaseChangeHom`: the base change map
* `AlgebraicGeometry.Space.representedAffineDerivedBaseChangeIso`: the base change isomorphism

## Main results

* `AlgebraicGeometry.Space.isIso_representedAffineDerivedBaseChangeHom`
* `AlgebraicGeometry.Space.isIso_of_isIso_app_singleFunctor_of_adjunction`: a natural transformation
  between left adjoints on `D(R)` is an isomorphism if it is one at every `R[q]`

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u

namespace AlgebraicGeometry.Space

/-! ### A morphism of left adjoints out of `D(R)` invertible on the `R[q]` -/

/-- The `R`-module `R` is projective. -/
private theorem projective_of_self {R : Type u} [CommRing R] : Projective (ModuleCat.of R R) :=
  ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{1} _)

section General

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- A natural transformation that is an isomorphism at `Y` is one at every object isomorphic to `Y`.
-/
theorem isIso_app_of_iso_of_isIso_app {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (τ : F ⟶ G) {X Y : C} (e : X ≅ Y) [IsIso (τ.app Y)] : IsIso (τ.app X) := by
  have : τ.app X = F.map e.hom ≫ τ.app Y ≫ G.map e.inv := by
    rw [← Category.assoc, τ.naturality e.hom, Category.assoc, ← Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [this]
  infer_instance

/-- A morphism `f` of `D(R)` is an isomorphism if composition with `f` is bijective on the morphisms
out of `R[q]` for every `q`. -/
theorem isIso_of_bijective_comp_singleFunctor {M N : DerivedCategory (ModuleCat.{u} R)}
    (f : M ⟶ N) (hf : ∀ q : ℤ, Function.Bijective
      (fun g : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R) ⟶ M ↦ g ≫ f)) :
    IsIso f := by
  have : Projective (ModuleCat.of R R) := projective_of_self
  rw [DerivedCategory.isIso_iff]
  intro q
  refine isIso_of_bijective_comp_moduleCat _ ?_
  have h₁ := DerivedCategory.bijective_homologyFromSingle_of_projective (ModuleCat.of R R) M q
  have h₂ := DerivedCategory.bijective_homologyFromSingle_of_projective (ModuleCat.of R R) N q
  have hk : (DerivedCategory.homologyFromSingle (ModuleCat.of R R) _ q) ∘
      (fun g : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R) ⟶ M ↦ g ≫ f) =
      (fun g ↦ g ≫ (DerivedCategory.homologyFunctor _ q).map f) ∘
        (DerivedCategory.homologyFromSingle (ModuleCat.of R R) M q) := by
    funext g
    exact DerivedCategory.homologyFromSingle_comp (ModuleCat.of R R) M q g f
  have := h₂.comp (hf q)
  rw [hk] at this
  exact (Function.Bijective.of_comp_iff _ h₁).mp this

/-- A natural transformation between two left adjoints on `D(R)` is an isomorphism if it is one at
`R[q]` for every `q`. -/
theorem isIso_of_isIso_app_singleFunctor_of_adjunction {T : Type*} [Category T]
    {L₁ L₂ : DerivedCategory (ModuleCat.{u} R) ⥤ T} {R₁ R₂ : T ⥤ DerivedCategory (ModuleCat.{u} R)}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (τ : L₁ ⟶ L₂)
    (hτ : ∀ q : ℤ, IsIso (τ.app ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R)))) :
    IsIso τ := by
  suffices IsIso (conjugateEquiv adj₂ adj₁ τ) from conjugateEquiv_of_iso adj₂ adj₁ τ
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun E ↦ ?_
  refine isIso_of_bijective_comp_singleFunctor _ fun q ↦ ?_
  set X := (DerivedCategory.singleFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)
  have hk : (fun g : X ⟶ R₂.obj E ↦ g ≫ (conjugateEquiv adj₂ adj₁ τ).app E) =
      (adj₁.homEquiv X E) ∘ (fun h : L₂.obj X ⟶ E ↦ τ.app X ≫ h) ∘ (adj₂.homEquiv X E).symm := by
    funext g
    obtain ⟨h, rfl⟩ := (adj₂.homEquiv X E).surjective g
    rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    rw [Category.assoc, (conjugateEquiv adj₂ adj₁ τ).naturality h, ← Category.assoc,
      unit_conjugateEquiv adj₂ adj₁ τ X, Category.assoc]
  rw [hk]
  have := hτ q
  exact (adj₁.homEquiv X E).bijective.comp
    ((bijective_iso_comp (asIso (τ.app X))).comp (adj₂.homEquiv X E).symm.bijective)

end General

/-! ### Normalizing an isomorphism `G ∘ Φ ≅ Φ' ∘ (B ⊗_A -)` at the unit -/

section Normalization

variable {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')

/-- An endomorphism of the `A'`-module `A'` is multiplication by its value at `1`. -/
private theorem hom_apply_eq_mul_hom_one (f : ModuleCat.of A' A' ⟶ ModuleCat.of A' A') (x : A') :
    f x = x * f 1 := by
  conv_lhs => rw [← mul_one x]
  exact f.hom.map_smul x 1

/-- The automorphism of the functor `A' ⊗_A -` that multiplication by a unit of `A'` gives. -/
def extendScalarsUnitIso (c : A'ˣ) :
    ModuleCat.extendScalars.{u, u, u} φ ≅ ModuleCat.extendScalars φ :=
  NatIso.ofComponents (fun M ↦
    { hom := (c : A') • 𝟙 _
      inv := ((c⁻¹ : A'ˣ) : A') • 𝟙 _
      hom_inv_id := by rw [Linear.smul_comp, Category.id_comp, smul_smul, Units.mul_inv, one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Category.id_comp, smul_smul, Units.inv_mul, one_smul] })
    (fun f ↦ by
      dsimp only
      rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])

variable {D C : Type*} [Category* C] [Category* D] {Φ : ModuleCat.{u} A ⥤ C}
  {Φ' : ModuleCat.{u} A' ⥤ D} (hΦ' : Φ'.FullyFaithful) {G : C ⥤ D}
  (ρ : Φ ⋙ G ≅ ModuleCat.extendScalars.{u, u, u} φ ⋙ Φ')
  (θ : G.obj (Φ.obj (ModuleCat.of A A)) ≅ Φ'.obj (ModuleCat.of A' A'))

/-- The automorphism of the `A'`-module `A'` by which `ρ` at `A` differs from `θ`. -/
def normalizationIso : ModuleCat.of A' A' ≅ ModuleCat.of A' A' :=
  hΦ'.preimageIso (θ.symm ≪≫ ρ.app (ModuleCat.of A A) ≪≫
    Φ'.mapIso (RingHom.extendScalarsRingIso φ))

/-- The automorphism `normalizationIso` is multiplication by its value at `1`. -/
theorem normalizationIso_hom_apply (x : A') :
    (normalizationIso φ hΦ' ρ θ).hom x = x * (normalizationIso φ hΦ' ρ θ).hom 1 :=
  hom_apply_eq_mul_hom_one _ x

/-- The inverse of `normalizationIso` is multiplication by its value at `1`. -/
theorem normalizationIso_inv_apply (x : A') :
    (normalizationIso φ hΦ' ρ θ).inv x = x * (normalizationIso φ hΦ' ρ θ).inv 1 :=
  hom_apply_eq_mul_hom_one _ x

/-- The unit of `A'` by which `ρ` at `A` differs from `θ`. -/
def normalizationUnit : A'ˣ where
  val := (normalizationIso φ hΦ' ρ θ).hom 1
  inv := (normalizationIso φ hΦ' ρ θ).inv 1
  val_inv := by
    rw [mul_comm, ← normalizationIso_hom_apply]
    exact congrArg (fun g ↦ g.hom 1) (normalizationIso φ hΦ' ρ θ).inv_hom_id
  inv_val := by
    rw [mul_comm, ← normalizationIso_inv_apply]
    exact congrArg (fun g ↦ g.hom 1) (normalizationIso φ hΦ' ρ θ).hom_inv_id

/-- The isomorphism `ρ` followed by multiplication by the inverse of `normalizationUnit`. -/
def normalizedIso : Φ ⋙ G ≅ ModuleCat.extendScalars.{u, u, u} φ ⋙ Φ' :=
  ρ ≪≫ Functor.isoWhiskerRight (extendScalarsUnitIso φ (normalizationUnit φ hΦ' ρ θ)⁻¹) Φ'

end Normalization

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {U' U : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]
  (g : U' ⟶ U)

/-- The ring map `Γ(U, 𝒪) ⟶ Γ(U', 𝒪)` that `g : U' ⟶ U` induces. -/
abbrev representedAffineCommRingCatHom :
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) ⟶ Γ((BigFppfOver.toScheme B S hS).obj U', ⊤) :=
  Scheme.Hom.appTop ((BigFppfOver.toScheme B S hS).map g)

/-- The isomorphism `g^*(R^~) ≅ R'^~`. -/
def representedAffinePullbackUnitIso :
    (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS _)
        (Y := smallEtaleRingedTopos B S hS _)
        (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)).toModulesHom).obj
      ((representedAffineAssociated B S hS U).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) ≅
      (representedAffineAssociated B S hS U').obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)) :=
  (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
      (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _)
      (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)).toModulesHom).mapIso
      (representedAffineAssociatedObjUnitIso B S hS U) ≪≫
    (DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
      (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)).toModulesHom).symm ≪≫
    (representedAffineAssociatedObjUnitIso B S hS U').symm

/-- For a morphism `g : U' ⟶ U` of affine schemes with rings of global functions `R` and `R'`,
`g^*(M^~) ≅ (R' ⊗_R M)^~`, naturally in the `R`-module `M`. -/
def representedAffineAssociatedPullbackIso :
    representedAffineAssociated B S hS U ⋙
        DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
          (X := smallEtaleRingedTopos B S hS _)
          (Y := smallEtaleRingedTopos B S hS _)
          (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)).toModulesHom ≅
      ModuleCat.extendScalars (representedAffineCommRingCatHom B S hS g).hom ⋙
        representedAffineAssociated B S hS U' :=
  normalizedIso (representedAffineCommRingCatHom B S hS g).hom
    (representedAffineAssociatedFullyFaithful B S hS U')
    (  Functor.isoWhiskerLeft (representedAffineAssociated B S hS U)
      (pullbackModulesIsoModulePullback B S hS (representedSpaceMap B S hS g)) ≪≫
    (Functor.associator (DCAG.AlgebraicGeometry.AffineTilde.tildeOf _)
      (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
        (representedSmallEtaleModuleEquivalence B S hS U).functor) _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (representedSmallEtaleModuleEquivalencePullbackIso B S hS g) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (_root_.AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso
        (associatedBigEtaleSite B) g.left).symm _ ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DCAG.AlgebraicGeometry.AffineTilde.tildeOfPullbackIso
      ((BigFppfOver.toScheme B S hS).map g)) _ ≪≫
    Functor.associator _ _ _)
    (representedAffinePullbackUnitIso B S hS g)

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

/-- The functor `R' ⊗_R -` is additive. -/
local instance additive_extendScalars_representedAffineRingHom :
    (ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS g).hom).Additive :=
  (ModuleCat.extendRestrictScalarsAdj
    (representedAffineCommRingCatHom B S hS g).hom).left_adjoint_additive

/-- The associated-module functor is additive. -/
local instance additive_representedAffineAssociated' (V : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] :
    (representedAffineAssociated B S hS V).Additive :=
  additive_representedAffineAssociated B S hS V

/-- The pullback of modules along `g` is additive. -/
local instance additive_pullbackModules_representedSpaceMap :
    (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
      (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _)
      (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)).toModulesHom).Additive :=
  pullbackModules_smallEtale_additive _

/-- The functor `M ↦ (R' ⊗_R M)^~` is additive. -/
local instance additive_extendScalars_comp_representedAffineAssociated :
    (ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS g).hom ⋙
      representedAffineAssociated B S hS U').Additive :=
  inferInstance

/-- The derived extension of scalars `- ⊗^L_R R'`. -/
abbrev representedAffineDerivedExtension :=
  CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    (representedAffineCommRingCatHom B S hS g).hom

/-- The functor from complexes of `Γ(V, 𝒪)`-modules to the homotopy category that takes associated
modules degreewise. -/
abbrev representedAffineHomotopyAssociated (V : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] :
    CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) ℤ ⥤
      HomotopyCategory (Modules.{u, u} B S hS (yoneda.obj V) (isAlgebraicSpace_yoneda B S hS V))
        (ComplexShape.up ℤ) :=
  (representedAffineAssociated B S hS V).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomotopyCategory.quotient _ _

/-- The derived associated-module functor `Φ_R` takes a complex to its degreewise associated module.
-/
def representedAffineDerivedAssociatedFactors (V : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] :
    DerivedCategory.Q ⋙ representedAffineDerivedAssociated B S hS V ≅
      representedAffineHomotopyAssociated B S hS V ⋙ DerivedCategory.Qh :=
  (representedAffineAssociated B S hS V).mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso _).symm ≪≫
    (Functor.associator _ _ _).symm

/-- The isomorphism `g^*(K^~) ≅ (R' ⊗_R K)^~` for a complex `K` of `R`-modules. -/
def representedAffineComplexPullbackIso :
    (representedAffineAssociated B S hS U).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
          (X := smallEtaleRingedTopos B S hS _)
          (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS
            (representedSpaceMap B S hS g)).toModulesHom).mapHomologicalComplex
            (ComplexShape.up ℤ) ≅
      (ModuleCat.extendScalars.{u, u, u}
          (representedAffineCommRingCatHom B S hS g).hom).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        (representedAffineAssociated B S hS U').mapHomologicalComplex (ComplexShape.up ℤ) :=
  @Functor.mapHomologicalComplexCompIso _ _ _ _ _ _ _ _ _ _ _ _ _
      (representedAffineAssociatedPullbackIso B S hS g) _
      (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
        (pullbackModules_smallEtale_additive _))
      (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
        (additive_extendScalars_comp_representedAffineAssociated B S hS g))
      (ComplexShape.up ℤ) ≪≫
    (Functor.mapHomologicalComplexCompIso
      (F := ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS g).hom)
      (G := representedAffineAssociated B S hS U') (Iso.refl _) (ComplexShape.up ℤ)).symm

/-- The isomorphism `g^*(K^~) ≅ (R' ⊗_R K)^~` in the homotopy category. -/
def representedAffineHomotopyPullbackIso :
    representedAffineHomotopyAssociated B S hS U ⋙
        smallEtalePullbackMapHomotopy B S hS (representedSpaceMap B S hS g) ≅
      (ModuleCat.extendScalars.{u, u, u}
          (representedAffineCommRingCatHom B S hS g).hom).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ representedAffineHomotopyAssociated B S hS U' :=
  NatIso.ofComponents (fun K ↦ (HomotopyCategory.quotient
      (Modules.{u, u} B S hS (yoneda.obj U') (isAlgebraicSpace_yoneda B S hS U'))
      (ComplexShape.up ℤ)).mapIso ((representedAffineComplexPullbackIso B S hS g).app K))
    (fun φ ↦((HomotopyCategory.quotient _ _).map_comp _ _).symm.trans
      ((congrArg (HomotopyCategory.quotient
        (Modules.{u, u} B S hS (yoneda.obj U') (isAlgebraicSpace_yoneda B S hS U'))
        (ComplexShape.up ℤ)).map
        ((representedAffineComplexPullbackIso B S hS g).hom.naturality φ)).trans
        ((HomotopyCategory.quotient _ _).map_comp _ _)))

/-- The map `Lg^*(Φ_R K) ⟶ g^*(K^~) ≅ (R' ⊗_R K)^~` for a complex `K` of `R`-modules. -/
def representedAffineBaseChangeComparison :
    DerivedCategory.Q ⋙ (representedAffineDerivedAssociated B S hS U ⋙
        smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)) ⟶
      ((ModuleCat.extendScalars.{u, u, u}
          (representedAffineCommRingCatHom B S hS g).hom).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
        representedAffineDerivedAssociated B S hS U' :=
  DCAG.CategoryTheory.BaseChange.edgeComparison
    (representedAffineDerivedAssociatedFactors B S hS U)
    (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g))
    (smallEtaleDerivedModulePullbackComparison B S hS (representedSpaceMap B S hS g))
    (representedAffineHomotopyPullbackIso B S hS g).hom
    (representedAffineDerivedAssociatedFactors B S hS U')

/-- The value of `representedAffineBaseChangeComparison` at a complex. -/
theorem representedAffineBaseChangeComparison_app
    (K : CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ) :
    (representedAffineBaseChangeComparison B S hS g).app K =
      (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).map
          ((representedAffineDerivedAssociatedFactors B S hS U).hom.app K) ≫
        (smallEtaleDerivedModulePullbackComparison B S hS (representedSpaceMap B S hS g)).app
          ((representedAffineHomotopyAssociated B S hS U).obj K) ≫
        DerivedCategory.Qh.map ((representedAffineHomotopyPullbackIso B S hS g).hom.app K) ≫
        (representedAffineDerivedAssociatedFactors B S hS U').inv.app
          (((ModuleCat.extendScalars.{u, u, u}
            (representedAffineCommRingCatHom B S hS g).hom).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K) :=
  DCAG.CategoryTheory.BaseChange.edgeComparison_app _ _ _ _ _ K

/-- The functor `K ↦ Φ_{R'}(K ⊗^L_R R')` is a left derived functor of `K ↦ (R' ⊗_R K)^~`. -/
instance isLeftDerivedFunctor_representedAffineDerivedExtension_comp :
    ((representedAffineDerivedExtension B S hS g).functor ⋙
        representedAffineDerivedAssociated B S hS U').IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (representedAffineDerivedExtension B S hS g).comparison
          (representedAffineDerivedAssociated B S hS U'))
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) := by
  exact @CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_extension_postcomp.{u, u, u}
    _ _ _ _ (representedAffineCommRingCatHom B S hS g).hom _ _
    (representedAffineDerivedExtension B S hS g).functor
    (representedAffineDerivedExtension B S hS g).comparison
    (representedAffineDerivedExtension B S hS g).isLeftDerived _ _
    (representedAffineDerivedAssociated B S hS U')

/-- The base change morphism `Lg^*(Φ_R K) ⟶ Φ_{R'}(K ⊗^L_R R')`. -/
def representedAffineDerivedBaseChangeHom :
    representedAffineDerivedAssociated B S hS U ⋙
        smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g) ⟶
      (representedAffineDerivedExtension B S hS g).functor ⋙
        representedAffineDerivedAssociated B S hS U' :=
  Functor.leftDerivedLift _ ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (representedAffineDerivedExtension B S hS g).comparison
        (representedAffineDerivedAssociated B S hS U'))
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (representedAffineBaseChangeComparison B S hS g)

/-- The terms of the associated module of the complex `R[q]` are flat. -/
theorem isFlat_representedAffineAssociated_mapHomologicalComplex_single_X (q i : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS
        ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).O)
      ((((representedAffineAssociated B S hS U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor _ q).obj
          (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
            Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))).X i) := by
  by_cases h : i = q
  · subst h
    exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso _
      ((representedAffineAssociated B S hS U).mapIso
        (HomologicalComplex.singleObjXSelf _ _ _) ≪≫
        representedAffineAssociatedObjUnitIso B S hS U).symm
      (DCAG.SheafOfModules.isFlat_unit
        (smallEtaleRingedSite B S hS _ (isAlgebraicSpace_yoneda B S hS U)).O)
  · exact isFlat_of_isZero B S hS
      (Functor.map_isZero (representedAffineAssociated B S hS U)
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) q _ i h))

/-- The terms of the complex `M[q]` are projective if `M` is. -/
private theorem projective_singleFunctor_obj_X {C : Type*} [Category* C] [Abelian C] (M : C)
    [Projective M] (q i : ℤ) : Projective (((CochainComplex.singleFunctor C q).obj M).X i) := by
  by_cases h : i = q
  · subst h
    exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm inferInstance
  · exact Projective.of_iso ((isZero_zero _).iso
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)) inferInstance

/-- The map `Lg^*(Φ_R K) ⟶ (R' ⊗_R K)^~` is an isomorphism for `K = R[q]`. -/
private theorem isIso_representedAffineBaseChangeComparison_app_single (q : ℤ) :
    IsIso ((representedAffineBaseChangeComparison B S hS g).app
      ((CochainComplex.singleFunctor _ q).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))) := by
  set X := (CochainComplex.singleFunctor _ q).obj
    (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
  have hle : CochainComplex.IsStrictlyLE
      (((representedAffineAssociated B S hS U).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj X) q :=
    (CochainComplex.isStrictlyLE_iff _ q).2 fun i hi ↦
      Functor.map_isZero (representedAffineAssociated B S hS U)
        (CochainComplex.isZero_of_isStrictlyLE X q i hi)
  have := @isIso_smallEtaleDerivedModulePullbackComparison_app B S hS _ _
    (representedSpaceMap B S hS g) _
    (@smallEtaleModuleKFlat_of_isStrictlyLE B S hS
      ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
      (((representedAffineAssociated B S hS U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj X) q hle
      (isFlat_representedAffineAssociated_mapHomologicalComplex_single_X B S hS q))
  rw [representedAffineBaseChangeComparison_app]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    ((Functor.mapIso (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g))
      ((representedAffineDerivedAssociatedFactors B S hS U).app X)).isIso_hom)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ this (@IsIso.comp_isIso _ _ _ _ _ _ _
      ((Functor.mapIso DerivedCategory.Qh
        ((representedAffineHomotopyPullbackIso B S hS g).app X)).isIso_hom)
      ((representedAffineDerivedAssociatedFactors B S hS U').app _).isIso_inv))

/-- The base change map `Lg^*(Φ_R K) ⟶ Φ_{R'}(K ⊗^L_R R')` is an isomorphism for `K = R[q]`. -/
theorem isIso_representedAffineDerivedBaseChangeHom_app_Q_single (q : ℤ) :
    IsIso ((representedAffineDerivedBaseChangeHom B S hS g).app
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ q).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))))) := by
  set R₀ := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  set X := (CochainComplex.singleFunctor (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    q).obj R₀
  have : Projective R₀ := projective_of_self
  have : ∀ i, Projective (X.X i) := projective_singleFunctor_obj_X R₀ q
  have h₁ : IsIso (((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (representedAffineDerivedExtension B S hS g).comparison
        (representedAffineDerivedAssociated B S hS U')).app X) := by
    have := (representedAffineDerivedExtension B S hS g).comparison_isIso_of_projective X q
    dsimp
    infer_instance
  have h₂ := isIso_representedAffineBaseChangeComparison_app_single B S hS g q
  have hfac := Functor.leftDerived_fac_app _ ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (representedAffineDerivedExtension B S hS g).comparison
        (representedAffineDerivedAssociated B S hS U'))
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (representedAffineBaseChangeComparison B S hS g) X
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ h₁ h₂ hfac

/-- The base change map `Lg^*(Φ_R K) ⟶ Φ_{R'}(K ⊗^L_R R')` is an isomorphism. -/
instance isIso_representedAffineDerivedBaseChangeHom :
    IsIso (representedAffineDerivedBaseChangeHom B S hS g) := by
  refine isIso_of_isIso_app_singleFunctor_of_adjunction
    ((representedAffineDerivedAdjunction B S hS U).comp
      (smallEtaleDerivedModuleAdjunction B S hS (representedSpaceMap B S hS g)))
    ((@CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, u}
      _ _ _ _ (representedAffineCommRingCatHom B S hS g).hom _ _
      (representedAffineDerivedExtension B S hS g).functor
      (representedAffineDerivedExtension B S hS g).comparison
      (representedAffineDerivedExtension B S hS g).isLeftDerived).comp
      (representedAffineDerivedAdjunction B S hS U')) _ fun q ↦ ?_
  set R₀ := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  exact @isIso_app_of_iso_of_isIso_app _ _ _ _ _ _ (representedAffineDerivedBaseChangeHom B S hS g)
    _ _ ((DerivedCategory.singleFunctorIsoCompQ
      (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) q).app R₀)
    (isIso_representedAffineDerivedBaseChangeHom_app_Q_single B S hS g q)

/-- For a morphism `g : U' ⟶ U` of affine schemes with rings of global functions `R` and `R'`,
`Lg^*(Φ_R K) ≅ Φ_{R'}(K ⊗^L_R R')`, naturally in `K ∈ D(R)`. -/
def representedAffineDerivedBaseChangeIso :
    representedAffineDerivedAssociated B S hS U ⋙
        smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g) ≅
      (representedAffineDerivedExtension B S hS g).functor ⋙
        representedAffineDerivedAssociated B S hS U' :=
  asIso (representedAffineDerivedBaseChangeHom B S hS g)

end AlgebraicGeometry.Space

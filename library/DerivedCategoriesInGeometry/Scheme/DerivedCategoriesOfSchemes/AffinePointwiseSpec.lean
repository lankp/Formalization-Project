/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffinePointwiseSpec.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePointwiseRing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePointwiseTildeStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineSpecComposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.ModulesStalkTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.StalkLocalization
public import Preliminaries.CommutativeAlgebra.Category.Ring.PushoutTensorComparison

/-!
# The base change composition for a map of complexes

Let `R → A → A'`, `R → R' → A'` be a pushout square of rings, `M` a K-flat complex of `A`-modules,
`N` a complex of `A'`-modules and `ψ₀ : A' ⊗_A M ⟶ N`. If the maps on the cohomology of stalks that
`ψ₀` induces for the square of spectra (`AlgebraicGeometry.baseChangeCohomologyMap`, [Stacks, Tag
0DJ7]) are invertible, then the composition `Lg^*Rf_*M~ ⟶ Rf'_*L(g')^*M~ ⟶ Rf'_*N~` is an
isomorphism.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.isIso_comp_specMap_of_pointwise`: this statement.

## References

* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped ChangeOfRings
open RingedSpaceModuleAdjunction DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open RingTheory.TorIndependence

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- For a ring map `f : R ⟶ S` and `p ∈ Spec S`, the map `R ⟶ 𝒪_{Spec R, f(p)} ⟶ 𝒪_{Spec S, p}` is
`R ⟶ S ⟶ 𝒪_{Spec S, p}`. -/
theorem specStalkMap_toStalk {R S : CommRingCat.{u}} (f : R ⟶ S) (p : Spec S) :
    StructureSheaf.toStalk R ((Spec.map f) p) ≫ (Spec.map f).stalkMap p =
      f ≫ StructureSheaf.toStalk S p :=
  stalkMap_toStalk f p

/-- For `p = q` in `Spec R`, the identification `𝒪_{Spec R, p} ≅ 𝒪_{Spec R, q}` is compatible with
the maps from `R`. -/
theorem stalkCongr_toStalk {R : CommRingCat.{u}} {p q : Spec R} (h : p = q) :
    StructureSheaf.toStalk R p ≫ ((Spec R).presheaf.stalkCongr (.of_eq h)).hom =
      StructureSheaf.toStalk R q := by
  subst h
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl]
  exact Category.comp_id _

/-- The stalk of `Spec S` at `z` is the localization of `S` at the prime of `z`. -/
private theorem isLocalization_atPrime_toStalk {S : CommRingCat.{u}} (z : Spec S) :
    letI : Algebra S ((Spec S).presheaf.stalk z) := (StructureSheaf.toStalk S z).hom.toAlgebra
    haveI := z.isPrime
    IsLocalization.AtPrime ((Spec S).presheaf.stalk z) z.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk S z

variable {R A R' A' : CommRingCat.{u}} {a : R ⟶ A} {b : R ⟶ R'} {c : A ⟶ A'} {d : R' ⟶ A'}

/-- The stalk at `q` of the composite `(Spec c)^*M~ ≅ (A' ⊗_A M)~ ⟶ N~` sends the germ of `m` to the
germ of `ψ₀(1 ⊗ m)`. -/
theorem pullbackStalk_tildeMap_germ (M : CochainComplex (ModuleCat.{u} A) ℤ)
    (N : CochainComplex (ModuleCat.{u} A') ℤ)
    (ψ₀ : ((ModuleCat.extendScalars c.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ N)
    (q : Spec A') (p : ℤ) (m : M.X p) :
    ((((NatIso.mapHomologicalComplex (DCAG.ModuleSkyscraper.pullbackStalkIso (Spec.map c) q)
        (ComplexShape.up ℤ)).hom.app (((tilde.functor A).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) ≫
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor (Spec A') q).mapHomologicalComplex
        (ComplexShape.up ℤ)).map ((AlgebraicGeometry.tildePullbackComplexIso A A'
          c).hom.app M ≫ ((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).map ψ₀)).f
          p).hom ((1 : (Spec A').presheaf.stalk q) ⊗ₜ[(Spec A).presheaf.stalk ((Spec.map c) q),
            ((Spec.map c).stalkMap q).hom] ((tildeStalkMap M ((Spec.map c) q)).f p).hom m) =
      ((tildeStalkMap N q).f p).hom ((ψ₀.f p).hom ((1 : A') ⊗ₜ[A,c.hom] m)) := by
  let θ := (AlgebraicGeometry.tildePullbackComplexIso A A' c).hom.app M ≫
    ((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).map ψ₀
  refine (congrArg (fun z ↦ ((DCAG.ModuleSkyscraper.modulesStalkFunctor (Spec A') q).map
    (θ.f p)).hom z) (DCAG.ModuleSkyscraper.pullbackStalkIso_hom_app_one_tmul (Spec.map c) q
      (tilde (M.X p)) ⊤ trivial (tilde.toOpen (M.X p) ⊤ m))).trans ?_
  refine (DCAG.ModuleSkyscraper.stalkMapLinear_germ ((SheafOfModules.forget _).map (θ.f p)) q
    ((Spec.map c) ⁻¹ᵁ ⊤) trivial _).trans ?_
  have hθ : θ.f p = (pullbackTildeIso A A' c).hom.app (M.X p) ≫ tilde.map (ψ₀.f p) := by
    simp only [θ, HomologicalComplex.comp_f,
      AlgebraicGeometry.StandardModel.tildePullbackComplexIso_hom_app_f,
      Functor.mapHomologicalComplex_map_f]
    rfl
  rw [hθ]
  change (tilde (N.X p)).presheaf.germ ⊤ q trivial
    ((((pullbackTildeIso A A' c).hom.app (M.X p)).val.app (Opposite.op ⊤) ≫
        (tilde.map (ψ₀.f p)).val.app (Opposite.op ⊤)).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map c)).unit.app
          (tilde (M.X p))).val.app (Opposite.op ⊤)) (tilde.toOpen (M.X p) ⊤ m))) =
    (tilde (N.X p)).presheaf.germ ⊤ q trivial (tilde.toOpen (N.X p) ⊤ ((ψ₀.f p).hom
      ((1 : A') ⊗ₜ[A,c.hom] m)))
  exact congrArg (fun z ↦ (tilde (N.X p)).presheaf.germ ⊤ q trivial z)
    ((congrArg (fun z ↦ ((tilde.map (ψ₀.f p)).val.app (Opposite.op ⊤)).hom z)
      (pullbackTildeIso_hom_app_unit_toOpen A A' c (M.X p) m)).trans
      (congrArg (fun φ ↦ φ.hom ((1 : A') ⊗ₜ[A,c.hom] m)) (tilde.toOpen_map_app (ψ₀.f p) ⊤)))

/-- The map `B ⊗_A X ⟶ Y` adjoint to `g : X ⟶ Y` carries `1 ⊗ m` to `g(m)`. -/
theorem fromExtendScalars_one_tmul {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B} (g : X ⟶ (ModuleCat.restrictScalars f).obj Y)
    (m : X) :
    (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars f g).hom
      ((1 : B) ⊗ₜ[A,f] m) = g.hom m :=
  congrArg (fun h ↦ h.hom m) ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv f).apply_symm_apply g)

/-- The map of complexes `B ⊗_A M ⟶ Z`, `b ⊗ m ↦ b • κ(m)`, of a map `κ : M ⟶ Z` over `A ⟶ B`. -/
def extendScalarsLift {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M : CochainComplex (ModuleCat.{u} A) ℤ} {Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (κ : M ⟶ ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z) :
    ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ Z where
  f i := ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars f (κ.f i)
  comm' i j _ := by
    refine ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
    change (Z.d i j).hom (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars f (κ.f i)
      |>.hom ((1 : B) ⊗ₜ[A,f] m)) = (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
        f (κ.f j)).hom ((1 : B) ⊗ₜ[A,f] (M.d i j).hom m)
    rw [fromExtendScalars_one_tmul, fromExtendScalars_one_tmul]
    exact congrArg (fun φ ↦ φ.hom m) (κ.comm i j)

/-- The map `extendScalarsLift f κ` sends `1 ⊗ m` to `κ(m)`. -/
theorem extendScalarsLift_f_one_tmul {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M : CochainComplex (ModuleCat.{u} A) ℤ} {Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (κ : M ⟶ ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z)
    (i : ℤ) (m : M.X i) :
    ((extendScalarsLift f κ).f i).hom ((1 : B) ⊗ₜ[A,f] m) = (κ.f i).hom m :=
  fromExtendScalars_one_tmul f (κ.f i) m

/-- For a pushout square of rings the map `A ⊗_R R' → A'` is bijective. -/
private theorem bijective_baseChangeTensorRingMap_of_isPushout (h : IsPushout a b c d) :
    letI : Algebra R A := a.hom.toAlgebra
    letI : Algebra R R' := b.hom.toAlgebra
    letI : Algebra A A' := c.hom.toAlgebra
    letI : Algebra R' A' := d.hom.toAlgebra
    letI : Algebra R A' := (a ≫ c).hom.toAlgebra
    haveI : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun r ↦
      congrArg (fun k : R ⟶ A' ↦ k.hom r) h.w
    Function.Bijective (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')) := by
  let : Algebra R A := a.hom.toAlgebra
  let : Algebra R R' := b.hom.toAlgebra
  let : Algebra A A' := c.hom.toAlgebra
  let : Algebra R' A' := d.hom.toAlgebra
  let : Algebra R A' := (a ≫ c).hom.toAlgebra
  have : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun r ↦
    congrArg (fun k : R ⟶ A' ↦ k.hom r) h.w
  let e := CommRingCat.pushoutTensorLinearEquiv R A R' A' a b c d h
  have he : ⇑(baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')) = ⇑e :=
    funext fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul x y =>
        rw [baseChangeTensorRingMap_tmul]
        exact (CommRingCat.pushoutTensorLinearEquiv_tmul R A R' A' a b c d h x y).symm
  rw [he]
  exact e.bijective

/-- For `ψ₀ : A' ⊗_A M ⟶ N` and `x' ∈ Spec A'` there is a map `𝒪_{x'} ⊗_A M ⟶ N~_{x'}` sending `1 ⊗
m` to the germ of `ψ₀(1 ⊗ m)`. -/
private theorem exists_extendScalars_toStalk (M : CochainComplex (ModuleCat.{u} A) ℤ)
    (N : CochainComplex (ModuleCat.{u} A') ℤ)
    (ψ₀ : ((ModuleCat.extendScalars c.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ N)
    (x' : Spec A') :
    ∃ α : ((ModuleCat.extendScalars
        (c ≫ StructureSheaf.toStalk A' x').hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor (Spec A') x').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (((tilde.functor A').mapHomologicalComplex
          (ComplexShape.up ℤ)).obj N),
      ∀ i (m : M.X i), (α.f i).hom
        ((1 : (Spec A').presheaf.stalk x') ⊗ₜ[A,(c ≫ StructureSheaf.toStalk A' x').hom] m) =
        ((tildeStalkMap N x').f i).hom ((ψ₀.f i).hom ((1 : A') ⊗ₜ[A,c.hom] m)) := by
  let κ : M ⟶ ((ModuleCat.restrictScalars
      (c ≫ StructureSheaf.toStalk A' x').hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((DCAG.ModuleSkyscraper.modulesStalkFunctor (Spec A') x').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (((tilde.functor A').mapHomologicalComplex
          (ComplexShape.up ℤ)).obj N)) :=
    (Adjunction.mapHomologicalComplexAdjunction (ModuleCat.extendRestrictScalarsAdj c.hom)
      (ComplexShape.up ℤ)).unit.app M ≫
    ((ModuleCat.restrictScalars c.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ₀ ≫
    ((ModuleCat.restrictScalars c.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (tildeStalkMap N x')
  exact ⟨extendScalarsLift _ κ, extendScalarsLift_f_one_tmul _ κ⟩

section RingMaps

variable {R A R' A' R₀ : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing A'] [CommRing R₀]
  [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']
  [Algebra R R₀] [Algebra R₀ R'] [IsScalarTower R R₀ R'] [Module.Flat R R₀]
  {B R₁ A₁ R'₁ : Type u} [CommRing B] [CommRing R₁] [CommRing A₁] [CommRing R'₁]

/-- The lemma `bijective_localizedModule_map_of_isIso_local` for a square of ring maps
`R₁ → A₁ → B`, `R₁ → R'₁ → B` and localization maps `l : A' → B`, `ρ : R → R₁`, `μ : A → A₁`,
`σ : R' → R'₁`; the complex of `A₁`-modules is given by a localization map `M ⟶ M₁`. -/
private theorem bijective_localizedModule_map_of_isIsoBaseChange
    (hsurj : Function.Surjective (algebraMap R₀ R'))
    (hpush : Function.Bijective (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')))
    {F : CochainComplex (ModuleCat.{u} R₀) ℤ}
    (ε : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R₀) 0).obj (ModuleCat.of R₀ R'))
    (hF : F.KFlat) [QuasiIso ε]
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (N : CochainComplex (ModuleCat.{u} A') ℤ)
    (ψ₀ : ((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M ⟶ N) (q : Ideal A') [q.IsPrime]
    {r₁ : R₁ →+* A₁} {s₁ : R₁ →+* R'₁} {a₁ : A₁ →+* B} {b₁ : R'₁ →+* B}
    (h₁ : a₁.comp r₁ = b₁.comp s₁) {l : A' →+* B} {ρ : R →+* R₁} {μ : A →+* A₁} {σ : R' →+* R'₁}
    (hl : letI := l.toAlgebra; IsLocalization.AtPrime B q)
    {U : Submonoid R} (hU : letI := ρ.toAlgebra; IsLocalization U R₁)
    {W : Submonoid A} (hW : letI := μ.toAlgebra; IsLocalization W A₁)
    {V : Submonoid R'} (hV : letI := σ.toAlgebra; IsLocalization V R'₁)
    (hr : r₁.comp ρ = μ.comp (algebraMap R A)) (hs : s₁.comp ρ = σ.comp (algebraMap R R'))
    (ha : a₁.comp μ = l.comp (algebraMap A A')) (hb : b₁.comp σ = l.comp (algebraMap R' A'))
    (hloc₁ : IsTensorLocalization r₁ s₁ a₁ b₁ h₁) {M₁ : CochainComplex (ModuleCat.{u} A₁) ℤ}
    (m : M ⟶ ((ModuleCat.restrictScalars μ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M₁)
    (hm : ∀ i, IsLocalizedModule W (m.f i).hom) {Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (ζ : N ⟶ ((ModuleCat.restrictScalars l).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z)
    (hζ : ∀ i, IsLocalizedModule q.primeCompl (ζ.f i).hom)
    (α : ((ModuleCat.extendScalars (l.comp (algebraMap A A'))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M ⟶ Z)
    (hα : ∀ i (x : M.X i), (α.f i).hom ((1 : B) ⊗ₜ[A,l.comp (algebraMap A A')] x) =
      (ζ.f i).hom ((ψ₀.f i).hom ((1 : A') ⊗ₜ[A,algebraMap A A'] x)))
    (α₁ : ((ModuleCat.extendScalars a₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj M₁ ⟶ Z)
    (hα₁ : ∀ i (x : M.X i), (α₁.f i).hom ((1 : B) ⊗ₜ[A₁,a₁] (m.f i).hom x) =
      (α.f i).hom ((1 : B) ⊗ₜ[A,l.comp (algebraMap A A')] x)) (n : ℤ)
    (hiso : letI := a₁.toAlgebra
      IsIsoBaseChange r₁ s₁ a₁ b₁ h₁ (DerivedCategory.Q.obj M₁) (DerivedCategory.Q.obj Z)
        (alphaH A₁ B M₁ ≫ DerivedCategory.Q.map α₁) n) :
    Function.Bijective (LocalizedModule.map (q.comap (modelRingMap R A R' A' R₀)).primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⊗[R] R₀)) n).map (DerivedCategory.Q.map
        (modelKappa (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀) ε M N ψ₀))).hom) := by
  let := r₁.toAlgebra; let := s₁.toAlgebra; let := a₁.toAlgebra; let := b₁.toAlgebra
  let := (a₁.comp r₁).toAlgebra
  let := l.toAlgebra; let := ρ.toAlgebra; let := μ.toAlgebra; let := σ.toAlgebra
  let := (l.comp (algebraMap A A')).toAlgebra
  let := (l.comp (algebraMap R' A')).toAlgebra
  let := (l.comp (algebraMap R A')).toAlgebra
  let := (μ.comp (algebraMap R A)).toAlgebra
  let := (σ.comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R₁ A₁ B := .of_algebraMap_eq' rfl
  have : IsScalarTower R₁ R'₁ B := .of_algebraMap_eq' h₁
  have : IsScalarTower A A' B := .of_algebraMap_eq' rfl
  have : IsScalarTower R' A' B := .of_algebraMap_eq' rfl
  have : IsScalarTower R A B :=
    .of_algebraMap_eq' (congrArg l.comp (IsScalarTower.algebraMap_eq ..))
  have : IsScalarTower R R' B :=
    .of_algebraMap_eq' (congrArg l.comp (IsScalarTower.algebraMap_eq ..))
  have : IsScalarTower R A A₁ := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' R'₁ := .of_algebraMap_eq' rfl
  have : IsScalarTower R R₁ A₁ := .of_algebraMap_eq' hr.symm
  have : IsScalarTower R R₁ R'₁ := .of_algebraMap_eq' hs.symm
  have : IsScalarTower A A₁ B := .of_algebraMap_eq' ha.symm
  have : IsScalarTower R' R'₁ B := .of_algebraMap_eq' hb.symm
  exact bijective_localizedModule_map_of_isIso_local hsurj hpush ε hF M N ψ₀ q B R₁ A₁ R'₁ U W V
    hloc₁ (baseChangeComplexIsoOfIsLocalizedModule (A₁ := A₁) W m hm) ζ hζ α hα α₁
    (fun i x ↦ (congrArg (fun z ↦ (α₁.f i).hom ((1 : B) ⊗ₜ[A₁,a₁] z))
      (baseChangeComplexIsoOfIsLocalizedModule_hom_f_tmul (A₁ := A₁) W m hm i x)).trans
      (hα₁ i x)) n hiso

end RingMaps

/-- If the map `AlgebraicGeometry.baseChangeCohomologyMap` of the square of spectra at
`ψ₀ : A' ⊗_A M ⟶ N` is invertible at `x'` in degree `n`, then the cohomology of the model map in
degree `n` becomes bijective after localization at `x'`. -/
private theorem bijective_localizedModule_map_of_isIso (h : IsPushout a b c d)
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (N : CochainComplex (ModuleCat.{u} A') ℤ)
    (ψ₀ : ((ModuleCat.extendScalars c.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ N)
    {R₀ : Type u} [CommRing R₀] [Algebra R R₀] [Module.Flat R R₀] [Algebra R₀ R']
    (htower : (algebraMap R₀ R').comp (algebraMap R R₀) = b.hom)
    (hsurj : Function.Surjective (algebraMap R₀ R')) {F : CochainComplex (ModuleCat.{u} R₀) ℤ}
    (ε : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R₀) 0).obj (ModuleCat.of R₀ R'))
    (hF : F.KFlat) [QuasiIso ε] (x' : Spec A') (n : ℤ)
    (hp : IsIso (baseChangeCohomologyMap (Spec.map a) (Spec.map b)
      (Spec.map d) (Spec.map c) (isPullback_specMap h).w
      (DerivedCategory.Q.obj (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
      (DerivedCategory.Q.obj (((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).obj N))
      (pullbackComparisonOnComplex (Spec.map c)
          (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        DerivedCategory.Q.map ((AlgebraicGeometry.tildePullbackComplexIso A A'
          c).hom.app M ≫ ((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).map ψ₀))
      x' n)) :
    letI : Algebra R A := a.hom.toAlgebra
    letI : Algebra R R' := b.hom.toAlgebra
    letI : Algebra A A' := c.hom.toAlgebra
    letI : Algebra R' A' := d.hom.toAlgebra
    letI : Algebra R A' := (a ≫ c).hom.toAlgebra
    haveI : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun r ↦
      congrArg (fun k : R ⟶ A' ↦ k.hom r) h.w
    haveI : IsScalarTower R R₀ R' := IsScalarTower.of_algebraMap_eq' htower.symm
    haveI := x'.isPrime
    Function.Bijective
      (LocalizedModule.map (x'.asIdeal.comap (modelRingMap R A R' A' R₀)).primeCompl
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⊗[R] R₀)) n).map
          (DerivedCategory.Q.map (modelKappa (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀)
            ε M N ψ₀))).hom) := by
  let : Algebra R A := a.hom.toAlgebra
  let : Algebra R R' := b.hom.toAlgebra
  let : Algebra A A' := c.hom.toAlgebra
  let : Algebra R' A' := d.hom.toAlgebra
  let : Algebra R A' := (a ≫ c).hom.toAlgebra
  have : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun r ↦
    congrArg (fun k : R ⟶ A' ↦ k.hom r) h.w
  have : IsScalarTower R R₀ R' := IsScalarTower.of_algebraMap_eq' htower.symm
  have hw := (isPullback_specMap h).w
  have hpt : (Spec.map a) ((Spec.map c) x') = (Spec.map b) ((Spec.map d) x') :=
    congrArg (fun k : Spec A' ⟶ Spec R ↦ k x') hw
  have e := (congrArg (· ≫ (Spec.map b).stalkMap ((Spec.map d) x')) (stalkCongr_toStalk hpt)).trans
    (specStalkMap_toStalk b ((Spec.map d) x'))
  have := x'.isPrime
  obtain ⟨α, hα⟩ := exists_extendScalars_toStalk M N ψ₀ x'
  exact bijective_localizedModule_map_of_isIsoBaseChange hsurj
    (bijective_baseChangeTensorRingMap_of_isPushout h) ε hF M N ψ₀ x'.asIdeal
    (stalkMap_square (Spec.map a) (Spec.map b) (Spec.map d) (Spec.map c) hw x')
    (StructureSheaf.IsLocalization.to_stalk A' x') (isLocalization_atPrime_toStalk _)
    (isLocalization_atPrime_toStalk _) (isLocalization_atPrime_toStalk _)
    (congrArg CommRingCat.Hom.hom (specStalkMap_toStalk a ((Spec.map c) x')))
    (congrArg CommRingCat.Hom.hom e) (congrArg CommRingCat.Hom.hom (specStalkMap_toStalk c x'))
    (congrArg CommRingCat.Hom.hom (specStalkMap_toStalk d x'))
    (AlgebraicGeometry.exists_isLocalization_stalk (isPullback_specMap h) x')
    (tildeStalkMap M ((Spec.map c) x')) (isLocalizedModule_tildeStalkMap M _) (tildeStalkMap N x')
    (isLocalizedModule_tildeStalkMap N x') α hα _
    (fun i m ↦ (pullbackStalk_tildeMap_germ M N ψ₀ x' i m).trans (hα i m).symm) n
    ((isIso_baseChangeCohomologyMap_complex_iff (Spec.map a) (Spec.map b) (Spec.map d)
      (Spec.map c) hw _ _ _ x' n).1 hp)

/-- If the maps `AlgebraicGeometry.baseChangeCohomologyMap` of the square of spectra at `ψ₀ : A' ⊗_A
M ⟶ N` are invertible at every point and in every degree, then the composition `Lg^*Rf_*M~ ⟶
Rf'_*L(g')^*M~ ⟶ Rf'_*N~` is an isomorphism. -/
theorem isIso_comp_specMap_of_pointwise (h : IsPushout a b c d)
    (M : CochainComplex (ModuleCat.{u} A) ℤ)
    (N : CochainComplex (ModuleCat.{u} A') ℤ)
    (ψ₀ : ((ModuleCat.extendScalars c.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ N)
    (hp : ∀ (x' : Spec A') (n : ℤ), IsIso (baseChangeCohomologyMap (Spec.map a) (Spec.map b)
      (Spec.map d) (Spec.map c) (isPullback_specMap h).w
      (DerivedCategory.Q.obj (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
      (DerivedCategory.Q.obj (((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).obj N))
      (pullbackComparisonOnComplex (Spec.map c)
          (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        DerivedCategory.Q.map ((AlgebraicGeometry.tildePullbackComplexIso A A'
          c).hom.app M ≫ ((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).map ψ₀))
      x' n)) :
    IsIso (derivedBaseChangeMap (Spec.map c).toLRSHom.toShHom (Spec.map d).toLRSHom.toShHom
        (Spec.map a).toLRSHom.toShHom (Spec.map b).toLRSHom.toShHom
        (comp_toShHom_of_comm (isPullback_specMap h).w)
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
          (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))) ≫
      (derivedPushforward (Spec.map d).toLRSHom.toShHom).map (specPullbackDatum c M N ψ₀)) := by
  let : Algebra R A := a.hom.toAlgebra
  let : Algebra R R' := b.hom.toAlgebra
  let : Algebra A A' := c.hom.toAlgebra
  let : Algebra R' A' := d.hom.toAlgebra
  let : Algebra R A' := (a ≫ c).hom.toAlgebra
  have : IsScalarTower R A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun r ↦
    congrArg (fun k : R ⟶ A' ↦ k.hom r) h.w
  have hpush := bijective_baseChangeTensorRingMap_of_isPushout h
  obtain ⟨R₀, _, _, _, _, _, F, ε, hsurj, hF, hε⟩ := exists_flat_surjective_kFlat_resolution R R'
  obtain ⟨P, π, hP, -, hπ, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u}
    (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M)
  let κ₀ := ((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex
      (ComplexShape.up ℤ)).map π ≫ tau0C R A R' A' M ≫
    ((ModuleCat.restrictScalars (algebraMap R' A')).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ψ₀
  have hκ : ∀ n (x : P.X n), (κ₀.f n).hom ((1 : R') ⊗ₜ[R,algebraMap R R'] x) =
      (ψ₀.f n).hom ((1 : A') ⊗ₜ[A,algebraMap A A'] (show M.X n from (π.f n).hom x)) := by
    intro n x
    change (ψ₀.f n).hom (((squareTermComparison R A R' A').app (M.X n)).hom
      ((1 : R') ⊗ₜ[R,algebraMap R R'] (π.f n).hom x)) = _
    rw [squareTermComparison_tmul, map_one]
  have hq : QuasiIso κ₀ :=
    quasiIso_of_bijective_localizedModule_map hsurj hpush ε hF M N ψ₀
      (fun n q hq ↦ bijective_localizedModule_map_of_isIso h M N ψ₀
        (IsScalarTower.algebraMap_eq R R₀ R').symm hsurj ε hF ⟨q, hq⟩ n
        (hp ⟨q, hq⟩ n)) P hP π κ₀ hκ
  exact isIso_comp_specMap_of_quasiIso h M P hP π hπ N ψ₀ κ₀ hκ hq

end DCAG.Cohomology.DerivedBaseChange

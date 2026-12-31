/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationModuleAffineSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeSpaceMapComp
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ModuleHomRestriction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ProductFlatDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealAnnihilatorSubsheaf
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.KernelPairGroupoid
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.QuasicoherentModuleOfReindexComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ModuleSupportProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QcqsOverAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationEtaleDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.Categories.Limits.KernelPairBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.NaturalEndScalar
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import Preliminaries.ModulesOnSites.Topologies.FinitePresentationOnSiteDescent
public import Preliminaries.SitesAndSheaves.RelocalizationMorphism
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFinitePresentation
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.DescendsAlong
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# Finitely presented modules on a limit of affine schemes

Let `E` be a cofiltered system of affine schemes of the big fppf site of `S`, and `c` a cone on `E`
that is a limit in schemes.  Finitely presented modules on the small étale site of `c.pt`, and the
morphisms between them, come from those on the `E j`.  Zariski modules give the comparison with the
theorem for schemes.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiToEtale`: the functor `F ↦ F^a` from the Zariski
  modules on a scheme `U` of the site to the modules on its small étale site.
* `AlgebraicGeometry.Space.representedZariskiToEtalePullbackIso`: it commutes with inverse images.

## Main results

* `AlgebraicGeometry.Space.exists_modulePullback_map_eq_of_isAffine`: two morphisms that agree on
  `c.pt` agree on some `E k`.
* `AlgebraicGeometry.Space.exists_moduleHomRestrict_eq_of_isAffine`: a morphism on `c.pt` comes from
  some `E l`.
* `AlgebraicGeometry.Space.exists_iso_modulePullback_of_isAffine`: a finitely presented module on
  `c.pt` comes from some `E l`.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.CompareIso

variable {𝒵 𝒵' 𝒵'' ℳ ℳ' ℳ'' : Type*} {_ : Category 𝒵} {_ : Category 𝒵'} {_ : Category 𝒵''}
  {_ : Category ℳ} {_ : Category ℳ'} {_ : Category ℳ''}
  {A : 𝒵 ⥤ ℳ} {A' : 𝒵' ⥤ ℳ'} {A'' : 𝒵'' ⥤ ℳ''}
  {Pe : ℳ ⥤ ℳ'} {Pk : ℳ' ⥤ ℳ''} {Pj : ℳ ⥤ ℳ''}
  {Ze : 𝒵 ⥤ 𝒵'} {Zk : 𝒵' ⥤ 𝒵''} {Zj : 𝒵 ⥤ 𝒵''}

/-- The isomorphism `Pk ∘ Pe ∘ A ≅ Pj ∘ A` obtained from isomorphisms `Pe ∘ A ≅ A' ∘ Ze`,
`Pk ∘ A' ≅ A'' ∘ Zk`, `Pj ∘ A ≅ A'' ∘ Zj` and `Zk ∘ Ze ≅ Zj`. -/
def thetaIso (Λe : A ⋙ Pe ≅ Ze ⋙ A') (Λk : A' ⋙ Pk ≅ Zk ⋙ A'') (Λj : A ⋙ Pj ≅ Zj ⋙ A'')
    (zc : Ze ⋙ Zk ≅ Zj) : (A ⋙ Pe) ⋙ Pk ≅ A ⋙ Pj :=
  Functor.isoWhiskerRight Λe Pk ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ze Λk ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight zc A'' ≪≫ Λj.symm

/-- The components of `thetaIso`. -/
theorem thetaIso_hom_app (Λe : A ⋙ Pe ≅ Ze ⋙ A') (Λk : A' ⋙ Pk ≅ Zk ⋙ A'')
    (Λj : A ⋙ Pj ≅ Zj ⋙ A'') (zc : Ze ⋙ Zk ≅ Zj) (X : 𝒵) :
    (thetaIso Λe Λk Λj zc).hom.app X = Pk.map (Λe.hom.app X) ≫ Λk.hom.app (Ze.obj X) ≫
      A''.map (zc.hom.app X) ≫ Λj.inv.app X := by
  simp [thetaIso]

/-- A morphism given by `ψ₀` is compatible with `thetaIso` if `ψ₀` is compatible with `zc`. -/
theorem map_comp_thetaIso_hom (Λe : A ⋙ Pe ≅ Ze ⋙ A') (Λk : A' ⋙ Pk ≅ Zk ⋙ A'')
    (Λj : A ⋙ Pj ≅ Zj ⋙ A'') (zc : Ze ⋙ Zk ≅ Zj) {X Y : 𝒵}
    (ψ₀ : Ze.obj X ⟶ Ze.obj Y) (φ₀ : Zj.obj X ⟶ Zj.obj Y)
    (h₀ : Zk.map ψ₀ ≫ zc.hom.app Y = zc.hom.app X ≫ φ₀) :
    Pk.map (Λe.hom.app X ≫ A'.map ψ₀ ≫ Λe.inv.app Y) ≫ (thetaIso Λe Λk Λj zc).hom.app Y =
      (thetaIso Λe Λk Λj zc).hom.app X ≫ (Λj.hom.app X ≫ A''.map φ₀ ≫ Λj.inv.app Y) := by
  rw [thetaIso_hom_app, thetaIso_hom_app]
  have hk := Λk.hom.naturality ψ₀
  simp only [Functor.comp_map] at hk
  have e1 : Pk.map (Λe.inv.app Y) ≫ Pk.map (Λe.hom.app Y) = 𝟙 _ := by
    rw [← Pk.map_comp, Iso.inv_hom_id_app, Pk.map_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% e1, reassoc_of% hk, ← A''.map_comp_assoc, h₀, A''.map_comp_assoc,
    Iso.inv_hom_id_app_assoc]

/-- If `ψ` and `φ` are compatible with an isomorphism `α`, and `α⁻¹ ≫ β` commutes with `φ`, then
they are compatible with `β`. -/
theorem comp_hom_eq_of_comm {K₁ K₂ : 𝒵 ⥤ ℳ} (α β : K₁ ≅ K₂) {X Y : 𝒵}
    (ψ : K₁.obj X ⟶ K₁.obj Y) (φ : K₂.obj X ⟶ K₂.obj Y)
    (hψ : ψ ≫ α.hom.app Y = α.hom.app X ≫ φ)
    (hc : (α.inv ≫ β.hom).app X ≫ φ = φ ≫ (α.inv ≫ β.hom).app Y) :
    ψ ≫ β.hom.app Y = β.hom.app X ≫ φ := by
  have e : ∀ Z, β.hom.app Z = α.hom.app Z ≫ (α.inv ≫ β.hom).app Z := fun Z ↦ by simp
  rw [e, e, reassoc_of% hψ, ← hc, Category.assoc]

/-- If `ψ₀` and `φ₀` are compatible with `zc`, and every endomorphism of `Pj ∘ A` commutes with the
morphism `φ'` given by `φ₀`, then the morphism given by `ψ₀` corresponds to `φ'` under `cc`. -/
theorem compat_of_compat (Λe : A ⋙ Pe ≅ Ze ⋙ A') (Λk : A' ⋙ Pk ≅ Zk ⋙ A'')
    (Λj : A ⋙ Pj ≅ Zj ⋙ A'') (zc : Ze ⋙ Zk ≅ Zj) (cc : Pe ⋙ Pk ≅ Pj) {X Y : 𝒵}
    (ψ₀ : Ze.obj X ⟶ Ze.obj Y) (φ₀ : Zj.obj X ⟶ Zj.obj Y)
    (h₀ : Zk.map ψ₀ ≫ zc.hom.app Y = zc.hom.app X ≫ φ₀) (φ' : Pj.obj (A.obj X) ⟶ Pj.obj (A.obj Y))
    (hφ' : φ' = Λj.hom.app X ≫ A''.map φ₀ ≫ Λj.inv.app Y)
    (hc : ∀ δ : A ⋙ Pj ⟶ A ⋙ Pj, δ.app X ≫ φ' = φ' ≫ δ.app Y) :
    cc.inv.app (A.obj X) ≫ Pk.map (Λe.hom.app X ≫ A'.map ψ₀ ≫ Λe.inv.app Y) ≫
      cc.hom.app (A.obj Y) = φ' := by
  have h1 := map_comp_thetaIso_hom Λe Λk Λj zc ψ₀ φ₀ h₀
  rw [← hφ'] at h1
  let β : (A ⋙ Pe) ⋙ Pk ≅ A ⋙ Pj := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft A cc
  have h2 := comp_hom_eq_of_comm (thetaIso Λe Λk Λj zc) β _ φ' h1 (hc _)
  have hβ : ∀ Z, β.hom.app Z = cc.hom.app (A.obj Z) := fun Z ↦ by simp [β]
  rw [hβ, hβ] at h2
  rw [h2, Iso.inv_hom_id_app_assoc]

/-- `compat_of_compat` for objects `M ≅ A X` and `N ≅ A Y`. -/
theorem compat_of_compat' (Λe : A ⋙ Pe ≅ Ze ⋙ A') (Λk : A' ⋙ Pk ≅ Zk ⋙ A'')
    (Λj : A ⋙ Pj ≅ Zj ⋙ A'') (zc : Ze ⋙ Zk ≅ Zj) (cc : Pe ⋙ Pk ≅ Pj) {X Y : 𝒵} {M N : ℳ}
    (eF : A.obj X ≅ M) (eG : A.obj Y ≅ N) (φ : Pj.obj M ⟶ Pj.obj N)
    (ψ₀ : Ze.obj X ⟶ Ze.obj Y) (φ₀ : Zj.obj X ⟶ Zj.obj Y)
    (h₀ : Zk.map ψ₀ ≫ zc.hom.app Y = zc.hom.app X ≫ φ₀)
    (hφ₀ : A''.map φ₀ = Λj.inv.app X ≫ (Pj.map eF.hom ≫ φ ≫ Pj.map eG.inv) ≫ Λj.hom.app Y)
    (hc : ∀ (δ : A ⋙ Pj ⟶ A ⋙ Pj) (φ'' : Pj.obj (A.obj X) ⟶ Pj.obj (A.obj Y)),
      δ.app X ≫ φ'' = φ'' ≫ δ.app Y) :
    cc.inv.app M ≫ Pk.map (Pe.map eF.inv ≫ (Λe.hom.app X ≫ A'.map ψ₀ ≫ Λe.inv.app Y) ≫
      Pe.map eG.hom) ≫ cc.hom.app N = φ := by
  have key := compat_of_compat Λe Λk Λj zc cc ψ₀ φ₀ h₀ (Pj.map eF.hom ≫ φ ≫ Pj.map eG.inv)
    (by rw [hφ₀]; simp) (fun δ ↦ hc δ _)
  have nF := cc.inv.naturality eF.inv
  have nG := cc.hom.naturality eG.hom
  simp only [Functor.comp_map] at nF nG
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% nF, nG]
  have e : Pj.map eF.inv ≫ cc.inv.app (A.obj X) ≫ Pk.map (Λe.hom.app X) ≫ Pk.map (A'.map ψ₀) ≫
      Pk.map (Λe.inv.app Y) ≫ cc.hom.app (A.obj Y) ≫ Pj.map eG.hom =
      Pj.map eF.inv ≫ (cc.inv.app (A.obj X) ≫ Pk.map (Λe.hom.app X ≫ A'.map ψ₀ ≫
        Λe.inv.app Y) ≫ cc.hom.app (A.obj Y)) ≫ Pj.map eG.hom := by
    simp only [Functor.map_comp, Category.assoc]
  rw [e, key]
  simp only [Category.assoc, ← Pj.map_comp, Iso.inv_hom_id, Pj.map_id, Category.comp_id]
  rw [← Pj.map_comp_assoc, Iso.inv_hom_id, Pj.map_id, Category.id_comp]

end CategoryTheory.CompareIso

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The comparison of Zariski modules with étale modules on a represented space -/

/-- The functor `F ↦ F^a` from the modules on the Zariski site of a scheme `U` of the site to the
modules on its small étale site. -/
noncomputable def representedZariskiToEtale (U : BigFppfOver B S hS) :
    ((BigFppfOver.toScheme B S hS).obj U).Modules ⥤
      Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2 :=
  _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    (representedSmallEtaleModuleEquivalence B S hS U).functor

/-- The equivalence between the modules on the two small étale sites of a scheme commutes with
inverse images. -/
noncomputable def representedSmallEtalePullbackIso {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    (representedSmallEtaleModuleEquivalence B S hS T).functor ⋙
        modulePullback B S hS (representedSpaceMap B S hS g) ≅
      SheafOfModules.pullback.{u} (representedSchemeStructureMapRing B S hS g) ⋙
        (representedSmallEtaleModuleEquivalence B S hS T').functor := by
  let E := representedSmallEtaleModuleEquivalence B S hS T
  let E' := representedSmallEtaleModuleEquivalence B S hS T'
  let F := modulePullback B S hS (representedSpaceMap B S hS g)
  let σ := SheafOfModules.pullback.{u} (representedSchemeStructureMapRing B S hS g)
  let P : F ⋙ E'.inverse ≅ E.inverse ⋙ σ :=
    representedModulePullbackIso B S hS g (relativelyRepresentable_yoneda_map B S hS g)
  let i1 : E.functor ⋙ F ≅ ((E.functor ⋙ F) ⋙ E'.inverse) ⋙ E'.functor :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft (E.functor ⋙ F) E'.counitIso.symm ≪≫
      (Functor.associator _ _ _).symm
  let i2 : ((E.functor ⋙ F) ⋙ E'.inverse) ⋙ E'.functor ≅
      ((E.functor ⋙ E.inverse) ⋙ σ) ⋙ E'.functor :=
    Functor.isoWhiskerRight
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.functor P ≪≫
        (Functor.associator _ _ _).symm) E'.functor
  let i3 : ((E.functor ⋙ E.inverse) ⋙ σ) ⋙ E'.functor ≅ σ ⋙ E'.functor :=
    Functor.isoWhiskerRight (Functor.isoWhiskerRight E.unitIso.symm σ ≪≫ Functor.leftUnitor σ)
      E'.functor
  exact i1 ≪≫ i2 ≪≫ i3

/-- The functor `F ↦ F^a` commutes with the inverse images along `g : T' ⟶ T`. -/
noncomputable def representedZariskiToEtalePullbackIso {T' T : BigFppfOver B S hS}
    (g : T' ⟶ T) :
    representedZariskiToEtale B S hS T ⋙ modulePullback B S hS (representedSpaceMap B S hS g) ≅
      Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g) ⋙
        representedZariskiToEtale B S hS T' := by
  let A := _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T) T.left.property
  let A' := _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T') T'.left.property
  let E' := representedSmallEtaleModuleEquivalence B S hS T'
  let j1 := Functor.isoWhiskerLeft A (representedSmallEtalePullbackIso B S hS g)
  let j2 : (A ⋙ SheafOfModules.pullback.{u} (representedSchemeStructureMapRing B S hS g)) ⋙
      E'.functor ≅
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g) ⋙ A') ⋙ E'.functor :=
    Functor.isoWhiskerRight
      (_root_.AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso
        (associatedBigEtaleSite B) g.left).symm E'.functor
  exact Functor.associator _ _ _ ≪≫ j1 ≪≫ (Functor.associator _ _ _).symm ≪≫ j2 ≪≫
    Functor.associator _ _ _

/-- `representedZariskiToEtalePullbackIso` for `schemeSpaceMap g`. -/
noncomputable def representedZariskiToEtalePullbackIso' {T' T : BigFppfOver B S hS}
    (g : T' ⟶ T) :
    representedZariskiToEtale B S hS T ⋙ modulePullback B S hS (schemeSpaceMap g) ≅
      Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g) ⋙
        representedZariskiToEtale B S hS T' :=
  representedZariskiToEtalePullbackIso B S hS g

/-- The functor `F ↦ F^a` carries the structure sheaf to the structure sheaf. -/
noncomputable def representedZariskiToEtaleObjUnitIso (U : BigFppfOver B S hS) :
    (representedZariskiToEtale B S hS U).obj
        (SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (schemeSpace U).1 (schemeSpace U).2).O) :=
  representedAssociatedModuleObjUnitIso B S hS U (schemeSpace U).2

section Transfer

variable (U : BigFppfOver B S hS)

/-- The functor `F ↦ F^a` is faithful on quasi-coherent modules. -/
theorem representedZariskiToEtale_map_injective
    {F G : ((BigFppfOver.toScheme B S hS).obj U).Modules}
    (hF : SheafOfModules.IsQuasicoherent F) (hG : SheafOfModules.IsQuasicoherent G)
    {a b : F ⟶ G}
    (h : (representedZariskiToEtale B S hS U).map a = (representedZariskiToEtale B S hS U).map b) :
    a = b := by
  exact congrArg (fun f ↦ InducedCategory.Hom.hom f)
    ((representedQuasicoherentSchemeEquivalence B S hS U).functor.map_injective
      (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) (a₁ := ObjectProperty.homMk a) (a₂ := ObjectProperty.homMk b)
      (InducedCategory.hom_ext (by exact h)))

/-- The functor `F ↦ F^a` is full on quasi-coherent modules. -/
theorem representedZariskiToEtale_map_surjective
    {F G : ((BigFppfOver.toScheme B S hS).obj U).Modules}
    (hF : SheafOfModules.IsQuasicoherent F) (hG : SheafOfModules.IsQuasicoherent G)
    (φ : (representedZariskiToEtale B S hS U).obj F ⟶ (representedZariskiToEtale B S hS U).obj G) :
    ∃ a : F ⟶ G, (representedZariskiToEtale B S hS U).map a = φ := by
  let e := representedQuasicoherentSchemeEquivalence B S hS U
  obtain ⟨a, ha⟩ := e.functor.map_surjective (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩)
    (ObjectProperty.homMk (X := e.functor.obj ⟨F, hF⟩) (Y := e.functor.obj ⟨G, hG⟩) φ)
  exact ⟨a.hom, congrArg (fun f : e.functor.obj ⟨F, hF⟩ ⟶ e.functor.obj ⟨G, hG⟩ ↦ f.hom) ha⟩

/-- Every quasi-coherent étale module is `F^a` for a quasi-coherent Zariski module `F`. -/
theorem exists_representedZariskiToEtale_iso
    (M : Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2)
    (hM : M.IsQuasicoherentOnSite) :
    ∃ F : ((BigFppfOver.toScheme B S hS).obj U).Modules, SheafOfModules.IsQuasicoherent F ∧
      Nonempty ((representedZariskiToEtale B S hS U).obj F ≅ M) := by
  let e := representedQuasicoherentSchemeEquivalence B S hS U
  let X : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedStructureRingSheaf B S hS U)).FullSubcategory := ⟨M, hM⟩
  exact ⟨(e.inverse.obj X).obj, (e.inverse.obj X).property,
    ⟨(ObjectProperty.ι _).mapIso (e.counitIso.app X)⟩⟩

/-- Finite presentation on the site and finite presentation agree for `𝒪`-modules on `h_U`. -/
private theorem isFinitePresentationOnSite_iff_isFinitePresentation
    (M : Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2) :
    M.IsFinitePresentationOnSite ↔ M.IsFinitePresentation := by
  let (V : SmallEtale B S hS (yoneda.obj U)) :
      HasSheafify ((SmallEtale.topology B S hS (yoneda.obj U)).over V) AddCommGrpCat.{u} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let (V : SmallEtale B S hS (yoneda.obj U))
      (N : SheafOfModules.{u} ((representedStructureRingSheaf B S hS U).over V)) :
      Small.{u} N.sections :=
    SheafOfModules.small_sections_of_isTerminal Over.mkIdTerminal N
  let (V : (smallEtaleRingedSite B S hS (schemeSpace U).obj (schemeSpace U).2).C)
      (N : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (schemeSpace U).obj (schemeSpace U).2).O).over V)) :
      Small.{u} N.sections :=
    SheafOfModules.small_sections_of_isTerminal Over.mkIdTerminal N
  let (V : (smallEtaleRingedSite B S hS (schemeSpace U).obj (schemeSpace U).2).C) :
      HasSheafify ((smallEtaleRingedSite B S hS (schemeSpace U).obj (schemeSpace U).2).J.over V)
        AddCommGrpCat.{u} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  exact ⟨fun _ ↦
    DCAG.SheafOfModules.isFinitePresentation_of_isFinitePresentationOnSite_of_small _,
    fun _ ↦ SheafOfModules.isFinitePresentationOnSite_of_isFinitePresentation M⟩

/-- A quasi-coherent Zariski module `F` is finitely presented if `F^a` is. -/
theorem isFinitePresentation_of_representedZariskiToEtale
    {F : ((BigFppfOver.toScheme B S hS).obj U).Modules} (hF : SheafOfModules.IsQuasicoherent F)
    (hM : ((representedZariskiToEtale B S hS U).obj F).IsFinitePresentationOnSite) :
    F.IsFinitePresentation :=
  (_root_.AlgebraicGeometry.SmallEtale.isFinitePresentation_associatedModule_iff
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property F hF).2
    ((isFinitePresentation_representedSmallEtaleModule_iff B S hS U _).2
      ((isFinitePresentationOnSite_iff_isFinitePresentation B S hS U _).1 hM))

/-- The étale module `F^a` of a finitely presented Zariski module `F` is finitely presented. -/
theorem isFinitePresentationOnSite_representedZariskiToEtale
    {F : ((BigFppfOver.toScheme B S hS).obj U).Modules} (hF : F.IsFinitePresentation) :
    ((representedZariskiToEtale B S hS U).obj F).IsFinitePresentationOnSite :=
  (isFinitePresentationOnSite_iff_isFinitePresentation B S hS U _).2
    ((isFinitePresentation_representedSmallEtaleModule_iff B S hS U _).1
      (AlgebraicGeometry.SmallEtale.isFinitePresentation_associatedModule_of_isFinitePresentation
        (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property F hF))

/-- Every finitely presented étale module is `F^a` for a finitely presented Zariski module `F`. -/
theorem exists_representedZariskiToEtale_iso_of_isFinitePresentationOnSite
    (M : Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2)
    (hM : M.IsFinitePresentationOnSite) :
    ∃ F : ((BigFppfOver.toScheme B S hS).obj U).Modules, SheafOfModules.IsQuasicoherent F ∧
      F.IsFinitePresentation ∧ Nonempty ((representedZariskiToEtale B S hS U).obj F ≅ M) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := exists_representedZariskiToEtale_iso B S hS U M
    (SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentationOnSite M)
  exact ⟨F, hF, isFinitePresentation_of_representedZariskiToEtale B S hS U hF
    (SheafOfModules.IsFinitePresentationOnSite.of_iso e.symm hM), ⟨e⟩⟩

end Transfer

/-! ### Natural endomorphisms of the comparison followed by an inverse image -/

/-- The sections of the structure sheaf of the small étale site of an algebraic space commute. -/
local instance isMulCommutative_smallEtaleRingSheaf (X : AlgebraicSpaces B S hS) :
    ∀ V, IsMulCommutative ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj V) :=
  fun V ↦ ⟨⟨fun a b ↦ RingedSite.mul_comm_ringSheaf _ V a b⟩⟩

/-- The functor `F ↦ g^*(F^a)` is a left adjoint. -/
theorem isLeftAdjoint_representedZariskiToEtale_comp {V U : BigFppfOver B S hS} (g : V ⟶ U) :
    (representedZariskiToEtale B S hS U ⋙ modulePullback B S hS (schemeSpaceMap g)).IsLeftAdjoint :=
  ((((_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).comp
    (representedSmallEtaleModuleEquivalence B S hS U).toAdjunction).comp
    (modulePullbackAdjunction B S hS (schemeSpaceMap g)))).isLeftAdjoint

/-- A natural endomorphism of `F ↦ g^*(F^a)` commutes with every morphism `g^*(F^a) ⟶ g^*(G^a)` for
quasi-coherent modules `F`, `G` on an affine scheme: it is the multiplication by a global section.
-/
theorem natEnd_app_comp_of_isAffine {V U : BigFppfOver B S hS} (g : V ⟶ U)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (δ : representedZariskiToEtale B S hS U ⋙ modulePullback B S hS (schemeSpaceMap g) ⟶
      representedZariskiToEtale B S hS U ⋙ modulePullback B S hS (schemeSpaceMap g))
    {F G : ((BigFppfOver.toScheme B S hS).obj U).Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]
    (φ : (modulePullback B S hS (schemeSpaceMap g)).obj
        ((representedZariskiToEtale B S hS U).obj F) ⟶
      (modulePullback B S hS (schemeSpaceMap g)).obj ((representedZariskiToEtale B S hS U).obj G)) :
    δ.app F ≫ φ = φ ≫ δ.app G := by
  let K := representedZariskiToEtale B S hS U ⋙ modulePullback B S hS (schemeSpaceMap g)
  let κ : K.obj (SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (schemeSpace V).1 (schemeSpace V).2).O) :=
    (modulePullback B S hS (schemeSpaceMap g)).mapIso
        (representedZariskiToEtaleObjUnitIso B S hS U) ≪≫
      (DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
        (smallEtaleRingedToposModulesHom B S hS (schemeSpaceMap g))).symm
  obtain ⟨f, hf⟩ := DCAG.SheafOfModules.exists_eq_globalSectionToEnd_app_of_iso κ
    (δ.app (SheafOfModules.unit _))
  have key : ∀ (X : ((BigFppfOver.toScheme B S hS).obj U).Modules) [X.IsQuasicoherent],
      δ.app X = (DCAG.SheafOfModules.globalSectionToEnd _ f).asHom.app (K.obj X) := by
    intro X _
    let σ := generatingSectionsOfIsAffine X
    exact DCAG.SheafOfModules.app_eq_globalSectionToEnd_app_of_jointlyEpi K δ f hf
      (fun i ↦ X.unitHomEquiv.symm (σ.s i))
      (fun a b h ↦ DCAG.SheafOfModules.jointlyEpi_map_of_generatingSections K
        (isLeftAdjoint_representedZariskiToEtale_comp B S hS g) σ a b h)
  rw [key F, key G]
  exact DCAG.SheafOfModules.globalSectionToEnd_app_comp f φ

/-! ### Modules on a limit of affine schemes -/

section Limit

variable {J : Type u} [Category.{u} J] (E : J ⥤ BigFppfOver B S hS) (c : Cone E)

/-- The projection of a cone, as a morphism from its vertex. -/
def coneLeg (j : J) : c.pt ⟶ E.obj j := c.π.app j

/-- The projections of a cone commute with the transition morphisms. -/
theorem coneLeg_w {j k : J} (e : k ⟶ j) :
    coneLeg B S hS E c k ≫ E.map e = coneLeg B S hS E c j :=
  c.w e

/-- The cone in schemes given by a cone in the site. -/
abbrev schemeCone : Cone (E ⋙ BigFppfOver.toScheme B S hS) where
  pt := (BigFppfOver.toScheme B S hS).obj c.pt
  π := { app := fun j ↦ (BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c j)
         naturality := fun j k e ↦ by
           change 𝟙 _ ≫ _ = _ ≫ (BigFppfOver.toScheme B S hS).map (E.map e)
           rw [Category.id_comp, ← Functor.map_comp, coneLeg_w] }

/-- The cone `schemeCone` is a limit if the image of the cone is. -/
def isLimitSchemeCone (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c)) :
    IsLimit (schemeCone B S hS E c) :=
  hc.ofIsoLimit (Cone.ext (Iso.refl _) (fun _ ↦ (Category.id_comp _).symm))

/-- The projections of a cone commute with the transition morphisms, as morphisms of algebraic
spaces. -/
theorem schemeSpaceMap_π_comp {j k : J} (e : k ⟶ j) :
    schemeSpaceMap (coneLeg B S hS E c k) ≫ schemeSpaceMap (E.map e) =
      schemeSpaceMap (coneLeg B S hS E c j) := by
  rw [← schemeSpaceMap_comp, coneLeg_w]

/-- The isomorphism of iterated inverse images of Zariski modules along a cone. -/
noncomputable def zariskiConeCompIso {j k : J} (e : k ⟶ j) :
    Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (E.map e)) ⋙
        Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c k)) ≅
      Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c j)) :=
  Scheme.Modules.pullbackComp _ _ ≪≫
    Scheme.Modules.pullbackCongr (by rw [← Functor.map_comp, coneLeg_w])

/-- The components of `zariskiConeCompIso`. -/
theorem zariskiConeCompIso_hom_app {j k : J} (e : k ⟶ j)
    (X : ((BigFppfOver.toScheme B S hS).obj (E.obj j)).Modules) :
    (zariskiConeCompIso B S hS E c e).hom.app X =
      DCAG.AlgebraicGeometry.ModuleLimits.canHom
        ((schemeCone B S hS E c).π.app k)
        ((E ⋙ BigFppfOver.toScheme B S hS).map e)
        ((schemeCone B S hS E c).π.app j)
        ((schemeCone B S hS E c).w e) X := rfl

/-- A morphism between the inverse images of finitely presented Zariski modules to a limit of affine
schemes comes from some `E l` ([Stacks, Tag 01ZR, part (2)]). -/
theorem exists_zariski_compat [IsCofiltered J]
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj j)))
    (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c)) (b : J)
    (F G : ((BigFppfOver.toScheme B S hS).obj (E.obj b)).Modules)
    [F.IsFinitePresentation] [G.IsFinitePresentation]
    (φ₀ : (Scheme.Modules.pullback
        ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c b))).obj F ⟶
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c b))).obj G) :
    ∃ (l : J) (e : l ⟶ b) (ψ₀ : (Scheme.Modules.pullback
        ((BigFppfOver.toScheme B S hS).map (E.map e))).obj F ⟶
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (E.map e))).obj G),
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c l))).map ψ₀ ≫
          (zariskiConeCompIso B S hS E c e).hom.app G =
        (zariskiConeCompIso B S hS E c e).hom.app F ≫ φ₀ := by
  let D := E ⋙ BigFppfOver.toScheme B S hS
  have : ∀ k, IsAffine (D.obj k) := hE
  obtain ⟨l, e, ψ₀, h₀⟩ :=
    DCAG.AlgebraicGeometry.ModuleLimits.exists_map_of_pullback_canonical_of_isAffine'
      D (schemeCone B S hS E c) (isLimitSchemeCone B S hS E c hc) b F G φ₀
  refine ⟨l, e, ψ₀, ?_⟩
  rwa [zariskiConeCompIso_hom_app, zariskiConeCompIso_hom_app]

/-- The restriction of a morphism through the natural isomorphism `p^* ⋙ g^* ≅ q^*`. -/
private theorem moduleHomRestrict_eq_compIso {X Y Z : AlgebraicSpaces B S hS} (g : X ⟶ Y)
    (p : Y ⟶ Z) {q : X ⟶ Z} (h : g ≫ p = q) {M N : Modules.{u, u} B S hS Z.1 Z.2}
    (x : (modulePullback B S hS p).obj M ⟶ (modulePullback B S hS p).obj N) :
    moduleHomRestrict g h h x =
      (modulePullbackCompIso B S hS g p ≪≫ eqToIso (congrArg (modulePullback B S hS) h)).inv.app M ≫
        (modulePullback B S hS g).map x ≫
        (modulePullbackCompIso B S hS g p ≪≫
          eqToIso (congrArg (modulePullback B S hS) h)).hom.app N := by
  subst h
  simp [moduleHomRestrict, QuasiCoherentDescent.pullbackComparison_rfl]

/-- If the Zariski morphism `ψ₀` on `E l` induces `φ₀` on the limit, then the étale morphism given
by `ψ₀` restricts to that given by `φ₀`. -/
theorem moduleHomRestrict_eq_of_zariski_compat {l b : J} (e : l ⟶ b)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj b))]
    {M N : Modules.{u, u} B S hS (schemeSpace (E.obj b)).1 (schemeSpace (E.obj b)).2}
    {F G : ((BigFppfOver.toScheme B S hS).obj (E.obj b)).Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    (eF : (representedZariskiToEtale B S hS (E.obj b)).obj F ≅ M)
    (eG : (representedZariskiToEtale B S hS (E.obj b)).obj G ≅ N)
    (φ : (modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).obj M ⟶
      (modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).obj N)
    (φ₀ : (Scheme.Modules.pullback
        ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c b))).obj F ⟶
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c b))).obj G)
    (hφ₀ : (representedZariskiToEtale B S hS c.pt).map φ₀ =
      (representedZariskiToEtalePullbackIso' B S hS (coneLeg B S hS E c b)).inv.app F ≫
        ((modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).map eF.hom ≫ φ ≫
          (modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).map eG.inv) ≫
        (representedZariskiToEtalePullbackIso' B S hS (coneLeg B S hS E c b)).hom.app G)
    (ψ₀ : (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (E.map e))).obj F ⟶
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (E.map e))).obj G)
    (h₀ : (Scheme.Modules.pullback
          ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c l))).map ψ₀ ≫
          (zariskiConeCompIso B S hS E c e).hom.app G =
        (zariskiConeCompIso B S hS E c e).hom.app F ≫ φ₀) :
    moduleHomRestrict (schemeSpaceMap (coneLeg B S hS E c l))
        (schemeSpaceMap_π_comp B S hS E c e) (schemeSpaceMap_π_comp B S hS E c e)
      ((modulePullback B S hS (schemeSpaceMap (E.map e))).map eF.inv ≫
        ((representedZariskiToEtalePullbackIso' B S hS (E.map e)).hom.app F ≫
          (representedZariskiToEtale B S hS (E.obj l)).map ψ₀ ≫
          (representedZariskiToEtalePullbackIso' B S hS (E.map e)).inv.app G) ≫
        (modulePullback B S hS (schemeSpaceMap (E.map e))).map eG.hom) = φ := by
  rw [moduleHomRestrict_eq_compIso B S hS]
  exact CompareIso.compat_of_compat' (A := representedZariskiToEtale B S hS (E.obj b))
    (A' := representedZariskiToEtale B S hS (E.obj l))
    (A'' := representedZariskiToEtale B S hS c.pt)
    (Pe := modulePullback B S hS (schemeSpaceMap (E.map e)))
    (Pk := modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c l)))
    (Pj := modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b)))
    (Ze := Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (E.map e)))
    (Zk := Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c l)))
    (Zj := Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (coneLeg B S hS E c b)))
    (representedZariskiToEtalePullbackIso' B S hS (E.map e))
    (representedZariskiToEtalePullbackIso' B S hS (coneLeg B S hS E c l))
    (representedZariskiToEtalePullbackIso' B S hS (coneLeg B S hS E c b))
    (zariskiConeCompIso B S hS E c e)
    (modulePullbackCompIso B S hS _ _ ≪≫
      eqToIso (congrArg (modulePullback B S hS) (schemeSpaceMap_π_comp B S hS E c e)))
    (X := F) (Y := G) (M := M) (N := N) eF eG φ ψ₀ φ₀ h₀ hφ₀
    (fun δ φ'' ↦ natEnd_app_comp_of_isAffine B S hS (coneLeg B S hS E c b) δ φ'')

/-- Let `c.pt = lim E j` be a cofiltered limit of affine schemes.  A morphism between the inverse
images to `c.pt` of finitely presented modules on `E b` is the restriction of a morphism between
their inverse images to some `E l` ([Stacks, Tag 01ZR, part (2)] on the small étale sites). -/
theorem exists_moduleHomRestrict_eq_of_isAffine [IsCofiltered J]
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj j)))
    (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c)) (b : J)
    (M N : Modules.{u, u} B S hS (schemeSpace (E.obj b)).1 (schemeSpace (E.obj b)).2)
    (hM : M.IsFinitePresentationOnSite) (hN : N.IsFinitePresentationOnSite)
    (φ : (modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).obj M ⟶
      (modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).obj N) :
    ∃ (l : J) (e : l ⟶ b) (ψ : (modulePullback B S hS (schemeSpaceMap (E.map e))).obj M ⟶
        (modulePullback B S hS (schemeSpaceMap (E.map e))).obj N),
      moduleHomRestrict (schemeSpaceMap (coneLeg B S hS E c l))
        (schemeSpaceMap_π_comp B S hS E c e) (schemeSpaceMap_π_comp B S hS E c e) ψ = φ := by
  obtain ⟨F, hF, hFfp, ⟨eF⟩⟩ :=
    exists_representedZariskiToEtale_iso_of_isFinitePresentationOnSite B S hS _ M hM
  obtain ⟨G, hG, hGfp, ⟨eG⟩⟩ :=
    exists_representedZariskiToEtale_iso_of_isFinitePresentationOnSite B S hS _ N hN
  have : F.IsQuasicoherent := hF
  have : G.IsQuasicoherent := hG
  have : F.IsFinitePresentation := hFfp
  have : G.IsFinitePresentation := hGfp
  have := hE b
  obtain ⟨φ₀, hφ₀⟩ := representedZariskiToEtale_map_surjective B S hS c.pt
    (DCAG.Modules.isQuasicoherent_pullback _ F hF)
    (DCAG.Modules.isQuasicoherent_pullback _ G hG)
    ((representedZariskiToEtalePullbackIso' B S hS (coneLeg B S hS E c b)).inv.app F ≫
      ((modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).map eF.hom ≫ φ ≫
        (modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).map eG.inv) ≫
      (representedZariskiToEtalePullbackIso' B S hS (coneLeg B S hS E c b)).hom.app G)
  obtain ⟨l, e, ψ₀, h₀⟩ := exists_zariski_compat B S hS E c hE hc b F G φ₀
  exact ⟨l, e, _, moduleHomRestrict_eq_of_zariski_compat B S hS E c e eF eG φ φ₀ hφ₀ ψ₀ h₀⟩

/-- Let `c.pt = lim E j` be a cofiltered limit of affine schemes with compatible morphisms
`β j : E j ⟶ R`.  A morphism between the inverse images to `c.pt` of finitely presented modules on
`R` is the restriction of a morphism between their inverse images to some `E k`. -/
theorem exists_moduleHomRestrict_eq_of_isAffine_over [IsCofiltered J]
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj j)))
    (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c)) {R : AlgebraicSpaces B S hS}
    (β : ∀ j, schemeSpace (E.obj j) ⟶ R)
    (hβ : ∀ {j k} (e : j ⟶ k), schemeSpaceMap (E.map e) ≫ β k = β j)
    {M N : Modules.{u, u} B S hS R.1 R.2} (hM : M.IsFinitePresentationOnSite)
    (hN : N.IsFinitePresentationOnSite) {q : schemeSpace c.pt ⟶ R}
    (hq : ∀ j, schemeSpaceMap (coneLeg B S hS E c j) ≫ β j = q)
    (φ : (modulePullback B S hS q).obj M ⟶ (modulePullback B S hS q).obj N) :
    ∃ (k : J) (ψ : (modulePullback B S hS (β k)).obj M ⟶ (modulePullback B S hS (β k)).obj N),
      moduleHomRestrict (schemeSpaceMap (coneLeg B S hS E c k)) (hq k) (hq k) ψ = φ := by
  obtain ⟨b⟩ := IsCofiltered.nonempty (C := J)
  obtain ⟨l, e, ψ, hψ⟩ := exists_moduleHomRestrict_eq_of_isAffine B S hS E c hE hc b _ _
    (isFinitePresentationOnSite_modulePullback B S hS (β b) M hM)
    (isFinitePresentationOnSite_modulePullback B S hS (β b) N hN)
    ((moduleHomFlatten (hq b) (hq b)).symm φ)
  exact ⟨l, moduleHomFlatten (hβ e) (hβ e) ψ, by
    rw [moduleHomRestrict_moduleHomFlatten _ _ _ (schemeSpaceMap_π_comp B S hS E c e)
      (schemeSpaceMap_π_comp B S hS E c e) _ _ (hq b) (hq b), hψ, Equiv.apply_symm_apply]⟩

/-- Let `c.pt = lim E j` be a cofiltered limit of affine schemes.  A finitely presented module on
`c.pt` is the inverse image of one on some `E l` ([Stacks, Tag 01ZR, part (1)] on the small étale
sites). -/
theorem exists_iso_modulePullback_of_isAffine [IsCofiltered J]
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj j)))
    (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c))
    (P : Modules.{u, u} B S hS (schemeSpace c.pt).1 (schemeSpace c.pt).2)
    (hP : P.IsFinitePresentationOnSite) :
    ∃ (l : J) (Q : Modules.{u, u} B S hS (schemeSpace (E.obj l)).1 (schemeSpace (E.obj l)).2),
      Q.IsFinitePresentationOnSite ∧
        Nonempty (P ≅ (modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c l))).obj Q) := by
  obtain ⟨F₀, hF₀, hF₀fp, ⟨eP⟩⟩ :=
    exists_representedZariskiToEtale_iso_of_isFinitePresentationOnSite B S hS _ P hP
  have : F₀.IsFinitePresentation := hF₀fp
  let D := E ⋙ BigFppfOver.toScheme B S hS
  have : ∀ k, IsAffine (D.obj k) := hE
  have : ∀ {i j : J} (f : i ⟶ j), _root_.AlgebraicGeometry.IsAffineHom (D.map f) := fun f ↦
    isAffineHom_of_isAffine _
  obtain ⟨j₀⟩ := IsCofiltered.nonempty (C := J)
  open DCAG.AlgebraicGeometry.ModuleLimits in
  obtain ⟨l, G₀, hG₀, ⟨eG⟩⟩ :=
    exists_isFinitePresentation_pullback_iso_of_isLimit_of_isAffine_stage
      D (schemeCone B S hS E c) (isLimitSchemeCone B S hS E c hc) j₀ F₀
  exact ⟨l, (representedZariskiToEtale B S hS (E.obj l)).obj G₀,
    isFinitePresentationOnSite_representedZariskiToEtale B S hS _ hG₀,
    ⟨eP.symm ≪≫ (representedZariskiToEtale B S hS c.pt).mapIso eG ≪≫
      ((representedZariskiToEtalePullbackIso' B S hS (coneLeg B S hS E c l)).app G₀).symm⟩⟩

/-- Two morphisms of modules that a natural isomorphism relates have equal images if and only if
their images under the isomorphic functor are equal. -/
private theorem map_eq_iff_of_natIso {C C' : Type*} [Category C] [Category C'] {F G : C ⥤ C'}
    (e : F ≅ G) {X Y : C} {f g : X ⟶ Y} : F.map f = F.map g ↔ G.map f = G.map g :=
  ⟨DCAG.AlgebraicGeometry.ModuleLimits.map_eq_of_natIso e,
    DCAG.AlgebraicGeometry.ModuleLimits.map_eq_of_natIso e.symm⟩

/-- Two morphisms of quasi-coherent Zariski modules have equal inverse images if and only if the
inverse images of the associated étale morphisms are equal. -/
private theorem modulePullback_map_representedZariskiToEtale_eq_iff {T U : BigFppfOver B S hS}
    (g : T ⟶ U) {X Y : ((BigFppfOver.toScheme B S hS).obj U).Modules}
    (hX : SheafOfModules.IsQuasicoherent X) (hY : SheafOfModules.IsQuasicoherent Y) {x y : X ⟶ Y} :
    (modulePullback B S hS (schemeSpaceMap g)).map ((representedZariskiToEtale B S hS U).map x) =
        (modulePullback B S hS (schemeSpaceMap g)).map
          ((representedZariskiToEtale B S hS U).map y) ↔
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).map x =
        (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).map y :=
  (map_eq_iff_of_natIso (representedZariskiToEtalePullbackIso' B S hS g)).trans
    ⟨representedZariskiToEtale_map_injective B S hS T
      (DCAG.Modules.isQuasicoherent_pullback _ X hX) (DCAG.Modules.isQuasicoherent_pullback _ Y hY),
      congrArg (representedZariskiToEtale B S hS T).map⟩

/-- Let `c.pt = lim E j` be a cofiltered limit of affine schemes.  Two morphisms of finitely
presented modules on `E b` with equal inverse images on `c.pt` have equal inverse images on some
`E l` ([Stacks, Tag 01ZR, part (3)] on the small étale sites). -/
theorem exists_modulePullback_map_eq_of_isAffine [IsCofiltered J]
    (hE : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj j)))
    (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c)) (b : J)
    {M N : Modules.{u, u} B S hS (schemeSpace (E.obj b)).1 (schemeSpace (E.obj b)).2}
    (hM : M.IsFinitePresentationOnSite) (hN : N.IsFinitePresentationOnSite) {φ ψ : M ⟶ N}
    (h : (modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).map φ =
      (modulePullback B S hS (schemeSpaceMap (coneLeg B S hS E c b))).map ψ) :
    ∃ (l : J) (e : l ⟶ b), (modulePullback B S hS (schemeSpaceMap (E.map e))).map φ =
      (modulePullback B S hS (schemeSpaceMap (E.map e))).map ψ := by
  obtain ⟨F, hF, hFfp, ⟨eF⟩⟩ :=
    exists_representedZariskiToEtale_iso_of_isFinitePresentationOnSite B S hS _ M hM
  obtain ⟨G, hG, hGfp, ⟨eG⟩⟩ :=
    exists_representedZariskiToEtale_iso_of_isFinitePresentationOnSite B S hS _ N hN
  obtain ⟨x, hx⟩ := representedZariskiToEtale_map_surjective B S hS _ hF hG (eF.hom ≫ φ ≫ eG.inv)
  obtain ⟨y, hy⟩ := representedZariskiToEtale_map_surjective B S hS _ hF hG (eF.hom ≫ ψ ≫ eG.inv)
  have key {T : BigFppfOver B S hS} (g : T ⟶ E.obj b) :
      (modulePullback B S hS (schemeSpaceMap g)).map φ =
          (modulePullback B S hS (schemeSpaceMap g)).map ψ ↔
        (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).map x =
          (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).map y := by
    rw [← modulePullback_map_representedZariskiToEtale_eq_iff B S hS g hF hG, hx, hy,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Functor.mapIso_hom,
      ← Functor.mapIso_inv, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right]
  have (k : J) : IsAffine ((E ⋙ BigFppfOver.toScheme B S hS).obj k) := hE k
  obtain ⟨l, e, hl⟩ := DCAG.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isAffine'
    (E ⋙ BigFppfOver.toScheme B S hS) (schemeCone B S hS E c) (isLimitSchemeCone B S hS E c hc) b
    F G x y ((key _).1 h)
  exact ⟨l, e, (key _).2 hl⟩

end Limit

end AlgebraicGeometry.Space

end

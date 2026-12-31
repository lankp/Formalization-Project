/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.RestrictScalarsBaseChange
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCartesian
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssentialImage
public import SchemeTheory.PropertiesOfSchemes.CartesianQuasicoherent

/-!
# The equivalence of quasi-coherent modules on a scheme and on its small étale site

Let `S` be a scheme of a big étale site and `𝒢` a quasi-coherent sheaf of modules on the small étale
site of `S`. The restriction `𝓕` of `𝒢` to the small Zariski site of `S` is quasi-coherent, and the
counit `𝓕^a ⟶ 𝒢` of the associated-module adjunction is an isomorphism. Hence `𝓕 ↦ 𝓕^a` is an
equivalence from the quasi-coherent `𝒪_S`-modules to the quasi-coherent modules on the small étale
site.

## Main definitions

* `AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'`: the equivalence
  `QCoh(𝒪_S) ≌ QCoh(S_étale, 𝒪)`.

## Main results

* `AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule`: the restriction of a quasi-coherent
  module to the small Zariski site is quasi-coherent.
* `AlgebraicGeometry.SmallEtale.isIso_counit`: the counit at a quasi-coherent module is an
  isomorphism.
* `AlgebraicGeometry.SmallEtale.quasicoherentIsEssImageAssociatedModule`: every quasi-coherent
  module on the small étale site is the associated module of a quasi-coherent `𝒪_S`-module.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u u₁ v₁

namespace SheafOfModules

/-- An isomorphism of sheaves of modules is an isomorphism on sections over every object. -/
theorem isIso_val_app_of_isIso {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R}
    (φ : M ⟶ N) (hφ : IsIso φ) (T : Cᵒᵖ) :
    IsIso (φ.val.app T) := by
  have := hφ
  exact (SheafOfModules.evaluation _ T).map_isIso φ

/-- An isomorphism of sheaves of modules is bijective on sections over every object. -/
theorem bijective_val_app_of_isIso {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R}
    (φ : M ⟶ N) (hφ : IsIso φ) (T : Cᵒᵖ) :
    Function.Bijective (φ.val.app T) :=
  have := isIso_val_app_of_isIso φ hφ T
  ConcreteCategory.bijective_of_isIso _

end SheafOfModules

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If the restriction of `𝒢` to the small Zariski site is quasi-coherent, then the restriction
of the counit at `𝒢` to the small Zariski site is an isomorphism. -/
theorem isIso_restrictModule_map_counit
    (G : SheafOfModules.{u} (structureSheaf B S hS))
    (h : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf)
      ((restrictModule B S hS).obj G)) :
    IsIso ((restrictModule B S hS).map
      ((associatedModuleAdjunction B S hS).counit.app G)) := by
  have hu : IsIso ((associatedModuleAdjunction B S hS).unit.app
      ((restrictModule B S hS).obj G)) :=
    unitIsoOnQuasicoherent B S hS ⟨(restrictModule B S hS).obj G, h⟩
  have hcomp : IsIso ((associatedModuleAdjunction B S hS).unit.app
      ((restrictModule B S hS).obj G) ≫
      (restrictModule B S hS).map ((associatedModuleAdjunction B S hS).counit.app G)) := by
    rw [(associatedModuleAdjunction B S hS).right_triangle_components G]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((associatedModuleAdjunction B S hS).unit.app ((restrictModule B S hS).obj G)) _

/-- If the restriction of `𝒢` to the small Zariski site is quasi-coherent, then the counit at `𝒢`
is bijective on sections over every open of `S`. -/
theorem bijective_counit_val_app_opensObj
    (G : SheafOfModules.{u} (structureSheaf B S hS))
    (h : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf)
      ((restrictModule B S hS).obj G)) (V : S.Opens) :
    Function.Bijective (((associatedModuleAdjunction B S hS).counit.app G).val.app
      (op ((opensToSmallEtale B S hS).obj V))) :=
  SheafOfModules.bijective_val_app_of_isIso
    ((restrictModule B S hS).map ((associatedModuleAdjunction B S hS).counit.app G))
    (isIso_restrictModule_map_counit B S hS G h) (op V)

/-- Let `θ : P ⟶ Q` be a morphism of presheaves of modules that are both cartesian over
`f : X ⟶ Y`. If `θ` is bijective on sections over `X`, then it is bijective on sections over `Y`. -/
private theorem bijective_val_app_of_bijective_restrictionBaseChange {C : Type*} [Category C]
    {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {P Q : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat.{u})} (θ : P ⟶ Q)
    {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (hP : Function.Bijective (DCAG.PresheafOfModules.restrictionBaseChange (R := R) P f))
    (hQ : Function.Bijective (DCAG.PresheafOfModules.restrictionBaseChange (R := R) Q f))
    (hθ : Function.Bijective (θ.app X)) : Function.Bijective (θ.app Y) := by
  have := (ConcreteCategory.isIso_iff_bijective _).2 hP
  have := (ConcreteCategory.isIso_iff_bijective _).2 hQ
  have : IsIso (θ.app X) := (ConcreteCategory.isIso_iff_bijective _).2 hθ
  have : IsIso (DCAG.PresheafOfModules.restrictionBaseChange (R := R) P f ≫ θ.app Y) := by
    rw [← DCAG.PresheafOfModules.restrictionBaseChange_naturality (R := R) θ f]
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) ‹_›
  exact (ConcreteCategory.isIso_iff_bijective _).1
    (IsIso.of_isIso_comp_left (DCAG.PresheafOfModules.restrictionBaseChange (R := R) P f) _)

/-- If `𝒢` is cartesian on affine objects and its restriction to the small Zariski site is
quasi-coherent, then the counit at `𝒢` is bijective on sections over every affine object that maps
to an affine open of `S`. -/
theorem bijective_counit_val_app_of_isAffine_of_isCartesianOnAffines
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : IsCartesianOnAffines B S hS G)
    (h : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf)
      ((restrictModule B S hS).obj G))
    {T : SmallEtale B S hS}
    (hT : AlgebraicGeometry.IsAffine ((toScheme B S hS).obj T))
    {V : S.Opens} (hV : AlgebraicGeometry.IsAffine
      ((toScheme B S hS).obj ((opensToSmallEtale B S hS).obj V)))
    (g : T ⟶ (opensToSmallEtale B S hS).obj V) :
    Function.Bijective
      (((associatedModuleAdjunction B S hS).counit.app G).val.app (op T)) := by
  exact bijective_val_app_of_bijective_restrictionBaseChange (R := commStructurePresheaf B S hS)
    ((associatedModuleAdjunction B S hS).counit.app G).val g.op
    (bijective_restrictionBaseChange_of_isQuasicoherentOnSite B S hS _
      (isQuasicoherentOnSite_associatedModule_of_isQuasicoherent B S hS _ h) hT hV g)
    (hG g hT hV) (bijective_counit_val_app_opensObj B S hS G h V)

/-- If `𝒢` and its restriction to the small Zariski site are quasi-coherent, then the counit at
`𝒢` is bijective on sections over every affine object that maps to an affine open of `S`. -/
theorem bijective_counit_val_app_of_isAffine
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : G.IsQuasicoherentOnSite)
    (h : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf)
      ((restrictModule B S hS).obj G))
    {T : SmallEtale B S hS}
    (hT : AlgebraicGeometry.IsAffine ((toScheme B S hS).obj T))
    {V : S.Opens} (hV : AlgebraicGeometry.IsAffine
      ((toScheme B S hS).obj ((opensToSmallEtale B S hS).obj V)))
    (g : T ⟶ (opensToSmallEtale B S hS).obj V) :
    Function.Bijective
      (((associatedModuleAdjunction B S hS).counit.app G).val.app (op T)) :=
  bijective_counit_val_app_of_isAffine_of_isCartesianOnAffines B S hS G
    (isCartesianOnAffines_of_isQuasicoherentOnSite B S hS G hG) h hT hV g

/-- The morphism from an open `V` of an object of the small étale site to an open `U` of `S` that
contains the image of `V`. -/
noncomputable def openSubHomOver (T : SmallEtale B S hS) {V : T.obj.left.obj.Opens}
    {U : S.Opens} (hVU : V ≤ T.obj.hom.hom ⁻¹ᵁ U) :
    openSubObj B S hS T V ⟶ (opensToSmallEtale B S hS).obj U :=
  homOfRangeLe B S hS U (by rintro z ⟨w, rfl⟩; exact hVU w.2)

/-- If `𝒢` is cartesian on affine objects and its restriction to the small Zariski site is
quasi-coherent, then the counit at `𝒢` is bijective on sections over every affine open, of an object
of the small étale site, that lies over an affine open of `S`. -/
theorem bijective_counit_val_app_openSubObj_of_isCartesianOnAffines
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : IsCartesianOnAffines B S hS G)
    (h : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf)
      ((restrictModule B S hS).obj G))
    (T : SmallEtale B S hS) {V : T.obj.left.obj.Opens} (hV : IsAffineOpen V)
    {U : S.Opens} (hU : IsAffineOpen U) (hVU : V ≤ T.obj.hom.hom ⁻¹ᵁ U) :
    Function.Bijective (((associatedModuleAdjunction B S hS).counit.app G).val.app
      (op (openSubObj B S hS T V))) :=
  bijective_counit_val_app_of_isAffine_of_isCartesianOnAffines B S hS G hG h
    (T := openSubObj B S hS T V) hV (V := U) hU (openSubHomOver B S hS T hVU)

/-- If `𝒢` is cartesian on affine objects and its restriction to the small Zariski site is
quasi-coherent, then the counit at `𝒢` is an isomorphism. -/
theorem isIso_counit_of_isCartesianOnAffines
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : IsCartesianOnAffines B S hS G)
    (h : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf)
      ((restrictModule B S hS).obj G)) :
    IsIso ((associatedModuleAdjunction B S hS).counit.app G) := by
  set θ := (associatedModuleAdjunction B S hS).counit.app G
  have hbij : ∀ (T : SmallEtale B S hS) (i : (affineSubordinateCover B S hS T).I₀),
      Function.Bijective (((sheafToPresheaf (topology B S hS) AddCommGrpCat.{u}).map
        ((SheafOfModules.toSheaf (structureSheaf B S hS)).map θ)).app
        (op ((affineSubordinateCover B S hS T).X i))) := fun T i ↦
    bijective_counit_val_app_openSubObj_of_isCartesianOnAffines B S hS G hG h T
      i.down.1.2 i.down.2.1.2 i.down.2.2
  have hcov : ∀ (T : SmallEtale B S hS) (W : Sieve T),
      (∀ i, W ((affineSubordinateCover B S hS T).f i)) → W ∈ topology B S hS T :=
    fun T W hW ↦ (topology B S hS).superset_covering
      (by rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]; exact hW)
      (mem_topology_sieve₀_affineSubordinateCover B S hS T)
  have hinj : Sheaf.IsLocallyInjective
      ((SheafOfModules.toSheaf (structureSheaf B S hS)).map θ) := by
    rw [← Sheaf.isLocallyInjective_sheafToPresheaf_map_iff]
    refine ⟨fun {T} x y hxy ↦ hcov T.unop _ fun i ↦ (hbij T.unop i).1 ?_⟩
    have hn := fun z ↦ ConcreteCategory.congr_hom
      (((sheafToPresheaf (topology B S hS) AddCommGrpCat.{u}).map
        ((SheafOfModules.toSheaf (structureSheaf B S hS)).map θ)).naturality
        ((affineSubordinateCover B S hS T.unop).f i).op) z
    exact (hn x).trans ((congrArg _ hxy).trans (hn y).symm)
  have hsurj : Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf (structureSheaf B S hS)).map θ) := by
    rw [← Sheaf.isLocallySurjective_sheafToPresheaf_map_iff]
    exact ⟨fun {T} s ↦ hcov T _ fun i ↦ (hbij T i).2 _⟩
  have hiso := (Sheaf.isLocallyBijective_iff_isIso
    ((SheafOfModules.toSheaf (structureSheaf B S hS)).map θ)).1 ⟨hinj, hsurj⟩
  exact (isIso_iff_of_reflects_iso θ (SheafOfModules.toSheaf (structureSheaf B S hS))).1 hiso

/-- If `𝒢` and its restriction to the small Zariski site are quasi-coherent, then the counit at
`𝒢` is an isomorphism. -/
theorem isIso_counit
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : G.IsQuasicoherentOnSite)
    (h : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf)
      ((restrictModule B S hS).obj G)) :
    IsIso ((associatedModuleAdjunction B S hS).counit.app G) :=
  isIso_counit_of_isCartesianOnAffines B S hS G
    (isCartesianOnAffines_of_isQuasicoherentOnSite B S hS G hG) h

/-- The restriction of a quasi-coherent module on the small étale site of `S` to the small Zariski
site is quasi-coherent. -/
theorem isQuasicoherent_restrictModule
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : G.IsQuasicoherentOnSite) :
    SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf)
      ((restrictModule B S hS).obj G) := by
  refine DCAG.AlgebraicGeometry.CartesianQuasicoherent.isQuasicoherent_of_bijective_restriction
    _ fun V V' hV hV' hle ↦ bijective_restrictionBaseChange_restrictModule B S hS G hle ?_
  have aV : AlgebraicGeometry.IsAffine
      ((toScheme B S hS).obj ((opensToSmallEtale B S hS).obj V)) := hV
  have aV' : AlgebraicGeometry.IsAffine
      ((toScheme B S hS).obj ((opensToSmallEtale B S hS).obj V')) := hV'
  exact bijective_restrictionBaseChange_of_isQuasicoherentOnSite B S hS G hG aV' aV
    ((opensToSmallEtale B S hS).map (homOfLE hle))

/-- Every quasi-coherent module on the small étale site of `S` is isomorphic to the associated
module of a quasi-coherent `𝒪_S`-module, namely of its restriction to the small Zariski site. -/
@[stacks 03DX "(2), small étale site"]
theorem quasicoherentIsEssImageAssociatedModule :
    SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u} (structureSheaf B S hS) ≤
      (associatedModuleQcoh B S hS).essImage := fun G hG ↦
  have h := isQuasicoherent_restrictModule B S hS G hG
  have := isIso_counit B S hS G hG h
  ⟨⟨(restrictModule B S hS).obj G, h⟩, ⟨asIso ((associatedModuleAdjunction B S hS).counit.app G)⟩⟩

/-- The functor `𝓕 ↦ 𝓕^a` is an equivalence from the quasi-coherent `𝒪_S`-modules to the
quasi-coherent modules on the small étale site of `S`. -/
theorem isEquivalence_associatedModuleQcohOnSite' :
    (associatedModuleQcohOnSite B S hS).IsEquivalence where
  full := (fullyFaithfulAssociatedModuleQcohOnSite B S hS).full
  faithful := (fullyFaithfulAssociatedModuleQcohOnSite B S hS).faithful
  essSurj := ⟨fun G ↦
    have ⟨𝓕, ⟨e⟩⟩ := quasicoherentIsEssImageAssociatedModule B S hS G.obj G.property
    ⟨𝓕, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

/-- The equivalence of categories `QCoh(𝒪_S) ≌ QCoh(S_étale, 𝒪)` with functor `𝓕 ↦ 𝓕^a`. -/
noncomputable def associatedModuleEquivalence' :
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory ≌
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (structureSheaf B S hS)).FullSubcategory :=
  have := isEquivalence_associatedModuleQcohOnSite' B S hS
  (associatedModuleQcohOnSite B S hS).asEquivalence

end AlgebraicGeometry.SmallEtale

end

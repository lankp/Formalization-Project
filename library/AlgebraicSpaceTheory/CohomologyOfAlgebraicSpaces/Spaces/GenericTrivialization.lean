/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GenericTrivialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitChartDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitOverComplement
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedIdealSheafOfClosedSet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedSchematicLocus
public import Preliminaries.CommutativeAlgebra.Localization.FreeAwayReduced
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.PiSections
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealComplementChartOpen

/-!
# A coherent module is free over a nonempty open subspace

On a nonempty reduced Noetherian algebraic space a coherent module is free over some nonempty open
subspace. This subspace is an affine scheme, a basic open subset of a chart that is an open
immersion.

## References

* [Stacks Project, Tag 07UQ](https://stacks.math.columbia.edu/tag/07UQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Open immersion charts -/

/-- Let `g : A ⟶ X` be an open immersion of a scheme. A morphism `Z ⟶ X` whose points lie in the
image of `g` factors through `g`. -/
theorem exists_comp_eq_of_isOpenImmersion {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hZ : IsAlgebraicSpace B S hS Z) {A : BigFppfOver B S hS}
    {g : yoneda.obj A ⟶ X} (hg : IsOpenImmersion B S hS g) (a : Z ⟶ X)
    (ha : Set.range (pointsMap B S hS Z a) ⊆ Set.range (pointsMap B S hS (yoneda.obj A) g)) :
    ∃ h : Z ⟶ yoneda.obj A, h ≫ g = a := by
  have _ : Mono g := mono_of_presheaf_isOpenImmersion hg
  have hH := isOpenSubspace_subfunctorRange B S hS
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS A) hg
  have hrange : Set.range (pointsMap B S hS (yoneda.obj A) g) ⊆
      Set.range (pointsMap B S hS (Subfunctor.range g).toFunctor (Subfunctor.range g).ι) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨pointsMap B S hS _ (Subfunctor.toRange g) y, ?_⟩
    rw [← pointsMap_comp_apply, Subfunctor.toRange_ι]
  obtain ⟨a', ha'⟩ := (factorsThrough_openSubspace_iff_points B S hS hX hZ
    (Subfunctor.range g) hH a).2 (ha.trans hrange)
  refine ⟨a' ≫ inv (Subfunctor.toRange g), ?_⟩
  calc (a' ≫ inv (Subfunctor.toRange g)) ≫ g
      = a' ≫ inv (Subfunctor.toRange g) ≫ Subfunctor.toRange g ≫ (Subfunctor.range g).ι := by
        rw [Subfunctor.toRange_ι, Category.assoc]
    _ = a := by rw [IsIso.inv_hom_id_assoc, ha']

/-- The inclusion of an open subscheme is an open immersion of presheaves. -/
private theorem isOpenImmersion_yoneda_map_openSubHom (T : BigFppfOver B S hS)
    (O : T.left.obj.Opens) : IsOpenImmersion B S hS (yoneda.map (openSubHom _ O)) := by
  refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@AlgebraicGeometry.IsOpenImmersion.{u}) _).2 ?_
  rw [toScheme_map_openSubHom]
  exact Scheme.Opens.instIsOpenImmersionι O

/-- A nonempty decent algebraic space has a nonempty affine chart that is an open immersion. -/
theorem exists_isAffine_isOpenImmersion_chart {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hdec : IsDecentSpace B S hS X)
    (hne : Nonempty (points B S hS X)) :
    ∃ D : SmallEtale B S hS X, IsAffine (chartScheme D) ∧ Nonempty (chartScheme D) ∧
      IsOpenImmersion B S hS D.1.hom := by
  obtain ⟨G, hGo, hGrep, hGd⟩ :=
    exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace B S hS hX hdec
  obtain ⟨g⟩ := hGd.nonempty_iff.2 hne
  let e := G.toFunctor.reprW
  have hoi : IsOpenImmersion B S hS (e.hom ≫ G.ι) :=
    MorphismProperty.comp_mem _ _ _ (isOpenImmersion_of_isIso B S hS e.hom) hGo.2
  let C : SmallEtale B S hS X :=
    ⟨CostructuredArrow.mk (e.hom ≫ G.ι), presheaf_etale_of_isOpenImmersion B S hS hoi⟩
  let x : chartScheme C := pointsToScheme B S hS G.toFunctor.reprX (pointsMap B S hS _ e.inv g)
  obtain ⟨O, hO, hxO, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (chartScheme C).isBasis_affineOpens (show x ∈ (⊤ : (chartScheme C).Opens) from trivial)
  refine ⟨openChart B S hS X C O, hO, ⟨⟨x, hxO⟩⟩, ?_⟩
  exact MorphismProperty.comp_mem _ _ _ (isOpenImmersion_yoneda_map_openSubHom B S hS _ O) hoi

/-! ### A chart over which a coherent module is free -/

/-- A Noetherian algebraic space is decent. -/
theorem isDecentSpace_of_isNoetherian
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hN : IsNoetherian B S hS X) : IsDecentSpace B S hS X :=
  isDecentSpace_of_isZariskiLocallyQuasiSeparatedOver B S hS X hX
    (isZariskiLocallyQuasiSeparatedOver_of_quasiSeparated B S hS X hX hN.2.1)

/-- The ring of functions on a nonempty chart is nontrivial. -/
private theorem nontrivial_chartRing_of_nonempty (Y : AlgebraicSpaces B S hS)
    {D : SmallEtale B S hS Y.1} (h : Nonempty (chartScheme D)) :
    Nontrivial (chartRing B S hS Y.1 Y.2 D) := by
  obtain ⟨x⟩ := h
  exact ((chartScheme D).presheaf.germ ⊤ x trivial).hom.domain_nontrivial

/-- The charts of a reduced space are reduced. -/
private theorem isReduced_chartScheme (Y : AlgebraicSpaces B S hS)
    (hred : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsReduced V))
    (D : SmallEtale B S hS Y.1) : IsReduced (chartScheme D) :=
  (exists_atlas_iff_forall_etale B S hS Y.1 (fun V : Scheme.{u} ↦ IsReduced V) Y.2).mp hred
    D.obj.left D.obj.hom D.property

/-- The basic open of a nonzero function on a reduced chart is nonempty. -/
private theorem nonempty_openChart_basicOpen (Y : AlgebraicSpaces B S hS)
    {D : SmallEtale B S hS Y.1} [IsReduced (chartScheme D)] {f : chartRing B S hS Y.1 Y.2 D}
    (hf : f ≠ 0) :
    Nonempty (chartScheme (openChart B S hS Y.1 D ((chartScheme D).basicOpen f))) := by
  have hne : ((chartScheme D).basicOpen f : Set (chartScheme D)).Nonempty := by
    by_contra hcon
    exact hf (eq_zero_of_basicOpen_eq_bot (X := chartScheme D) f (SetLike.coe_injective
      (Set.not_nonempty_iff_eq_empty.1 hcon)))
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨x, hx⟩⟩

/-- If the localization at `f` of the sections over an affine chart is free, then the sections over
the basic open of `f` are free. -/
private theorem free_sections_openChart_basicOpen (Y : AlgebraicSpaces B S hS)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hcart : IsCartesianOnAffineCharts G)
    {D : SmallEtale B S hS Y.1} (hD : IsAffine (chartScheme D)) (f : chartRing B S hS Y.1 Y.2 D)
    (hfree : Module.Free (Localization.Away f)
      (LocalizedModule (Submonoid.powers f) (G.val.obj (op D)))) :
    Module.Free (chartRing B S hS Y.1 Y.2 (openChart B S hS Y.1 D ((chartScheme D).basicOpen f)))
      (G.val.obj (op (openChart B S hS Y.1 D ((chartScheme D).basicOpen f)))) := by
  let ι := openChartInclusion B S hS Y.1 D ((chartScheme D).basicOpen f)
  let := chartAlgebra (hF := Y.2) ι
  let := chartSectionsModule G ι
  have := chartSections_isScalarTower G ι
  have := isLocalization_away_chartRing_openChart_basicOpen B S hS Y.2 D hD f
  have := isLocalizedModule_chartRestrictLinear_openChart_basicOpen B S hS Y.2 G hcart D hD f
  exact Module.Free.of_isLocalizedModule_of_free_localizedModule (Submonoid.powers f) _
    (chartRestrictLinear G ι)

/-- On a nonempty reduced Noetherian algebraic space, the sections of a coherent module over some
nonempty affine chart that is an open immersion are a finite free module. -/
theorem exists_free_isOpenImmersion_chart
    (Y : AlgebraicSpaces B S hS) (hN : IsNoetherian B S hS Y.1)
    (hred : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsReduced V))
    (hne : Nonempty (points B S hS Y.1))
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : IsCoherent B S hS Y.1 Y.2 G) :
    ∃ D : SmallEtale B S hS Y.1, IsAffine (chartScheme D) ∧ Nonempty (chartScheme D) ∧
      IsOpenImmersion B S hS D.1.hom ∧
      Module.Free (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D)) ∧
      Module.Finite (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D)) := by
  have : Fact (HasEtaleLocalProperty B S hS Y.1
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hN.2.2⟩
  have hft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS Y.1 Y.2).J G.val :=
    ((isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS Y.1 Y.2 G).1 hG).2
  have hcart : IsCartesianOnAffineCharts G :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Y.1 Y.2 G
      hG.toIsQuasicoherentOnSite
  obtain ⟨D, hDaff, hDne, hDoi⟩ := exists_isAffine_isOpenImmersion_chart B S hS Y.2
    (isDecentSpace_of_isNoetherian B S hS Y.2 hN) hne
  have hDnoeth : IsLocallyNoetherian (chartScheme D) := isLocallyNoetherian_chart B S hS hN.2.2 D
  have := isReduced_chartScheme B S hS Y hred D
  have : _root_.IsReduced (chartRing B S hS Y.1 Y.2 D) :=
    IsReduced.component_reduced (X := chartScheme D) ⊤
  have : IsNoetherianRing (chartRing B S hS Y.1 Y.2 D) :=
    IsLocallyNoetherian.component_noetherian (X := chartScheme D) ⟨⊤, isAffineOpen_top _⟩
  have := nontrivial_chartRing_of_nonempty B S hS Y hDne
  have : Module.Finite (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D)) :=
    moduleFinite_sections_of_isFiniteType B S hS Y.1 Y.2 hcart hft hDaff
  obtain ⟨f, hf0, hfree⟩ := Module.exists_ne_zero_free_localizedModule_away_of_isReduced
    (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D))
  have hD'aff := isAffine_chartScheme_openChart_basicOpen B S hS Y.1 D hDaff f
  exact ⟨openChart B S hS Y.1 D ((chartScheme D).basicOpen f), hD'aff,
    nonempty_openChart_basicOpen B S hS Y hf0, MorphismProperty.comp_mem _ _ _
      (isOpenImmersion_yoneda_map_openSubHom B S hS _ _) hDoi,
    free_sections_openChart_basicOpen B S hS Y G hcart hDaff f hfree,
    moduleFinite_sections_of_isFiniteType B S hS Y.1 Y.2 hcart hft hD'aff⟩

/-! ### Charts of the open complement of a sheaf of ideals -/

section IdealComplement

variable (Y : AlgebraicSpaces B S hS) (J : IdealSheaves B S hS Y.1 Y.2)

/-- The points of a chart of `Y ∖ V(ℐ)` lie in the unit locus of `ℐ`. -/
theorem range_pointsMap_pc_subset (P : SmallEtale B S hS (idealComplement B S hS Y J).1) :
    Set.range (pointsMap B S hS _ (pc B S hS Y J P).1.hom) ⊆ idealUnitLocus B S hS Y J := by
  rintro _ ⟨y, rfl⟩
  rw [← range_pointsMap_idealComplementι B S hS Y J]
  exact ⟨_, (pointsMap_comp_apply B S hS P.1.hom (idealComplementι B S hS Y J).hom y).symm⟩

end IdealComplement

/-! ### The generic trivialization -/

/-- A linear map `f : M ⟶ N` is a base change if the induced map `T ⊗ M ⟶ N` is bijective. -/
theorem isBaseChange_of_bijective_liftBaseChange {R T M N : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module T N]
    [IsScalarTower R T N] (f : M →ₗ[R] N)
    (h : Function.Bijective (LinearMap.liftBaseChange T f)) : IsBaseChange T f :=
  IsBaseChange.of_equiv (LinearEquiv.ofBijective (LinearMap.liftBaseChange T f) h) fun x ↦ by simp

/-- The sections of a finite product of modules are the product of the sections. -/
theorem bijective_pi_π_val_app_fin {Y : AlgebraicSpaces B S hS} {r : ℕ}
    (F : Fin r → Modules.{u, u} B S hS Y.1 Y.2) (U : (SmallEtale B S hS Y.1)ᵒᵖ) :
    Function.Bijective (fun x : (∏ᶜ F).val.obj U ↦ fun i ↦ ((Pi.π F i).val.app U).hom x) :=
  SheafOfModules.bijective_pi_π_val_app F U

/-- If the complement of `V(ℐ)` is the image of a chart `D` that is an open immersion, then every
chart of the complement has a unique morphism to `D`. -/
private theorem nonempty_unique_pc_hom (Y : AlgebraicSpaces B S hS)
    (J : IdealSheaves B S hS Y.1 Y.2)
    {D : SmallEtale B S hS Y.1} (hDoi : IsOpenImmersion B S hS D.1.hom)
    (hJ : idealUnitLocus B S hS Y J = Set.range (pointsMap B S hS _ D.1.hom))
    (P : SmallEtale B S hS (idealComplement B S hS Y J).1) :
    Nonempty (Unique (pc B S hS Y J P ⟶ D)) := by
  obtain ⟨h, hh⟩ := exists_comp_eq_of_isOpenImmersion B S hS Y.2
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _) hDoi (pc B S hS Y J P).1.hom
    ((range_pointsMap_pc_subset B S hS Y J P).trans hJ.le)
  have _ : Mono D.1.hom := mono_of_presheaf_isOpenImmersion hDoi
  refine (unique_iff_subsingleton_and_nonempty _).2 ⟨⟨fun l₁ l₂ ↦ ?_⟩,
    ⟨ObjectProperty.homMk (CostructuredArrow.homMk (yoneda.preimage h)
      (by rwa [Functor.map_preimage]))⟩⟩
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  apply yoneda.map_injective
  apply (cancel_mono D.1.hom).1
  exact (CostructuredArrow.w l₁.hom).trans (CostructuredArrow.w l₂.hom).symm

/-- If every chart of the complement of `V(ℐ)` has a unique morphism to `D`, then a section over `D`
extends to a section over the complement. -/
private theorem exists_section_idealComplement (Y : AlgebraicSpaces B S hS)
    (J : IdealSheaves B S hS Y.1 Y.2) (G : Modules.{u, u} B S hS Y.1 Y.2)
    {D : SmallEtale B S hS Y.1}
    (hu : ∀ P : SmallEtale B S hS (idealComplement B S hS Y J).1,
      Nonempty (Unique (pc B S hS Y J P ⟶ D))) (x : G.val.obj (op D)) :
    ∃ s : ((restrictToIdealComplement B S hS Y J).obj G).sections,
      ∀ P (l : pc B S hS Y J P ⟶ D), s.val (op P) = (G.val.map l.op).hom x := by
  let u := fun P ↦ Classical.choice (hu P)
  refine ⟨⟨fun P ↦ (G.val.map (u P.unop).default.op).hom x, fun {P₁ P₂} f ↦ ?_⟩, fun P l ↦
    congrArg (fun m : pc B S hS Y J P ⟶ D ↦ (G.val.map m.op).hom x) ((u P).uniq l).symm⟩
  have h := congrArg (fun m : pc B S hS Y J P₂.unop ⟶ D ↦ (G.val.map m.op).hom x)
    ((u P₂.unop).instSubsingleton.elim
      ((smallEtalePostcomp B S hS (idealComplementι B S hS Y J)
        (isEtale_idealComplementι B S hS Y J)).map f.unop ≫ (u P₁.unop).default)
      (u P₂.unop).default)
  exact (congrArg (fun φ ↦ ModuleCat.Hom.hom φ x) (G.val.map_comp (u P₁.unop).default.op
    ((smallEtalePostcomp B S hS (idealComplementι B S hS Y J)
      (isEtale_idealComplementι B S hS Y J)).map f.unop).op)).symm.trans h

/-- A basis of the sections of a cartesian module over an affine chart restricts to a basis over
every affine chart that maps to it. -/
private theorem bijective_sum_smul_restrict (Y : AlgebraicSpaces B S hS)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hcart : IsCartesianOnAffineCharts G)
    {D P : SmallEtale B S hS Y.1} (hD : IsAffine (chartScheme D)) (hP : IsAffine (chartScheme P))
    (l : P ⟶ D) {r : ℕ}
    (b : Module.Basis (Fin r) (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D)))
    (s : Fin r → G.val.obj (op P)) (hs : ∀ k, s k = (G.val.map l.op).hom (b k)) :
    Function.Bijective (fun a : Fin r → chartRing B S hS Y.1 Y.2 P ↦ ∑ k, a k • s k) := by
  let := chartAlgebra (hF := Y.2) l
  let := chartSectionsModule G l
  have := chartSections_isScalarTower G l
  have hbc : IsBaseChange (chartRing B S hS Y.1 Y.2 P) (chartRestrictLinear G l) :=
    isBaseChange_of_bijective_liftBaseChange _ (hcart D P hD hP l)
  let cb := IsBaseChange.basis b hbc
  have heq : (fun a : Fin r → chartRing B S hS Y.1 Y.2 P ↦ ∑ k, a k • s k) =
      cb.equivFun.symm := by
    funext a
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [IsBaseChange.basis_apply]
    exact congrArg (a k • ·) (hs k)
  rw [heq]
  exact cb.equivFun.symm.bijective

/-- Let `𝒢` be a coherent module on a nonempty reduced Noetherian algebraic space `Y`. There are a
quasi-coherent sheaf of ideals `ℐ` with nonempty complement `U = Y ∖ V(ℐ)` and finitely many
sections of `𝒢` over `U` that are a basis of its sections over every affine chart of `U`. -/
theorem exists_generic_basis
    (Y : AlgebraicSpaces B S hS) (hN : IsNoetherian B S hS Y.1)
    (hred : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsReduced V))
    (hne : Nonempty (points B S hS Y.1))
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : IsCoherent B S hS Y.1 Y.2 G) :
    ∃ (J : IdealSheaves B S hS Y.1 Y.2) (r : ℕ)
      (sec : Fin r → ((restrictToIdealComplement B S hS Y J).obj G).sections),
      J.toSheafOfModules.IsQuasicoherentOnSite ∧ (idealUnitLocus B S hS Y J).Nonempty ∧
      ∀ P : SmallEtale B S hS (idealComplement B S hS Y J).1, IsAffine (chartScheme P) →
        Function.Bijective (fun a : Fin r → chartRing B S hS Y.1 Y.2 (pc B S hS Y J P) ↦
          ∑ k, a k • (show G.val.obj (op (pc B S hS Y J P)) from (sec k).val (op P))) := by
  have hcart : IsCartesianOnAffineCharts G :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Y.1 Y.2 G
      hG.toIsQuasicoherentOnSite
  obtain ⟨D, hDaff, hDne, hDoi, hfree, hfin⟩ :=
    exists_free_isOpenImmersion_chart B S hS Y hN hred hne G hG
  have := nontrivial_chartRing_of_nonempty B S hS Y hDne
  obtain ⟨r, ⟨b⟩⟩ : ∃ r : ℕ,
      Nonempty (Module.Basis (Fin r) (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D))) :=
    ⟨_, ⟨Module.finBasis _ _⟩⟩
  have hW₀open : IsOpen (Set.range (pointsMap B S hS _ D.1.hom)) :=
    isOpen_range_pointsMap_of_isOpenImmersion B S hS _ hDoi
  obtain ⟨J, hJq, hJunit⟩ : ∃ J : IdealSheaves B S hS Y.1 Y.2,
      J.toSheafOfModules.IsQuasicoherentOnSite ∧
        idealUnitLocus B S hS Y J = Set.range (pointsMap B S hS _ D.1.hom) :=
    ⟨reducedIdealSheaf B S hS Y _ hW₀open.isClosed_compl,
      isQuasicoherentOnSite_reducedIdealSheaf B S hS Y _ hW₀open.isClosed_compl,
      compl_injective (idealZeroLocus_reducedIdealSheaf B S hS Y _ hW₀open.isClosed_compl)⟩
  have hu := nonempty_unique_pc_hom B S hS Y J hDoi hJunit
  choose sec hsec using fun k ↦ exists_section_idealComplement B S hS Y J G hu (b k)
  refine ⟨J, r, sec, hJq, ?_, fun P hP ↦ ?_⟩
  · obtain ⟨x⟩ := hDne
    exact ⟨_, hJunit.ge ⟨(pointsEquivScheme B S hS _).symm x, rfl⟩⟩
  obtain ⟨hl⟩ := hu P
  exact bijective_sum_smul_restrict B S hS Y G hcart hDaff hP hl.default b _
    fun k ↦ hsec k P hl.default

end AlgebraicGeometry.Space

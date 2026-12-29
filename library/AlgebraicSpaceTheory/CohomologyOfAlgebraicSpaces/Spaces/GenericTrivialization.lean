/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GenericTrivialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitChartDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteDirectImageCoherence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocusDecent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealComplementChartOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedIdealSheafOfClosedSet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedSchematicLocus
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Localization.FreeAwayReduced
public import Preliminaries.ModulesOnSites.Sheaf.PiSections
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence

/-!
# Generic trivialization of a coherent module on a reduced Noetherian algebraic space

Let `Y` be a Noetherian algebraic space over a scheme `S` which is étale-locally reduced, and let
`𝒢` be a coherent `𝒪_Y`-module.  This file produces a quasi-coherent sheaf of ideals `ℐ ⊆ 𝒪_Y`
whose open complement `U = Y ∖ V(ℐ)` is nonempty, an integer `r ≥ 0` and a map

`ψ : ℐ^{⊕ r} ⟶ 𝒢`

which is bijective on the sections over every étale chart carrying the unit ideal of `ℐ`, that is,
an isomorphism over `U`.  This is the input of Stacks 07UQ, whose proof obtains it from a dense
open subspace which is a scheme (Properties of Spaces, Proposition 06NH), generic freeness of a
coherent module on it, and the surjectivity half of Stacks 07UM.

The argument is that one, carried out on the small étale site.

* A Noetherian algebraic space is decent, so it has a dense open subspace which is
  representable by a scheme; an affine open of that scheme is an étale chart `D` of `Y` whose
  structure morphism is an open immersion, with Noetherian reduced ring of functions `A`.
* The sections `M = 𝒢(D)` form a finite `A`-module, free over `A_f` for a nonzero `f ∈ A`
  (`Module.exists_ne_zero_free_localizedModule_away_of_isReduced`); the basic open `D_f` is again
  such a chart, and `𝒢(D_f) = M_f` is free over `𝒪(D_f) = A_f`, with a basis `b₁, …, b_r`.
* Let `U ⊆ Y` be the image of `D_f`, an open subspace, and `ℐ` the ideal sheaf of the
  complement.  Every étale chart of `U` factors uniquely through `D_f`, so the basis gives `r`
  sections of `𝒢|_U`, which over every affine chart of `U` form a basis because `𝒢` is
  cartesian on affine charts.
* By the "in particular" display of Stacks 07UM each section extends to a map `ℐⁿ ⟶ 𝒢`; summing
  over a common exponent gives `ψ : (ℐⁿ)^{⊕ r} ⟶ 𝒢`, bijective over the affine charts of `U`,
  hence over all charts of `U` because the affine charts are a dense subsite.

## Main results

* `AlgebraicGeometry.Space.exists_isAffine_isOpenImmersion_chart`: a decent algebraic space with
  a point has an affine étale chart with a point whose structure morphism is an open immersion.
* `AlgebraicGeometry.Space.exists_comp_eq_of_isOpenImmersion`: a morphism into an algebraic space
  whose points lie in the image of an open immersion from a scheme factors through it.

## References

* [Stacks Project, Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)
* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 07UQ](https://stacks.math.columbia.edu/tag/07UQ)
* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Open immersion charts -/

/-- **A morphism into an algebraic space whose points lie in the image of an open immersion from
a scheme factors through that open immersion.**  The range of the open immersion is an open
subspace, isomorphic to the scheme, and a morphism whose points land in an open subspace factors
through it (Stacks 03IE). -/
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

/-- The inclusion of an open subscheme of a scheme of the site is an open immersion of
presheaves. -/
private theorem isOpenImmersion_yoneda_map_openSubHom (T : BigFppfOver B S hS)
    (O : T.left.obj.Opens) : IsOpenImmersion B S hS (yoneda.map (openSubHom _ O)) := by
  refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@AlgebraicGeometry.IsOpenImmersion.{u}) _).2 ?_
  rw [toScheme_map_openSubHom]
  exact Scheme.Opens.instIsOpenImmersionι O

/-- **A decent algebraic space with a point has an affine étale chart with a point whose
structure morphism is an open immersion.**  The space has a dense open subspace which is
representable by a scheme (Stacks 06NH); that subspace has a point, and an affine open of the
representing scheme around it is the required chart. -/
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

/-- A Noetherian algebraic space is decent: it is quasi-separated, hence Zariski locally
quasi-separated. -/
theorem isDecentSpace_of_isNoetherian (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hN : IsNoetherian B S hS hZ X) : IsDecentSpace B S hS X :=
  isDecentSpace_of_isZariskiLocallyQuasiSeparatedOver B S hS hZ X hX
    (isZariskiLocallyQuasiSeparatedOver_of_quasiSeparated B S hS hZ X hX hN.2.1)

/-- The ring of functions of a nonempty chart is nontrivial. -/
private theorem nontrivial_chartRing_of_nonempty (Y : AlgebraicSpaces B S hS)
    {D : SmallEtale B S hS Y.1} (h : Nonempty (chartScheme D)) :
    Nontrivial (chartRing B S hS Y.1 Y.2 D) := by
  obtain ⟨x⟩ := h
  exact ((chartScheme D).presheaf.germ ⊤ x trivial).hom.domain_nontrivial

/-- **A coherent module on a nonempty reduced Noetherian algebraic space is free over some
nonempty affine étale chart whose structure morphism is an open immersion.**

An affine chart `D` which is an open immersion exists by
`AlgebraicGeometry.Space.exists_isAffine_isOpenImmersion_chart`; its ring of functions `A` is
reduced, Noetherian and nonzero, and the sections over it form a finite `A`-module, free over
`A_f` for some nonzero `f`.  The basic open of `f` is the required chart: its ring of functions is
`A_f`, the sections over it are the localization away from `f`, and it is nonempty because `f` is
a nonzero function on a reduced affine scheme. -/
theorem exists_free_isOpenImmersion_chart (hZ : B.Contains (⊤_ Scheme.{u}))
    (Y : AlgebraicSpaces B S hS) (hN : IsNoetherian B S hS hZ Y.1)
    (hred : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} => IsReduced V))
    (hne : Nonempty (points B S hS Y.1))
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : IsCoherent B S hS Y.1 Y.2 G) :
    ∃ D : SmallEtale B S hS Y.1, IsAffine (chartScheme D) ∧ Nonempty (chartScheme D) ∧
      IsOpenImmersion B S hS D.1.hom ∧
      Module.Free (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D)) ∧
      Module.Finite (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D)) := by
  have : Fact (HasEtaleLocalProperty B S hS Y.1
      (fun V : Scheme.{u} => IsLocallyNoetherian V)) := ⟨hN.2.2⟩
  have hft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS Y.1 Y.2).J G.val :=
    ((isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS Y.1 Y.2 G).1 hG).2
  have hcart : IsCartesianOnAffineCharts G :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Y.1 Y.2 G
      hG.toIsQuasicoherentOnSite
  obtain ⟨D, hDaff, hDne, hDoi⟩ := exists_isAffine_isOpenImmersion_chart B S hS Y.2
    (isDecentSpace_of_isNoetherian B S hS hZ Y.2 hN) hne
  have hDred : IsReduced (chartScheme D) :=
    (exists_atlas_iff_forall_etale B S hS Y.1 (fun V : Scheme.{u} => IsReduced V) Y.2).mp hred
      D.obj.left D.obj.hom D.property
  have hDnoeth : IsLocallyNoetherian (chartScheme D) := isLocallyNoetherian_chart B S hS hN.2.2 D
  have : _root_.IsReduced (chartRing B S hS Y.1 Y.2 D) := @IsReduced.component_reduced _ hDred ⊤
  have : IsNoetherianRing (chartRing B S hS Y.1 Y.2 D) :=
    @IsLocallyNoetherian.component_noetherian _ hDnoeth ⟨⊤, @isAffineOpen_top _ hDaff⟩
  have := nontrivial_chartRing_of_nonempty B S hS Y hDne
  have : Module.Finite (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D)) :=
    moduleFinite_sections_of_isFiniteType B S hS Y.1 Y.2 hcart hft hDaff
  obtain ⟨f, hf0, hfree⟩ := Module.exists_ne_zero_free_localizedModule_away_of_isReduced
    (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D))
  let D' := openChart B S hS Y.1 D ((chartScheme D).basicOpen f)
  let ι := openChartInclusion B S hS Y.1 D ((chartScheme D).basicOpen f)
  have hD'aff : IsAffine (chartScheme D') :=
    isAffine_chartScheme_openChart_basicOpen B S hS Y.1 D hDaff f
  let := chartAlgebra (hF := Y.2) ι
  let := chartSectionsModule G ι
  have := chartSections_isScalarTower G ι
  have := isLocalization_away_chartRing_openChart_basicOpen B S hS Y.2 D hDaff f
  have := isLocalizedModule_chartRestrictLinear_openChart_basicOpen B S hS Y.2 G hcart D
    hDaff f
  have hD'free : Module.Free (chartRing B S hS Y.1 Y.2 D') (G.val.obj (op D')) :=
    Module.Free.of_isLocalizedModule_of_free_localizedModule (Submonoid.powers f)
      (chartRing B S hS Y.1 Y.2 D') (chartRestrictLinear G ι)
  have hD'ne : Nonempty (chartScheme D') := by
    have hne' : ((chartScheme D).basicOpen f : Set (chartScheme D)).Nonempty := by
      by_contra hcon
      exact hf0 (@eq_zero_of_basicOpen_eq_bot _ hDred _ f (SetLike.coe_injective
        (Set.not_nonempty_iff_eq_empty.1 hcon)))
    obtain ⟨x, hx⟩ := hne'
    exact ⟨⟨x, hx⟩⟩
  exact ⟨D', hD'aff, hD'ne, MorphismProperty.comp_mem _ _ _
    (isOpenImmersion_yoneda_map_openSubHom B S hS _ _) hDoi, hD'free,
    moduleFinite_sections_of_isFiniteType B S hS Y.1 Y.2 hcart hft hD'aff⟩

/-! ### Charts of the open complement of a sheaf of ideals -/

section IdealComplement

variable (Y : AlgebraicSpaces B S hS) (J : IdealSheaves B S hS Y.1 Y.2)

/-- The image in `Y` of a point of an étale chart of `U = Y ∖ V(ℐ)` lies in the unit locus of
`ℐ`. -/
theorem range_pointsMap_pc_subset (P : SmallEtale B S hS (idealComplement B S hS Y J).1) :
    Set.range (pointsMap B S hS _ (pc B S hS Y J P).1.hom) ⊆ idealUnitLocus B S hS Y J := by
  rintro _ ⟨y, rfl⟩
  rw [← range_pointsMap_idealComplementι B S hS Y J]
  exact ⟨_, (pointsMap_comp_apply B S hS P.1.hom (idealComplementι B S hS Y J).hom y).symm⟩

end IdealComplement

/-! ### The generic trivialization -/

/-- A module over a ring `B` which is the base change of an `A`-module along `A ⟶ B` through a
bijective comparison map is a base change in the sense of `IsBaseChange`. -/
theorem isBaseChange_of_bijective_liftBaseChange {R T M N : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module T N]
    [IsScalarTower R T N] (f : M →ₗ[R] N)
    (h : Function.Bijective (LinearMap.liftBaseChange T f)) : IsBaseChange T f := by
  let e := LinearEquiv.ofBijective (LinearMap.liftBaseChange T f) h
  have h2 : f = (e.toLinearMap.restrictScalars R) ∘ₗ (TensorProduct.mk R T M 1) := by
    ext x
    simp [e]
  rw [h2]
  exact (TensorProduct.isBaseChange R M T).comp (IsBaseChange.ofEquiv e)

/-- The sections of a finite product of `𝒪_Y`-modules over a chart are the product of the
sections, through the projections. -/
theorem bijective_pi_π_val_app_fin {Y : AlgebraicSpaces B S hS} {r : ℕ}
    (F : Fin r → Modules.{u, u} B S hS Y.1 Y.2) (U : (SmallEtale B S hS Y.1)ᵒᵖ) :
    Function.Bijective (fun x : (∏ᶜ F).val.obj U => fun i => ((Pi.π F i).val.app U).hom x) :=
  SheafOfModules.bijective_pi_π_val_app F U

/-- **A coherent module on a nonempty reduced Noetherian algebraic space is free over a nonempty
open subspace, with a basis of sections.**  There are a quasi-coherent sheaf of ideals `ℐ ⊆ 𝒪_Y`
with nonempty unit locus and sections `s₁, …, s_r` of `𝒢` over `U = Y ∖ V(ℐ)` which form a basis
of the sections of `𝒢` over every affine étale chart of `U`.

The open subspace is the image of a chart `D` over which `𝒢` is free
(`AlgebraicGeometry.Space.exists_free_isOpenImmersion_chart`), and the sections are the images
of a basis over `D`: every étale chart of `U` factors uniquely through `D`, and over an affine
one the sections of `𝒢` are the base change of those over `D`, because `𝒢` is quasi-coherent. -/
theorem exists_generic_basis (hZ : B.Contains (⊤_ Scheme.{u}))
    (Y : AlgebraicSpaces B S hS) (hN : IsNoetherian B S hS hZ Y.1)
    (hred : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} => IsReduced V))
    (hne : Nonempty (points B S hS Y.1))
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : IsCoherent B S hS Y.1 Y.2 G) :
    ∃ (J : IdealSheaves B S hS Y.1 Y.2) (r : ℕ)
      (sec : Fin r → ((restrictToIdealComplement B S hS Y J).obj G).sections),
      J.toSheafOfModules.IsQuasicoherentOnSite ∧ (idealUnitLocus B S hS Y J).Nonempty ∧
      ∀ P : SmallEtale B S hS (idealComplement B S hS Y J).1, IsAffine (chartScheme P) →
        Function.Bijective (fun a : Fin r → chartRing B S hS Y.1 Y.2 (pc B S hS Y J P) =>
          ∑ k, a k • (show G.val.obj (op (pc B S hS Y J P)) from (sec k).val (op P))) := by
  have hcart : IsCartesianOnAffineCharts G :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Y.1 Y.2 G
      hG.toIsQuasicoherentOnSite
  obtain ⟨D, hDaff, hDne, hDoi, hfree, hfin⟩ :=
    exists_free_isOpenImmersion_chart B S hS hZ Y hN hred hne G hG
  have := nontrivial_chartRing_of_nonempty B S hS Y hDne
  obtain ⟨r, ⟨b⟩⟩ : ∃ r : ℕ,
      Nonempty (Module.Basis (Fin r) (chartRing B S hS Y.1 Y.2 D) (G.val.obj (op D))) :=
    ⟨_, ⟨Module.finBasis _ _⟩⟩
  -- the ideal sheaf of the complement of the image of `D`
  have hW₀open : IsOpen (Set.range (pointsMap B S hS _ D.1.hom)) :=
    isOpen_range_pointsMap_of_isOpenImmersion B S hS _ hDoi
  obtain ⟨J, hJq, hJunit⟩ : ∃ J : IdealSheaves B S hS Y.1 Y.2,
      J.toSheafOfModules.IsQuasicoherentOnSite ∧
        idealUnitLocus B S hS Y J = Set.range (pointsMap B S hS _ D.1.hom) :=
    ⟨reducedIdealSheaf B S hS Y _ hW₀open.isClosed_compl,
      isQuasicoherentOnSite_reducedIdealSheaf B S hS Y _ hW₀open.isClosed_compl,
      compl_injective (idealZeroLocus_reducedIdealSheaf B S hS Y _ hW₀open.isClosed_compl)⟩
  have hlift : ∀ P : SmallEtale B S hS (idealComplement B S hS Y J).1,
      Nonempty (pc B S hS Y J P ⟶ D) := by
    intro P
    obtain ⟨h, hh⟩ := exists_comp_eq_of_isOpenImmersion B S hS Y.2
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _) hDoi (pc B S hS Y J P).1.hom
      ((range_pointsMap_pc_subset B S hS Y J P).trans hJunit.le)
    refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk (yoneda.preimage h) ?_)⟩
    rwa [Functor.map_preimage]
  have hsub : ∀ P : SmallEtale B S hS (idealComplement B S hS Y J).1,
      Subsingleton (pc B S hS Y J P ⟶ D) := by
    intro P
    have _ : Mono D.1.hom := mono_of_presheaf_isOpenImmersion hDoi
    refine ⟨fun l₁ l₂ => ?_⟩
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    apply yoneda.map_injective
    apply (cancel_mono D.1.hom).1
    exact (CostructuredArrow.w l₁.hom).trans (CostructuredArrow.w l₂.hom).symm
  obtain ⟨lift⟩ : Nonempty (∀ P : SmallEtale B S hS (idealComplement B S hS Y J).1,
      pc B S hS Y J P ⟶ D) := ⟨fun P => Classical.choice (hlift P)⟩
  obtain ⟨sec, hsec⟩ : ∃ sec : Fin r → ((restrictToIdealComplement B S hS Y J).obj G).sections,
      ∀ k P, (sec k).val (op P) = (G.val.map (lift P).op).hom (b k) :=
    ⟨fun k => ⟨fun P => (G.val.map (lift P.unop).op).hom (b k), fun {P₁ P₂} f => by
      have h := congrArg (fun m : pc B S hS Y J P₂.unop ⟶ D => (G.val.map m.op).hom (b k))
        ((hsub P₂.unop).elim
          ((smallEtalePostcomp B S hS (idealComplementι B S hS Y J)
            (isEtale_idealComplementι B S hS Y J)).map f.unop ≫ lift P₁.unop) (lift P₂.unop))
      exact (congrArg (fun φ => ModuleCat.Hom.hom φ (b k)) (G.val.map_comp (lift P₁.unop).op
        ((smallEtalePostcomp B S hS (idealComplementι B S hS Y J)
          (isEtale_idealComplementι B S hS Y J)).map f.unop).op)).symm.trans h⟩,
      fun _ _ => rfl⟩
  refine ⟨J, r, sec, hJq, ?_, fun P hP => ?_⟩
  · obtain ⟨x⟩ := hDne
    exact ⟨_, hJunit.ge ⟨(pointsEquivScheme B S hS _).symm x, rfl⟩⟩
  let := chartAlgebra (hF := Y.2) (lift P)
  let := chartSectionsModule G (lift P)
  have := chartSections_isScalarTower G (lift P)
  have hbc : IsBaseChange (chartRing B S hS Y.1 Y.2 (pc B S hS Y J P))
      (chartRestrictLinear G (lift P)) :=
    isBaseChange_of_bijective_liftBaseChange _ (hcart D (pc B S hS Y J P) hDaff hP (lift P))
  let cb := IsBaseChange.basis b hbc
  have heq : (fun a : Fin r → chartRing B S hS Y.1 Y.2 (pc B S hS Y J P) =>
      ∑ k, a k • (show G.val.obj (op (pc B S hS Y J P)) from (sec k).val (op P))) =
      cb.equivFun.symm := by
    funext a
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [IsBaseChange.basis_apply]
    exact congrArg (a k • ·) (hsec k P)
  rw [heq]
  exact cb.equivFun.symm.bijective

end AlgebraicGeometry.Space

end

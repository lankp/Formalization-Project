/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealSheafDataFromCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic

/-!
# Sheaves of ideals on an algebraic space and on its étale charts

Let `X` be an algebraic space over `S` and let `𝓘 ⊆ 𝒪_X` be a sheaf of ideals on its small étale
site that is cartesian on affine charts: for a morphism of affine étale charts, the sections over
the source are the base change of those over the target.  Then `𝓘` induces a quasi-coherent sheaf
of ideals on the scheme of each étale chart, compatibly with inverse image.  For a surjective étale
chart `U ⟶ X` the sheaf of ideals on `U` is invariant under `U ×_X U`.

## Main definitions

* `AlgebraicGeometry.Space.chartIdeal`: the ideal of sections of `𝓘` over an étale chart.
* `AlgebraicGeometry.Space.openChartIdeal`: the ideal of sections of `𝓘` over an open subscheme of a
  chart.
* `AlgebraicGeometry.Space.idealSheafDataOfChart`: the sheaf of ideals which `𝓘` induces on the
  scheme of a chart.

## Main results

* `AlgebraicGeometry.Space.comap_idealSheafDataOfChart`: the sheaves of ideals on the charts are
  compatible with inverse image.
* `AlgebraicGeometry.Space.ker_appTop_subschemeι_idealSheafDataOfChart`: on an affine chart, the
  functions which vanish on the closed subscheme of the sheaf of ideals are the sections of `𝓘`.
* `AlgebraicGeometry.Space.exists_idealSheafData_of_isCartesianOnAffineCharts`: `𝓘` comes from an
  invariant sheaf of ideals on a surjective étale chart.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 01QX](https://stacks.math.columbia.edu/tag/01QX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-! ### Global sections of open subschemes -/

/-- The isomorphism `Γ(V, ⊤) ≅ Γ(Z, V)` is natural in the open subscheme `V` of `Z`. -/
theorem homOfLE_appTop_comp_topIso_hom {Z : Scheme.{u}} {V W : Z.Opens} (h : W ≤ V) :
    (Z.homOfLE h).appTop ≫ W.topIso.hom =
      V.topIso.hom ≫ Z.presheaf.map (homOfLE h).op :=
  Scheme.restrictFunctorΓ.hom.naturality (X := op V) (Y := op W) (homOfLE h).op

/-- The isomorphisms `Γ(V, ⊤) ≅ Γ(Z, V)` and `Γ(W, ⊤) ≅ Γ(Y, W)` identify the map on global
functions of the restriction `W ⟶ V` of `g : Y ⟶ Z` with the map `Γ(Z, V) ⟶ Γ(Y, W)` of `g`. -/
theorem resLE_appTop_comp_topIso_hom {Y Z : Scheme.{u}} (g : Y ⟶ Z) {V : Z.Opens}
    {W : Y.Opens} (h : W ≤ g ⁻¹ᵁ V) :
    (g.resLE V W h).appTop ≫ W.topIso.hom = V.topIso.hom ≫ g.appLE V W h := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On global functions, the inclusion of `Z` as an open subscheme of itself is the inverse of the
isomorphism `Γ(⊤, ⊤) ≅ Γ(Z, ⊤)`. -/
theorem appTop_ι_top {Z : Scheme.{u}} :
    (⊤ : Z.Opens).ι.appTop = (⊤ : Z.Opens).topIso.inv := by
  rw [Scheme.Hom.appTop, Scheme.Opens.ι_app, Scheme.Opens.topIso_inv]
  exact congrArg Z.presheaf.map (Subsingleton.elim _ _)

/-- For a morphism `g : Y ⟶ Z` of schemes, `Y` is covered by affine opens each of which `g` maps
into an affine open of `Z`. -/
theorem exists_affineOpens_le_preimage {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    ∃ (W : Y → Y.affineOpens) (V : Y → Z.affineOpens),
      (∀ x, (W x).1 ≤ g ⁻¹ᵁ (V x).1) ∧ ⨆ x, (W x).1 = ⊤ := by
  choose V hV hVx using fun x : Y ↦
    exists_isAffineOpen_mem_and_subset (show g x ∈ (⊤ : Z.Opens) from trivial)
  choose W hW hWx using fun x : Y ↦
    exists_isAffineOpen_mem_and_subset (show x ∈ g ⁻¹ᵁ V x from (hVx x).1)
  exact ⟨fun x ↦ ⟨W x, hW x⟩, fun x ↦ ⟨V x, hV x⟩, fun x ↦ (hWx x).2, top_le_iff.1 fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.2 ⟨x, (hWx x).1⟩⟩

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Open subobjects of the site -/

/-- The structure morphism of an open subscheme of an object of the big fppf site of `S` is the
inclusion followed by the structure morphism of the object. -/
theorem inclusion_map_openSub_hom (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    B.inclusion.map (openSub A O).hom = O.ι ≫ B.inclusion.map A.hom := by
  rw [← Over.w (openSubHom A O), B.inclusion.map_comp]
  exact congrArg (· ≫ B.inclusion.map A.hom) (toScheme_map_openSubHom B S hS A O)

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The morphism of schemes of the morphism between the charts of two opens `O ≤ O'` is the
inclusion. -/
theorem toScheme_map_toOver_map_openChartHomOfLE (A : SmallEtale B S hS F)
    {O O' : (chartScheme A).Opens} (h : O ≤ O') :
    (BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map (openChartHomOfLE B S hS F A h)) =
      (chartScheme A).homOfLE h :=
  rfl

/-- Let `m : A' ⟶ A` be a morphism of étale charts of `F`, and let `W` and `V` be opens of `A'` and
`A` such that `m` maps `W` into `V`.  Then the restriction `W ⟶ V` of `m` is a morphism of étale
charts. -/
theorem exists_openChartHom_resLE {A A' : SmallEtale B S hS F} (m : A' ⟶ A)
    (V : (chartScheme A).Opens) (W : (chartScheme A').Opens)
    (h : W ≤ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map m) ⁻¹ᵁ V) :
    ∃ n : openChart B S hS F A' W ⟶ openChart B S hS F A V,
      (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map n) =
        ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map m)).resLE V W h := by
  set ψ := (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map m) with hψ
  have hover : ψ ≫ B.inclusion.map ((SmallEtale.toOver B S hS F).obj A).hom =
      B.inclusion.map ((SmallEtale.toOver B S hS F).obj A').hom :=
    congrArg (fun q ↦ B.inclusion.map q) (Over.w ((SmallEtale.toOver B S hS F).map m))
  have key : ψ.resLE V W h ≫ V.ι = W.ι ≫ ψ := Scheme.Hom.resLE_comp_ι ψ h
  obtain ⟨n, hn⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS (X := openSub _ W)
    (Y := openSub _ V) (ψ.resLE V W h) (by
      rw [inclusion_map_openSub_hom, inclusion_map_openSub_hom]
      exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) key).trans <|
        (Category.assoc _ _ _).trans <| congrArg (W.ι ≫ ·) hover)
  have hcomm : n ≫ openSubHom _ V = openSubHom _ W ≫ (SmallEtale.toOver B S hS F).map m := by
    refine (BigFppfOver.toScheme B S hS).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, hn, toScheme_map_openSubHom,
      toScheme_map_openSubHom]
    exact key
  have hw : yoneda.map ((SmallEtale.toOver B S hS F).map m) ≫ A.1.hom = A'.1.hom :=
    CostructuredArrow.w m.1
  refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk n ?_), hn⟩
  change yoneda.map n ≫ yoneda.map (openSubHom _ V) ≫ A.1.hom =
    yoneda.map (openSubHom _ W) ≫ A'.1.hom
  rw [← Category.assoc, ← yoneda.map_comp, hcomm, yoneda.map_comp, Category.assoc, hw]

/-! ### The ideal of sections of a sheaf of ideals over a chart -/

variable (X : AlgebraicSpaces B S hS)

/-- The ideal of sections over an étale chart `A` of a sheaf of ideals `N` of the structure sheaf of
`X`. -/
noncomputable abbrev chartIdeal
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (A : SmallEtale B S hS X.1) : Ideal (chartRing B S hS X.1 X.2 A) :=
  N.obj (op A)

/-- The isomorphism `Γ(V, ⊤) ≅ Γ(A, V)` for an open `V` of an étale chart `A`, as a ring
homomorphism from the ring of the chart `V`. -/
noncomputable abbrev openChartTopRingHom (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) :
    chartRing B S hS X.1 X.2 (openChart B S hS X.1 A V) →+*
      Γ(chartScheme A, V) :=
  V.topIso.hom.hom

variable (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)

/-- Let `m : A' ⟶ A` be a morphism of étale charts.  If the sections of a sheaf of ideals over `A`
generate those over `A'`, then the ideal of sections over `A'` is the image ideal of that over `A`.
-/
theorem chartIdeal_map_of_surjective_sectionsBaseChange
    {A A' : SmallEtale B S hS X.1} (m : A' ⟶ A)
    (hm : Function.Surjective (sectionsBaseChange N.toSheafOfModules m)) :
    Ideal.map (chartRestrict (hF := X.2) m) (chartIdeal B S hS X N A) =
      chartIdeal B S hS X N A' := by
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rw [Ideal.map_le_iff_le_comap]
    exact fun x hx ↦ N.map_mem m.op hx
  · obtain ⟨z, hz⟩ := hm ⟨y, hy⟩
    rw [show y = (sectionsBaseChange N.toSheafOfModules m z).1 by rw [hz]]
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
        change b * chartRestrict (hF := X.2) m x.1 ∈ _
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ x.2)
    | add a b ha hb =>
        rw [map_add]
        exact Ideal.add_mem _ ha hb

/-- For a sheaf of ideals that is cartesian on affine charts and a morphism `A' ⟶ A` of affine
charts, the ideal of sections over `A'` is the image ideal of that over `A`. -/
theorem chartIdeal_map_of_isCartesianOnAffineCharts
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    {A A' : SmallEtale B S hS X.1}
    (hA : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj A))
    (hA' : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj A'))
    (m : A' ⟶ A) :
    Ideal.map (chartRestrict (hF := X.2) m) (chartIdeal B S hS X N A) =
      chartIdeal B S hS X N A' :=
  chartIdeal_map_of_surjective_sectionsBaseChange B S hS X N m (hN A A' hA hA' m).2

/-- The ideal of `Γ(A, V)` of sections over an open `V` of an étale chart `A` of a sheaf of ideals
of the structure sheaf of `X`. -/
noncomputable def openChartIdeal (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) : Ideal Γ(chartScheme A, V) :=
  Ideal.map (openChartTopRingHom B S hS X A V)
    (chartIdeal B S hS X N (openChart B S hS X.1 A V))

/-- Let `V` and `W` be affine opens of étale charts `A` and `A'`, let `n : W ⟶ V` be a morphism of
charts, and let `ρ : Γ(A, V) ⟶ Γ(A', W)` be its map on functions.  For a sheaf of ideals that is
cartesian on affine charts, the ideal of sections over `W` is the image under `ρ` of that over `V`.
-/
theorem openChartIdeal_map_of_chartHom
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    {A A' : SmallEtale B S hS X.1}
    {V : (chartScheme A).Opens} {W : (chartScheme A').Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (n : openChart B S hS X.1 A' W ⟶ openChart B S hS X.1 A V)
    (ρ : Γ(chartScheme A, V) ⟶ Γ(chartScheme A', W))
    (hcomm : ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map n)).appTop ≫ W.topIso.hom =
      V.topIso.hom ≫ ρ) :
    Ideal.map ρ.hom (openChartIdeal B S hS X N A V) =
      openChartIdeal B S hS X N A' W := by
  have hVa : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj
      (openChart B S hS X.1 A V)) := hV
  have hWa : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj
      (openChart B S hS X.1 A' W)) := hW
  have hρ : (CommRingCat.Hom.hom ρ).comp (openChartTopRingHom B S hS X A V)
      = (openChartTopRingHom B S hS X A' W).comp (chartRestrict (hF := X.2) n) :=
    (congrArg CommRingCat.Hom.hom hcomm).symm
  rw [openChartIdeal, openChartIdeal,
    ← chartIdeal_map_of_isCartesianOnAffineCharts B S hS X N hN hVa hWa n, Ideal.map_map,
    Ideal.map_map, hρ]

/-- For a sheaf of ideals that is cartesian on affine charts and affine opens `W ≤ V` of a chart,
the ideal of sections over `W` is the image ideal of that over `V`. -/
theorem openChartIdeal_map_presheaf_map
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules) (A : SmallEtale B S hS X.1)
    {V W : (chartScheme A).Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (h : W ≤ V) :
    Ideal.map ((chartScheme A).presheaf.map (homOfLE h).op).hom
        (openChartIdeal B S hS X N A V) =
      openChartIdeal B S hS X N A W :=
  openChartIdeal_map_of_chartHom B S hS X N hN hV hW
    (openChartHomOfLE B S hS X.1 A h) _ (by
      rw [toScheme_map_toOver_map_openChartHomOfLE]
      exact homOfLE_appTop_comp_topIso_hom h)

/-- Let `m : A' ⟶ A` be a morphism of étale charts which maps the affine open `W` of `A'` into the
affine open `V` of `A`.  For a sheaf of ideals that is cartesian on affine charts, the ideal of
sections over `W` is the image ideal of that over `V`. -/
theorem openChartIdeal_map_appLE
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    {A A' : SmallEtale B S hS X.1} (m : A' ⟶ A)
    {V : (chartScheme A).Opens} {W : (chartScheme A').Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (h : W ≤ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map m) ⁻¹ᵁ V) :
    Ideal.map (((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS X.1).map m)).appLE V W h).hom
        (openChartIdeal B S hS X N A V) =
      openChartIdeal B S hS X N A' W := by
  obtain ⟨n, hn⟩ := exists_openChartHom_resLE B S hS X.1 m V W h
  refine openChartIdeal_map_of_chartHom B S hS X N hN hV hW n _ ?_
  rw [hn]
  exact resLE_appTop_comp_topIso_hom _ h

/-- The quasi-coherent sheaf of ideals on the scheme of an étale chart `A` which a sheaf of ideals
of the structure sheaf of `X`, cartesian on affine charts, induces.  Its ideal over an affine open
`V` is the ideal of sections over `V`. -/
noncomputable def idealSheafDataOfChart
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules) (A : SmallEtale B S hS X.1) :
    (chartScheme A).IdealSheafData where
  ideal V := openChartIdeal B S hS X N A V.1
  map_ideal_basicOpen V f :=
    openChartIdeal_map_presheaf_map B S hS X N hN A V.2
      ((chartScheme A).affineBasicOpen f).2 _

/-- The ideal over an affine open `V` of the sheaf of ideals on a chart is the ideal of sections
over `V`. -/
theorem ideal_idealSheafDataOfChart
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules) (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).affineOpens) :
    (idealSheafDataOfChart B S hS X N hN A).ideal V = openChartIdeal B S hS X N A V.1 :=
  rfl

/-- For a morphism `m : A' ⟶ A` of étale charts, the sheaf of ideals on `A'` is the inverse image
of that on `A`. -/
theorem comap_idealSheafDataOfChart
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    {A A' : SmallEtale B S hS X.1} (m : A' ⟶ A) :
    (idealSheafDataOfChart B S hS X N hN A).comap
        ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map m)) =
      idealSheafDataOfChart B S hS X N hN A' := by
  obtain ⟨W, V, hle, hsup⟩ := exists_affineOpens_le_preimage
    ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map m))
  have key : ∀ x, ((idealSheafDataOfChart B S hS X N hN A).comap
        ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS X.1).map m))).ideal (W x) =
      (idealSheafDataOfChart B S hS X N hN A').ideal (W x) := by
    intro x
    rw [DCAG.IdealSheaf.ideal_comap_appLE _ _ (V x) (W x) (hle x),
      ideal_idealSheafDataOfChart, ideal_idealSheafDataOfChart]
    exact openChartIdeal_map_appLE B S hS X N hN m (V x).2 (W x).2 (hle x)
  exact le_antisymm
    (Scheme.IdealSheafData.le_of_iSup_eq_top W hsup fun x ↦ (key x).le)
    (Scheme.IdealSheafData.le_of_iSup_eq_top W hsup fun x ↦ (key x).ge)

/-! ### The closed subscheme cut out on an affine chart -/

/-- On an affine chart `A`, the functions which vanish on the closed subscheme of the sheaf of
ideals on `A` are the sections over `A` of the sheaf of ideals on `X`. -/
theorem ker_appTop_subschemeι_idealSheafDataOfChart
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules) (A : SmallEtale B S hS X.1)
    (hA : IsAffine (chartScheme A)) :
    RingHom.ker ((idealSheafDataOfChart B S hS X N hN A).subschemeι.appTop).hom =
      chartIdeal B S hS X N A := by
  have hT : IsAffineOpen (⊤ : (chartScheme A).Opens) := isAffineOpen_top _
  have hTa : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj
      (openChart B S hS X.1 A ⊤)) := hT
  have hAa : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙
    BigFppfOver.toScheme B S hS).obj A) := hA
  have hring : ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map
        (openChartInclusion B S hS X.1 A ⊤))).appTop ≫
      (⊤ : (chartScheme A).Opens).topIso.hom =
      𝟙 Γ(chartScheme A, (⊤ : (chartScheme A).Opens)) := by
    rw [toScheme_map_toOver_map_openChartInclusion, appTop_ι_top]
    exact Iso.inv_hom_id _
  have hcart := chartIdeal_map_of_isCartesianOnAffineCharts B S hS X N hN hAa hTa
    (openChartInclusion B S hS X.1 A ⊤)
  have hker : RingHom.ker ((idealSheafDataOfChart B S hS X N hN A).subschemeι.appTop).hom =
      (idealSheafDataOfChart B S hS X N hN A).ideal ⟨⊤, hT⟩ :=
    Scheme.IdealSheafData.ker_subschemeι_app _ ⟨⊤, hT⟩
  rw [hker,
    ideal_idealSheafDataOfChart, openChartIdeal, ← hcart, Ideal.map_map,
    show (openChartTopRingHom B S hS X A ⊤).comp
          (chartRestrict (hF := X.2) (openChartInclusion B S hS X.1 A ⊤)) =
        RingHom.id (chartRing B S hS X.1 X.2 A) from congrArg CommRingCat.Hom.hom hring]
  exact Ideal.map_id _

/-! ### Invariant sheaves of ideals on a surjective étale chart -/

section Chart

variable {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X.1}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) φ)

include hs he in
/-- For a surjective étale chart `U ⟶ X`, the source map of the relation `U ×_X U` is étale. -/
theorem etale_toScheme_map_atlasRelationSource :
    Etale ((BigFppfOver.toScheme B S hS).map (atlasRelationSource B S hS hs)) := by
  have hRI : MorphismProperty.RespectsIso (@Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Etale.{u})
  exact property_snd_of_isPullback B S hS hs.rep (he.rep.isPullback φ) (he.property_snd φ)

include hs he in
/-- For a surjective étale chart `φ : U ⟶ X`, the composite of the source map of `U ×_X U` with `φ`
is étale. -/
theorem presheaf_etale_atlasRelation :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
        (yoneda.map (atlasRelationSource B S hS hs) ≫ φ) :=
  etale_comp_of_scheme B S hS (atlasRelationSource B S hS hs) φ
    (etale_toScheme_map_atlasRelationSource B S hS X hs he) he

include hs he in
/-- Let `φ : U ⟶ X` be a surjective étale chart of an algebraic space, and let `I` be a sheaf of
ideals of the structure sheaf of `X`, cartesian on affine charts.  Then there is a quasi-coherent
sheaf of ideals `J` on `U` whose closed subscheme is invariant under `U ×_X U`, such that for each
affine étale chart `A` over `U` the functions which vanish on the closed subscheme of the inverse
image of `J` are the sections of `I` over `A`. -/
theorem exists_idealSheafData_of_isCartesianOnAffineCharts
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hI : IsCartesianOnAffineCharts I.toSheafOfModules) :
    ∃ J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData,
      ∃ _ : IsInvariantSubscheme B S hS hs (Subobject.mk J.subschemeι),
        ∀ A : SmallEtale B S hS X.1,
          IsAffine ((BigFppfOver.toScheme B S hS).obj
            ((SmallEtale.toOver B S hS X.1).obj A)) →
          ∀ m : A ⟶ (⟨CostructuredArrow.mk φ, he⟩ : SmallEtale B S hS X.1),
            RingHom.ker ((J.comap ((BigFppfOver.toScheme B S hS).map
                ((SmallEtale.toOver B S hS X.1).map m))).subschemeι.appTop).hom =
              I.obj (op A) := by
  refine ⟨idealSheafDataOfChart B S hS X I hI ⟨CostructuredArrow.mk φ, he⟩, ?_, ?_⟩
  · have key : ∀ g : atlasRelation B S hS hs ⟶ U,
        yoneda.map g ≫ φ = yoneda.map (atlasRelationSource B S hS hs) ≫ φ →
        (idealSheafDataOfChart B S hS X I hI
          (⟨CostructuredArrow.mk φ, he⟩ : SmallEtale B S hS X.1)).comap
          ((BigFppfOver.toScheme B S hS).map g) =
        idealSheafDataOfChart B S hS X I hI
          ⟨CostructuredArrow.mk (yoneda.map (atlasRelationSource B S hS hs) ≫ φ),
            presheaf_etale_atlasRelation B S hS X hs he⟩ := fun g hg ↦
      comap_idealSheafDataOfChart B S hS X I hI
        (A := ⟨CostructuredArrow.mk φ, he⟩)
        (A' := ⟨CostructuredArrow.mk (yoneda.map (atlasRelationSource B S hS hs) ≫ φ),
          presheaf_etale_atlasRelation B S hS X hs he⟩)
        (ObjectProperty.homMk (CostructuredArrow.homMk g hg))
    refine Eq.trans (Scheme.IdealSheafData.pullback_subobject_mk_subschemeι _ _) ?_
    refine Eq.trans ?_ (Scheme.IdealSheafData.pullback_subobject_mk_subschemeι _ _).symm
    rw [key _ (yoneda_map_atlasRelationSource_comp B S hS hs).symm,
      key (atlasRelationSource B S hS hs) rfl]
  · intro A hA m
    rw [comap_idealSheafDataOfChart B S hS X I hI m]
    exact ker_appTop_subschemeι_idealSheafDataOfChart B S hS X I hI A hA

end Chart

end Space

end AlgebraicGeometry

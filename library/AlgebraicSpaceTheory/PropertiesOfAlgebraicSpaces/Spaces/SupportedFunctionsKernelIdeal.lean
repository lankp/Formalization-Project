/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SupportedFunctionsKernelIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpaceRationalFunctionChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseOpenChartSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedQuotientNoSupportedSections
public import Preliminaries.ModulesOnSites.LocallyBijective
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# Supported functions and the kernel ideal of a morphism

Let `W` be an algebraic space over a scheme `S` contained in a big fppf site `B`, let `T` be a
closed set of points of `W` and let `n : W' ⟶ W` be a morphism of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.eq_zero_of_sectionSupportedIn_of_range_subset_compl`: a regular function
  on an étale scheme chart `U` of `W` supported on `T` is killed by pullback along any morphism `p`
  of the site into `U` no point of whose source lies over `T`; the morphism is not required to be
  étale over `W`.
* `AlgebraicGeometry.Space.sectionSupportedIn_gamma_map_of_comp_eq`: the pullback of such a function
  along a chart of `W'` lying over `U` is supported on `|n|^{-1}T`.
* `AlgebraicGeometry.Space.supportedSectionsSubmodule_le_kernelIdealSheaf`: the conclusion,
  chartwise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `m : b ⟶ c` be an open immersion and `p : a ⟶ c` a morphism of the big fppf site. If the
points of the image of `p` lie in the image of `m`, then `p` factors through `m`. -/
theorem exists_comp_eq_of_range_pointsMap_subset {a b c : BigFppfOver B S hS} (m : b ⟶ c)
    (hm : IsOpenImmersion B S hS (yoneda.map m)) (p : a ⟶ c)
    (hp : Set.range (pointsMap B S hS _ (yoneda.map p)) ⊆
      Set.range (pointsMap B S hS _ (yoneda.map m))) :
    ∃ p' : a ⟶ b, p' ≫ m = p := by
  have _ : Mono (yoneda.map m) := mono_of_presheaf_isOpenImmersion hm
  obtain ⟨h, hh⟩ := (factorsThrough_openSubspace_iff_points B S hS
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _)
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS a) _
    (isOpenSubspace_range_of_isOpenImmersion _ _ hm) (yoneda.map p)).2
    (by rwa [range_pointsMap_ι_range B S hS _])
  let e := rangeIsoOfIsOpenImmersion _ (yoneda.map m) hm
  have hei := e.inv_comp_eq.2 (Subfunctor.toRange_ι (yoneda.map m)).symm
  refine ⟨yoneda.preimage (h ≫ e.inv), yoneda.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage, Category.assoc, hei, hh]

/-- Let `s` be a regular function on an étale chart `U` of `W` supported on the closed set `T`, and
let `p : a ⟶ U` be a morphism of the site, not necessarily étale over `W`, such that no point of `a`
maps into `T`. Then the pullback of `s` along `p` is zero. -/
theorem eq_zero_of_sectionSupportedIn_of_range_subset_compl
    (W : AlgebraicSpaces B S hS) (T : Set (points B S hS W.1)) (hT : IsClosed T)
    (U : SmallEtale B S hS W.1)
    (s : ToType ((SheafOfModules.unit (structureRingSheaf B S hS W)).val.obj (op U)))
    (hs : SectionSupportedIn B S hS W.1 W.2 T
      (SheafOfModules.unit (structureRingSheaf B S hS W)) U s)
    {a : BigFppfOver B S hS} (p : a ⟶ (SmallEtale.toOver B S hS W.1).obj U)
    (hp : Set.range (pointsMap B S hS (yoneda.obj a) (yoneda.map p ≫ U.1.hom)) ⊆ Tᶜ) :
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map p).op).hom s = 0 := by
  have hopen := hT.isOpen_compl.preimage ((pointTopologyFamily B S hS).continuous
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _) W.2 U.1.hom)
  obtain ⟨V, hV, hmem⟩ := (isOpen_yoneda_iff_isSchemeOpen B S hS _ _).1 hopen
  let O : ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS W.1).obj U)).Opens :=
    ⟨V, hV⟩
  let U₀ := openChart B S hS W.1 U O
  let i : U₀ ⟶ U := openChartInclusion B S hS W.1 U O
  have hioi : IsOpenImmersion B S hS (yoneda.map ((SmallEtale.toOver B S hS W.1).map i)) :=
    isOpenImmersion_yoneda_map_openSubHom _ O
  have hirange : Set.range (pointsMap B S hS _
      (yoneda.map ((SmallEtale.toOver B S hS W.1).map i))) = pointsMap B S hS _ U.1.hom ⁻¹' Tᶜ :=
    (range_pointsMap_yoneda_map_openSubHom _ O).trans
      (Set.ext fun x ↦ by induction x using Quot.ind with | mk q => exact (hmem q).symm)
  have himage : ImageInOpen B S hS W.1
      (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS W.1).obj U)) U.1.hom ⁻¹' Tᶜ) i :=
    fun y ↦ hirange ▸ Set.mem_range_self y
  have hzero : (SheafOfModules.unit (structureRingSheaf B S hS W)).val.map i.op s = 0 :=
    restrict_eq_zero_of_sectionSupportedIn_of_imageInOpen B S hS W T _ U s hs U₀ i himage
  have hle : Set.range (pointsMap B S hS (yoneda.obj a) (yoneda.map p)) ⊆
      Set.range (pointsMap B S hS _ (yoneda.map ((SmallEtale.toOver B S hS W.1).map i))) := by
    rw [hirange]
    rintro y ⟨z, rfl⟩
    have h1 : pointsMap B S hS (yoneda.obj a) (yoneda.map p ≫ U.1.hom) z ∈ Tᶜ := hp ⟨z, rfl⟩
    rwa [pointsMap_comp] at h1
  obtain ⟨p', hfac⟩ := exists_comp_eq_of_range_pointsMap_subset B S hS _ hioi p hle
  rw [← hfac]
  exact ker_le_ker_comp B S hS p' ((SmallEtale.toOver B S hS W.1).map i) hzero

private theorem gamma_map_comp_apply {T₁ T₂ T₃ : BigFppfOver B S hS} (m : T₁ ⟶ T₂) (n : T₂ ⟶ T₃)
    (x : ToType (Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj T₃)))) :
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (m ≫ n)).op).hom x =
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op).hom
        ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map n).op).hom x) := by
  rw [Functor.map_comp, op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply]

/-- Let `n : W' ⟶ W` be a morphism of algebraic spaces, `s` a regular function on an étale chart `U`
of `W` supported on the closed set `T`, and `k : V ⟶ U` a morphism from an étale chart `V` of `W'`
lying over `n`. Then the pullback of `s` along `k` is supported on `|n|⁻¹ T`. -/
theorem sectionSupportedIn_gamma_map_of_comp_eq
    {W' W : AlgebraicSpaces B S hS} (n : W' ⟶ W)
    (T : Set (points B S hS W.1)) (hT : IsClosed T)
    (U : SmallEtale B S hS W.1)
    (s : ToType ((SheafOfModules.unit (structureRingSheaf B S hS W)).val.obj (op U)))
    (hs : SectionSupportedIn B S hS W.1 W.2 T
      (SheafOfModules.unit (structureRingSheaf B S hS W)) U s)
    (V : SmallEtale B S hS W'.1)
    (k : (SmallEtale.toOver B S hS W'.1).obj V ⟶ (SmallEtale.toOver B S hS W.1).obj U)
    (hk : yoneda.map k ≫ U.1.hom = V.1.hom ≫ n.hom) :
    SectionSupportedIn B S hS W'.1 W'.2 (pointsMap B S hS W'.1 n.hom ⁻¹' T)
      (SheafOfModules.unit (structureRingSheaf B S hS W')) V
      ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom s) := by
  refine sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen B S hS W' _
    (hT.preimage ((pointTopologyFamily B S hS).continuous W'.2 W.2 n.hom)) _ V _
    fun V₀ i hi ↦ ?_
  have h0 : (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS W'.1).map i ≫ k)).op).hom s = 0 := by
    refine eq_zero_of_sectionSupportedIn_of_range_subset_compl B S hS W T hT U s hs _ ?_
    rintro y ⟨z, rfl⟩
    have hcomp : yoneda.map ((SmallEtale.toOver B S hS W'.1).map i ≫ k) ≫ U.1.hom =
        yoneda.map ((SmallEtale.toOver B S hS W'.1).map i) ≫ V.1.hom ≫ n.hom := by
      rw [Functor.map_comp, Category.assoc, hk]
    have hz := hi z
    rw [Set.mem_preimage] at hz
    have hz' : pointsMap B S hS W'.1 n.hom
        (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS W'.1).obj V)) V.1.hom
          (pointsMap B S hS _ (yoneda.map ((SmallEtale.toOver B S hS W'.1).map i)) z)) ∉ T :=
      fun hmem ↦ hz (Set.mem_preimage.2 hmem)
    rw [hcomp, pointsMap_comp, Function.comp_apply, pointsMap_comp, Function.comp_apply]
    exact hz'
  exact (gamma_map_comp_apply B S hS ((SmallEtale.toOver B S hS W'.1).map i) k s).symm.trans h0

/-- Let `n : W' ⟶ W` be a morphism of algebraic spaces and `T` a closed set of points of `W`. If
`𝒪_{W'}` has no nonzero local section supported on `|n|⁻¹ T`, then on every étale chart of `W` the
sections of `𝒪_W` supported on `T` lie in the kernel ideal sheaf of `n`. -/
theorem supportedSectionsSubmodule_le_kernelIdealSheaf
    {W' W : AlgebraicSpaces B S hS} (n : W' ⟶ W)
    (T : Set (points B S hS W.1)) (hT : IsClosed T)
    (hW' : HasNoSectionsSupportedIn B S hS W' (pointsMap B S hS W'.1 n.hom ⁻¹' T)
      (SheafOfModules.unit (structureRingSheaf B S hS W')))
    (U : (SmallEtale B S hS W.1)ᵒᵖ) :
    (supportedSectionsSubmodule B S hS W.1 W.2 T
        (SheafOfModules.unit (structureRingSheaf B S hS W))).toSubmodule.obj U ≤
      (kernelIdealSheaf B S hS n).toSubmodule.obj U := by
  intro s hs
  refine (mem_ker_structureSharp_iff B S hS n U.unop s).2 fun j ↦ ?_
  have hsupp := (mem_supportedSectionsSubmodule_iff B S hS W.1 W.2 T
    (SheafOfModules.unit (structureRingSheaf B S hS W)) U.unop s).1 hs
  exact hW' j.right.unop _ (sectionSupportedIn_gamma_map_of_comp_eq B S hS n T hT U.unop s hsupp
    j.right.unop (chartBaseChangeMap B S hS n U.unop j)
    (chartDiagramOfIndex B S hS n U.unop j).comm.symm)

end AlgebraicGeometry.Space

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CompactGeneration/UnitLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupportEtaleLocalHigher
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicQuasicoherent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleHomDescentSingleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.TerminalChart
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.MoreOnAlgebra.MilnorPatching.Relative
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.SheavesOfModules.PresheafUnitStalk
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Globalization
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange

/-!
# The intersection of an elementary distinguished square as a unit locus

Let `(U ⊆ W, f : V ⟶ W)` be an elementary distinguished square of algebraic spaces with `V`
affine, `U` quasi-compact and `W` quasi-separated.  The open subspace `U ×_W V` of `V` is a finite
union of loci `D(a)`, where a global function `a` on `V` is a unit.

## Main results

* `AlgebraicGeometry.Space.exists_list_globalRing_unitLocus`

## References

* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The ring of global functions on an algebraic space: compatible families of sections of the
structure sheaf of its small étale site. -/
local notation "globalRing" hX:max =>
  DCAG.Cohomology.SiteModules.GlobalSectionRing
    (DCAG.SheafOfModules.Tensor.ringSheaf
      (AlgebraicGeometry.RingedSite.O (smallEtaleRingedSite _ _ _ _ hX)))

/-- The global function on an algebraic space with a terminal étale chart `T` that a regular
function on `T` gives. -/
def globalRingOfTerminal {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {T : SmallEtale B S hS F} (hT : IsTerminal T) (x : chartRing B S hS F hF T) :
    globalRing hF :=
  ⟨fun j ↦ chartRestrict (hF := hF) (hT.from (j.unop : SmallEtale B S hS F)) x,
    fun {j j'} g ↦ by
    have h : (g.unop : (j'.unop : SmallEtale B S hS F) ⟶ j.unop) ≫
        hT.from (j.unop : SmallEtale B S hS F) = hT.from (j'.unop : SmallEtale B S hS F) :=
      hT.hom_ext _ _
    change chartRestrict (hF := hF) (g.unop : (j'.unop : SmallEtale B S hS F) ⟶ j.unop)
      (chartRestrict (hF := hF) (hT.from (j.unop : SmallEtale B S hS F)) x) =
      chartRestrict (hF := hF) (hT.from (j'.unop : SmallEtale B S hS F)) x
    rw [← h]
    exact (RingHom.congr_fun (chartRestrict_comp (hF := hF)
      (hT.from (j.unop : SmallEtale B S hS F))
      (g.unop : (j'.unop : SmallEtale B S hS F) ⟶ j.unop)) x).symm⟩

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The sieve on an étale chart `U'` of `U ×_W V` of the charts over `U'` on which one of the global
functions of a list on `V` is a unit. -/
def unitLocusSieve (l : List (globalRing hsq.isAlgebraicSpace))
    (U' : SmallEtale B S hS (edsInter B S hS hsq).1) : Sieve U' where
  arrows Y _ := ∃ a ∈ l, IsUnit (a.1 (op ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
    (isEtale_edsSnd B S hS hsq)).obj Y)))
  downward_closed := by
    rintro Y Z - ⟨a, ha, hu⟩ g
    refine ⟨a, ha, ?_⟩
    have h := a.2 ((smallEtalePostcomp B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).map
      g).op
    exact h ▸ hu.map (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS V
      hsq.isAlgebraicSpace).O)).obj.map ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)).map g).op).hom


/-- Let `O` be a quasi-compact open subspace of an affine algebraic space `F`.  There is a finite
list of global functions on `F` such that a point of an étale chart lies over `O` if and only if one
of them does not vanish there. -/
private theorem exists_list_globalRing_mem_range_iff {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hFa : IsAffineSpace B S hS F) (O : Subfunctor F)
    (hO : IsOpenSubspace B S hS O) (hOqc : IsQuasiCompact B S hS O.ι) :
    ∃ l : List (globalRing hF), ∀ (U : SmallEtale B S hS F) (x : chartScheme U),
      chartPointsMap U x ∈ Set.range (pointsMap B S hS O.toFunctor O.ι) ↔
        ∃ a ∈ l, x ∈ (chartScheme U).basicOpen (a.1 (op U)) := by
  classical
  let T := (Set.range (pointsMap B S hS O.toFunctor O.ι))ᶜ
  have hT : IsClosed T :=
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS O.ι hO.2).isClosed_compl
  obtain ⟨T₀, hT₀, ⟨i⟩⟩ := hFa
  let W₀ := chartOfIso B S hS T₀ i
  have hW₀ : IsTerminal W₀ := isTerminalChartOfIso T₀ i
  obtain ⟨I, ⟨gens, hgens⟩, hI⟩ := exists_fg_ideal_zeroLocus_eq_preimage_chartPointsMap hF hT
    hO (compl_compl _).symm hOqc W₀ hT₀
  refine ⟨(Finset.toList (α := chartRing B S hS F hF W₀) gens).map
    (globalRingOfTerminal B S hS hF hW₀), fun U x ↦ ?_⟩
  simp only [List.mem_map, exists_exists_and_eq_and]
  rw [chartPointsMap_comp (g := hW₀.from U) (x := x), ← Set.notMem_compl_iff]
  change ¬ (_ ∈ chartPointsMap W₀ ⁻¹' T) ↔ _
  rw [hI, ← hgens, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
  push Not
  refine exists_congr fun f ↦ and_congr Finset.mem_toList.symm ?_
  change _ ↔ x ∈ (chartScheme U).basicOpen (((BigFppfOver.toScheme B S hS).map
    ((SmallEtale.toOver B S hS F).map (hW₀.from U))).appTop f)
  exact SetLike.ext_iff.1 (Scheme.preimage_basicOpen _ f) x

/-- An étale chart of `V` whose points lie over `U` is an étale chart of `U ×_W V`. -/
private theorem exists_smallEtalePostcomp_edsSnd_iso (U : SmallEtale B S hS V)
    (hpts : ∀ x, chartPointsMap U x ∈ Set.range (pointsMap B S hS (Uo.preimage fV).toFunctor
      (Uo.preimage fV).ι)) :
    ∃ U' : SmallEtale B S hS (edsInter B S hS hsq).1,
      Nonempty ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)).obj U' ≅ U) := by
  have hValg := hsq.isAlgebraicSpace
  obtain ⟨g, hg⟩ := (factorsThrough_openSubspace_iff_points B S hS hValg
    (isAlgebraicSpace_yoneda B S hS _) (Uo.preimage fV)
    (isOpenSubspace_preimage B S hS fV Uo W.2 hValg hsq.isOpenSubspace) U.1.hom).2 (by
      rintro _ ⟨y, rfl⟩
      have := hpts (schemePointsHomeomorph B S hS _ y)
      simpa [chartPointsMap] using this)
  let ψ : yoneda.obj U.1.left ⟶ (edsInter B S hS hsq).1 :=
    pullback.lift (f := (edsOpenHom B S hS hsq).hom) (g := (edsEtaleHom B S hS hsq).hom)
      (g ≫ Uo.fromPreimage fV) U.1.hom (by
        change (g ≫ Uo.fromPreimage fV) ≫ Uo.ι = U.1.hom ≫ fV
        rw [Category.assoc, Subfunctor.fromPreimage_ι, ← Category.assoc, hg])
  have hψ : ψ ≫ (edsSnd B S hS hsq).hom = U.1.hom := pullback.lift_snd _ _ _
  let U' : SmallEtale B S hS (edsInter B S hS hsq).1 :=
    ⟨CostructuredArrow.mk ψ, isEtaleChart_of_comp_etale B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq) ψ (by rw [hψ]; exact U.2)⟩
  exact ⟨U', ⟨ObjectProperty.isoMk _ (CostructuredArrow.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ U.1.hom = ψ ≫ (edsSnd B S hS hsq).hom
    rw [hψ, Category.id_comp]))⟩⟩

/-- The points of an étale chart of `U ×_W V`, as a chart of `V`, lie over `U`. -/
private theorem chartPointsMap_smallEtalePostcomp_edsSnd_mem_range
    (U' : SmallEtale B S hS (edsInter B S hS hsq).1) (x) :
    chartPointsMap ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).obj U') x ∈
        Set.range (pointsMap B S hS (Uo.preimage fV).toFunctor (Uo.preimage fV).ι) := by
  have hValg := hsq.isAlgebraicSpace
  let r : (edsInter B S hS hsq).1 ⟶ (Uo.preimage fV).toFunctor :=
    (Subfunctor.isPullback_preimage fV Uo).lift (pullback.fst _ _) (pullback.snd _ _)
      pullback.condition
  have hr : r ≫ (Uo.preimage fV).ι = pullback.snd _ _ := IsPullback.lift_snd _ _ _ _
  refine (factorsThrough_openSubspace_iff_points B S hS hValg
    (isAlgebraicSpace_yoneda B S hS _) (Uo.preimage fV)
    (isOpenSubspace_preimage B S hS fV Uo W.2 hValg hsq.isOpenSubspace) _).1
    ⟨U'.1.hom ≫ r, ?_⟩ ⟨_, rfl⟩
  exact (Category.assoc _ _ _).trans (congrArg (U'.1.hom ≫ ·) hr)

/-- A global function on `V` is a unit on the part of an étale chart of `U ×_W V` where it does not
vanish. -/
private theorem isUnit_openChart_basicOpen (a : globalRing hsq.isAlgebraicSpace)
    (U' : SmallEtale B S hS (edsInter B S hS hsq).1) :
    IsUnit (a.1 (op ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).obj (openChart B S hS _ U' ((chartScheme U').basicOpen
        (a.1 (op ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
          (isEtale_edsSnd B S hS hsq)).obj U')))))))) := by
  let P := smallEtalePostcomp B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)
  let Ω := (chartScheme U').basicOpen (a.1 (op (P.obj U')))
  have hu : IsUnit (((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS _).map
      (openChartInclusion B S hS _ U' Ω))).appTop (a.1 (op (P.obj U')))) := by
    refine Scheme.isUnit_of_basicOpen_eq_top (X := Ω.toScheme) _ ?_
    rw [toScheme_map_toOver_map_openChartInclusion B S hS _ U' Ω]
    exact basicOpen_appTop_ι_basicOpen _ _
  exact a.2 (P.map (openChartInclusion B S hS _ U' Ω)).op ▸ hu

/-- Let `(U ⊆ W, f : V ⟶ W)` be an elementary distinguished square with `V` affine, `U`
quasi-compact and `W` quasi-separated.  There is a finite list of global functions on `V` such that
an étale chart of `V` on which one of them is a unit lies over `U ×_W V`, and each étale chart of
`U ×_W V` is covered by the charts over it on which one of them is a unit. -/
theorem exists_list_globalRing_unitLocus (hV : IsAffineSpace B S hS V)
    (hU : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hW : IsAbsolutelyQuasiSeparated B S hS W.1) :
    ∃ l : List (globalRing hsq.isAlgebraicSpace),
      (∀ U : SmallEtale B S hS V, (∃ a ∈ l, IsUnit (a.1 (op U))) →
        ∃ U' : SmallEtale B S hS (edsInter B S hS hsq).1,
          Nonempty ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
            (isEtale_edsSnd B S hS hsq)).obj U' ≅ U)) ∧
      ∀ U' : SmallEtale B S hS (edsInter B S hS hsq).1,
        unitLocusSieve B S hS hsq l U' ∈
          SmallEtale.topology B S hS (edsInter B S hS hsq).1 U' := by
  have hValg := hsq.isAlgebraicSpace
  obtain ⟨l, key⟩ := exists_list_globalRing_mem_range_iff B S hS hValg hV (Uo.preimage fV)
    (isOpenSubspace_preimage B S hS fV Uo W.2 hValg hsq.isOpenSubspace)
    (isQuasiCompact_of_isPullback B S hS (Subfunctor.isPullback_preimage fV Uo)
      (isQuasiCompact_of_isQuasiCompactSpace B S hS W.2 hW hU Uo.ι))
  refine ⟨l, ?_, fun U' ↦ ?_⟩
  · rintro U ⟨a, ha, hu⟩
    refine exists_smallEtalePostcomp_edsSnd_iso B S hS hsq U fun x ↦ (key U x).2 ⟨a, ha, ?_⟩
    rw [(chartScheme U).basicOpen_of_isUnit hu]
    trivial
  · let U := (smallEtalePostcomp B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).obj U'
    let Ω : {a // a ∈ l} → (chartScheme U').Opens := fun a ↦
      (chartScheme U').basicOpen (a.1.1 (op U))
    have hΩ : ⨆ a, Ω a = ⊤ := by
      refine top_unique fun x _ ↦ ?_
      obtain ⟨a, ha, hx⟩ :=
        (key U x).1 (chartPointsMap_smallEtalePostcomp_edsSnd_mem_range B S hS hsq U' x)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨a, ha⟩, hx⟩
    refine GrothendieckTopology.superset_covering _ ?_
      (ofArrows_openChartInclusion_mem_topology B S hS _ U' Ω hΩ)
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun a ↦ ⟨a.1, a.2, isUnit_openChart_basicOpen B S hS hsq a.1 U'⟩

end Square

end AlgebraicGeometry.Space

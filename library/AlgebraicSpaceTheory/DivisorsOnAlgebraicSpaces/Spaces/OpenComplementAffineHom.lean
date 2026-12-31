/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenComplementAffineHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspacePoints
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.Descent.AffineOpenEtaleLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent

/-!
# The complement of a locally principal closed subspace

Let `Z` be a locally principal closed subspace of an algebraic space `X`. The inclusion of `X ∖ Z`
into `X` is an affine morphism.

## Main definitions

* `AlgebraicGeometry.Space.chartComplement`: the open subscheme of a chart on which `X ∖ Z` lies.

## Main results

* `AlgebraicGeometry.Space.isAffineOpen_chartComplement`: on an affine étale chart it is an affine
  open.
* `AlgebraicGeometry.Space.isAffineHom_ι_openComplement`: the statement above.

## References

* [Stacks Project, Tag 083D](https://stacks.math.columbia.edu/tag/083D)
* [Stacks Project, Tag 083B](https://stacks.math.columbia.edu/tag/083B)
* [Stacks Project, Tag 07ZT](https://stacks.math.columbia.edu/tag/07ZT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1)

/-! ### The point set of a closed subspace on a chart -/

/-- The image of `Z ×_X A` in a chart `A` is closed. -/
theorem isClosed_range_rep_snd {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ X.1) :
    IsClosed (Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd q))) := by
  have : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd q)) := Z.2.2.property_snd q
  exact (_root_.AlgebraicGeometry.IsClosedImmersion.iff_isPreimmersion.mp ‹_›).2

/-- The complement in a chart `A` of the image of `Z ×_X A`, an open subscheme. -/
def chartComplement {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ X.1) :
    ((BigFppfOver.toScheme B S hS).obj A).Opens :=
  ⟨(Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd q)))ᶜ,
    (isClosed_range_rep_snd B S hS X Z q).isOpen_compl⟩

/-- The set underlying `chartComplement` is the complement of the image of `Z ×_X A`. -/
@[simp]
theorem coe_chartComplement {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ X.1) :
    (chartComplement B S hS X Z q : Set ((BigFppfOver.toScheme B S hS).obj A)) =
      (Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd q)))ᶜ :=
  rfl

/-- For a morphism `V ⟶ U` of étale charts, the preimage of the image of `Z ×_X U` is the image of
`Z ×_X V`. -/
theorem preimage_range_rep_snd {U V : SmallEtale B S hS X.1} (g : V ⟶ U) :
    (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map g) ⁻¹'
        Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd U.1.hom)) =
      Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd V.1.hom)) := by
  have hw : yoneda.map ((SmallEtale.toOver B S hS X.1).map g) ≫ U.1.hom = V.1.hom :=
    CostructuredArrow.w g.hom
  refine Set.ext fun z ↦ ?_
  obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS V.1.left z
  have hnat : (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map g)
        (pointsToScheme B S hS V.1.left w) =
      pointsToScheme B S hS U.1.left (pointsMap B S hS (yoneda.obj V.1.left)
        (yoneda.map ((SmallEtale.toOver B S hS X.1).map g)) w) :=
    (pointsToScheme_pointsMap_yoneda B S hS _ w).symm
  rw [Set.mem_preimage, hnat,
    ← mem_range_pointsMap_ι_iff B S hS X Z U.1.hom _,
    ← mem_range_pointsMap_ι_iff B S hS X Z V.1.hom w,
    ← pointsMap_comp_apply, hw]

/-! ### The complement is an affine open of an affine chart -/

/-- For a locally principal closed subspace, every point of an étale chart is in the image of an
affine chart over it on which `chartComplement` is the basic open of a function. -/
private theorem exists_affine_chart_preimage_chartComplement_eq_basicOpen
    (hZ : IsLocallyPrincipal B S hS X Z) (U : SmallEtale B S hS X.1)
    (x : (BigFppfOver.toScheme B S hS).obj U.1.left) :
    ∃ (W : SmallEtale B S hS X.1) (g : W ⟶ U),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left) ∧
      x ∈ Set.range ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map g)) ∧
      ∃ a : Γ((BigFppfOver.toScheme B S hS).obj W.1.left, ⊤),
        (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map g) ⁻¹ᵁ
            chartComplement B S hS X Z U.1.hom =
          ((BigFppfOver.toScheme B S hS).obj W.1.left).basicOpen a := by
  obtain ⟨W, g, hW, ⟨x', hx'⟩, a, ha⟩ :=
    exists_affine_chart_mem_range_pointsMap_iff B S hS X Z hZ U x
  have hzl : Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd W.1.hom)) =
      ((BigFppfOver.toScheme B S hS).obj W.1.left).zeroLocus {a} := by
    refine Set.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS W.1.left z
    rw [← mem_range_pointsMap_ι_iff B S hS X Z W.1.hom w]
    exact ha w
  have hset : (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map g) ⁻¹'
      (Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd U.1.hom)))ᶜ =
      (((BigFppfOver.toScheme B S hS).obj W.1.left).basicOpen a :
        Set ((BigFppfOver.toScheme B S hS).obj W.1.left)) := by
    rw [Set.preimage_compl, preimage_range_rep_snd B S hS X Z g, hzl,
      Scheme.zeroLocus_singleton, compl_compl]
  exact ⟨W, g, hW, ⟨x', hx'⟩, a, TopologicalSpace.Opens.ext hset⟩

/-- For a locally principal closed subspace, `chartComplement` is an affine open of every affine
étale chart. -/
theorem isAffineOpen_chartComplement (hZ : IsLocallyPrincipal B S hS X Z)
    {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ X.1) (hq : IsEtale B S hS q)
    (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A)) :
    IsAffineOpen (chartComplement B S hS X Z q) := by
  let U : SmallEtale B S hS X.1 :=
    ⟨CostructuredArrow.mk q, (isEtale_iff_presheaf_of_yoneda B S hS q).mp hq⟩
  choose W g hW hmem a ha using
    exists_affine_chart_preimage_chartComplement_eq_basicOpen B S hS X Z hZ U
  have het (x) : Etale ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS X.1).map (g x))) := etale_toScheme_toOver_map B S hS X.1 (g x)
  obtain ⟨s, hs⟩ :=
    (isCompact_univ (X := (BigFppfOver.toScheme B S hS).obj A)).elim_finite_subcover
      (fun x ↦ Set.range ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map (g x))))
      (fun x ↦ ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map (g x))).isOpenMap.isOpen_range)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  refine DCAG.Descent.isAffineOpen_of_finite_etale_cover_preimage_eq_basicOpen hA
    (ι := {x : (BigFppfOver.toScheme B S hS).obj A // x ∈ s})
    (fun i ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map (g i.1)))
    (fun i ↦ hW i.1) (fun i ↦ het i.1) ?_ (fun i ↦ a i.1) (fun i ↦ ha i.1)
  exact Set.eq_univ_of_univ_subset (hs.trans
    (Set.iUnion₂_subset fun x hx ↦ Set.subset_iUnion_of_subset ⟨x, hx⟩ le_rfl))

/-! ### The inclusion of the complement -/

/-- The inverse image of the open complement of a locally principal closed subspace on an affine
étale chart is an affine scheme. -/
private theorem exists_isAffine_range_eq_preimage_openComplement
    (hZ : IsLocallyPrincipal B S hS X Z) {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ X.1)
    (hq : IsEtale B S hS q) (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A)) :
    ∃ (b : BigFppfOver B S hS) (i : b ⟶ A), IsAffine ((BigFppfOver.toScheme B S hS).obj b) ∧
      Mono i ∧ Subfunctor.range (yoneda.map i) = (openComplement B S hS Z.1).preimage q := by
  obtain ⟨b, i, hi, hrange, huniv⟩ :=
    exists_restrict_bigFppfOver A (chartComplement B S hS X Z q)
  have : IsAffine (chartComplement B S hS X Z q).toScheme :=
    isAffineOpen_chartComplement B S hS X Z hZ q hq hA
  refine ⟨b, i, .of_isIso (IsOpenImmersion.isoOfRangeEq ((BigFppfOver.toScheme B S hS).map i)
      (chartComplement B S hS X Z q).ι (hrange.trans (Scheme.Opens.range_ι _).symm)).hom,
    (BigFppfOver.toScheme B S hS).mono_of_mono_map
      (inferInstanceAs (Mono ((BigFppfOver.toScheme B S hS).map i))), ?_⟩
  rw [openComplement_eq_openSubspaceOfPoints_compl]
  refine range_yoneda_map_eq_preimage_openSubspaceOfPoints B S hS _ q i
    (chartComplement B S hS X Z q : Set _) hrange (fun {_} h hh ↦ huniv h hh) fun p ↦ ?_
  rw [Set.mem_compl_iff, coe_chartComplement, Set.mem_compl_iff,
    ← pointsToScheme_class B S hS _ p,
    mem_range_pointsMap_ι_iff B S hS X Z q (p.class B S hS (yoneda.obj _))]

/-- The inclusion of the open complement of a locally principal closed subspace is an affine
morphism. -/
@[stacks 083D]
theorem isAffineHom_ι_openComplement (hZ : IsLocallyPrincipal B S hS X Z) :
    IsAffineHom B S hS (openComplement B S hS Z.1).ι := by
  refine ((isAffineHom_tfae_of_isAlgebraicSpace B S hS (openComplement B S hS Z.1).ι
    (isOpenSubspace_openComplement B S hS X.2 Z.1 Z.2).1 X.2).out 3 2).mp fun V g hg ↦ ?_
  obtain ⟨b, i, hb, _, hrange⟩ :=
    exists_isAffine_range_eq_preimage_openComplement B S hS X Z hZ g hg V.property
  have hnat {T : BigFppfOver B S hS} (t : T ⟶ (BigAffineFppf.inclusion B S hS).obj V) :
      X.1.map t.op (yonedaEquiv g) = g.app (op T) t := by
    rw [yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  have hmem : X.1.map i.op (yonedaEquiv g) ∈ (openComplement B S hS Z.1).obj (op b) := by
    have h1 : i ∈ (Subfunctor.range (yoneda.map i)).obj (op b) := ⟨𝟙 b, by simp⟩
    rw [hrange] at h1
    rwa [hnat]
  refine ⟨⟨b, hb⟩,
    yonedaEquiv.symm (⟨_, hmem⟩ : (openComplement B S hS Z.1).toFunctor.obj (op b)), i, ?_⟩
  simpa using Subfunctor.isPullback_yoneda_of_forall_exists
    (openComplement B S hS Z.1) i (yonedaEquiv g) (⟨_, hmem⟩) rfl
    (fun T t ht ↦ (by rw [hrange]; rwa [hnat] at ht :
      t ∈ (Subfunctor.range (yoneda.map i)).obj (op T)))

end AlgebraicGeometry.Space

end

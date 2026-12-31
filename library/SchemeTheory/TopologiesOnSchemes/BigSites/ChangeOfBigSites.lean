/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/ChangeOfBigSites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Topology.LocallyConstant.Algebra
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.Topologies.StandardCoverings
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.TopologiesOnSchemes.BigSites.Basic
public import SchemeTheory.TopologiesOnSchemes.BigSites.CoveringRefinesSieve
public import SchemeTheory.TopologiesOnSchemes.BigSites.LeftKanExtensionExactness
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.SiteRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.BigSite
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.Sites

/-!
# Enlarging a big site of schemes

A big site contained in a larger one of the same topology, and its localization at a scheme, have a
full and faithful inclusion that is continuous, cocontinuous and preserves finite limits.

## Main definitions

* `AlgebraicGeometry.IsContained`: a big site is contained in another one.
* `AlgebraicGeometry.inclusion`, `AlgebraicGeometry.inclusionOver`: the inclusion, and the one of
  the localizations at a scheme.

## Main results

* `AlgebraicGeometry.inclusion_isCocontinuous`, `AlgebraicGeometry.inclusion_preservesFiniteLimits`.
* `AlgebraicGeometry.inclusionOver_isCocontinuous`,
  `AlgebraicGeometry.inclusionOver_isMorphismOfSites`,
  `AlgebraicGeometry.inclusionOver_preservesFiniteLimits`.

## References

* [Stacks Project, Tag 022K](https://stacks.math.columbia.edu/tag/022K)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The full inclusion of the underlying category of a big site into that of a big site with a
larger cutoff. -/
abbrev inclusion {τ : CoveringTopology} {B B' : BigSite.{u} τ}
    (h : schemeSizeBelow (cutoff τ B) ≤
      schemeSizeBelow (cutoff τ B')) : siteCategory B ⥤ siteCategory B' :=
  ObjectProperty.ιOfLE (P := schemeSizeBelow (cutoff τ B))
    (P' := schemeSizeBelow (cutoff τ B'))
    h

/-- A big site is contained in another of the same topology when its cutoff is no larger and
every one of its distinguished covering families is one of the larger site's. -/
def IsContained {τ : CoveringTopology} (B B' : BigSite.{u} τ) : Prop :=
  ∃ h : schemeSizeBelow (cutoff τ B) ≤
      schemeSizeBelow (cutoff τ B'),
    ∀ E : Covering (siteCategory B), isCovering τ B E →
      isCovering τ B' ⟨(inclusion h).obj E.1, E.2.map (inclusion h)⟩

private theorem inclusion_cocontinuous_of_refinement {τ : CoveringTopology}
    {B B' : BigSite.{u} τ}
    (hSize : schemeSizeBelow (cutoff τ B) ≤
      schemeSizeBelow (cutoff τ B')) {X : siteCategory B}
    {R : Sieve ((inclusion hSize).obj X)}
    {E : PreZeroHypercover ((inclusion hSize).obj X)}
    (hER : E.presieve₀ ≤ R) {V : PreZeroHypercover X}
    (hV : isCovering τ B ⟨X, V⟩)
    (hRef : Nonempty ((V.map (schemeBelowInclusion (cutoff τ B))).Hom
      (E.map (schemeBelowInclusion (cutoff τ B'))))) :
    R.functorPullback (inclusion hSize) ∈ siteTopology τ B X := by
  classical
  let F := inclusion hSize
  refine (siteTopology τ B).superset_covering ?_ (generate_mem_siteTopology τ B V hV)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  obtain ⟨φ⟩ := hRef
  let j : E.I₀ := φ.s₀ i
  let e' := schemeBelowInclusion (cutoff τ B')
  have : e'.Full := by
    dsimp [e', schemeBelowInclusion]
    infer_instance
  have : e'.Faithful := by
    dsimp [e', schemeBelowInclusion]
    infer_instance
  let eComp : F ⋙ e' ≅ schemeBelowInclusion (cutoff τ B) :=
    ObjectProperty.ιOfLECompιIso hSize
  let g : F.obj (V.X i) ⟶ E.X j :=
    e'.preimage (eComp.hom.app (V.X i) ≫ φ.h₀ i)
  have hg : e'.map g = eComp.hom.app (V.X i) ≫ φ.h₀ i := e'.map_preimage _
  have hfactor : g ≫ E.f j = F.map (V.f i) :=
    e'.map_injective (by
      rw [Functor.map_comp, hg]
      exact (Category.assoc _ _ _).trans ((Category.id_comp _).trans (φ.w₀ i)))
  change R.arrows (F.map (V.f i))
  rw [← hfactor]
  exact R.downward_closed (hER _ _ ⟨j⟩) g

private theorem inclusion_coverPreserving {τ : CoveringTopology}
    {B B' : BigSite.{u} τ}
    (hSize : schemeSizeBelow (cutoff τ B) ≤
      schemeSizeBelow (cutoff τ B'))
    (hCover : ∀ E : Covering (siteCategory B), isCovering τ B E →
      isCovering τ B' ⟨(inclusion hSize).obj E.1, E.2.map (inclusion hSize)⟩) :
    CoverPreserving (siteTopology τ B) (siteTopology τ B') (inclusion hSize) := by
  classical
  let F := inclusion hSize
  constructor
  intro X R hR
  obtain ⟨E, hE, hER⟩ := exists_isCovering_refining_sieve τ B hR
  refine (siteTopology τ B').superset_covering ?_
    (generate_mem_siteTopology τ B' (E.map F) (hCover ⟨X, E⟩ hE))
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact fun i ↦ R.image_mem_functorPushforward F (hER _ _ ⟨i⟩)

/-- A chosen covering family of the larger site at an object of the smaller one is refined by a
chosen covering family of the smaller one. -/
private theorem exists_isCovering_refining {τ : CoveringTopology} {B B' : BigSite.{u} τ}
    (hSize : schemeSizeBelow (cutoff τ B) ≤ schemeSizeBelow (cutoff τ B')) {X : siteCategory B}
    (E : PreZeroHypercover ((inclusion hSize).obj X)) (hE : isCovering τ B' ⟨_, E⟩) :
    ∃ V : PreZeroHypercover X, isCovering τ B ⟨X, V⟩ ∧
      Nonempty ((V.map (schemeBelowInclusion (cutoff τ B))).Hom
        (E.map (schemeBelowInclusion (cutoff τ B')))) := by
  let U := E.map (schemeBelowInclusion (cutoff τ B'))
  cases τ with
  | zariski =>
      let U' : (B.inclusion.obj X).OpenCover := { __ := U, mem₀ := hE.1 }
      obtain ⟨V, hV, hEquiv⟩ :=
        BigZariskiSite.exists_isCovering_tautologicallyEquivalent_openCover B X U'
      exact ⟨V, hV, (PreZeroHypercover.nonempty_hom_and_nonempty_hom_of_tautologicallyEquivalent
        U'.toPreZeroHypercover (V.map B.inclusion) hEquiv).2⟩
  | etale => exact BigEtaleSite.exists_covering_refining_etale_cover B (T := X) U hE.1
  | smooth => exact exists_covering_refining_smooth_cover B (T := X) U hE.1
  | syntomic => exact exists_siteCovering_refining B X U hE.1
  | fppf =>
      exact exists_isCovering_refining_fppfCovering B X U
        (mem_precoverage_of_isCovering .fppf B' E hE)

/-- The inclusion of a big site into a larger one is cocontinuous. -/
@[stacks 022K "the inclusion is cocontinuous"]
theorem inclusion_isCocontinuous {τ : CoveringTopology}
    (B B' : BigSite.{u} τ) (h : IsContained B B') :
    (inclusion (Classical.choose h)).IsCocontinuous (siteTopology τ B) (siteTopology τ B') where
  cover_lift {X R} hR := by
    obtain ⟨E, hE, hER⟩ := exists_isCovering_refining_sieve τ B' hR
    obtain ⟨V, hV, hRef⟩ := exists_isCovering_refining (Classical.choose h) E hE
    exact inclusion_cocontinuous_of_refinement (Classical.choose h) hER hV hRef

/-- The inclusion of a big site into a larger one preserves finite limits. -/
@[stacks 022K "the inclusion preserves finite limits"]
theorem inclusion_preservesFiniteLimits {τ : CoveringTopology}
    (B B' : BigSite.{u} τ) (h : IsContained B B') :
    PreservesFiniteLimits (inclusion (Classical.choose h)) := by
  let P := schemeSizeBelow (cutoff τ B)
  let P' := schemeSizeBelow (cutoff τ B')
  let F := inclusion (Classical.choose h)
  have : P.IsClosedUnderLimitsOfShape WalkingCospan :=
    schemeSizeBelow_isClosedUnderLimitsOfShape_walkingCospan (cutoff τ B)
  have : P'.IsClosedUnderLimitsOfShape WalkingCospan :=
    schemeSizeBelow_isClosedUnderLimitsOfShape_walkingCospan (cutoff τ B')
  have : P.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) :=
    schemeSizeBelow_closedUnderTerminal (cutoff τ B) (aleph0_lt_cutoff τ B)
  have : P'.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) :=
    schemeSizeBelow_closedUnderTerminal (cutoff τ B') (aleph0_lt_cutoff τ B')
  have : ReflectsLimitsOfShape (Discrete.{0} PEmpty) P'.ι := inferInstance
  have : ReflectsLimitsOfShape WalkingCospan P'.ι := inferInstance
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (F ⋙ P'.ι) :=
    preservesLimitsOfShape_of_natIso (ObjectProperty.ιOfLECompιIso (Classical.choose h)).symm
  have : PreservesLimitsOfShape WalkingCospan (F ⋙ P'.ι) :=
    preservesLimitsOfShape_of_natIso (ObjectProperty.ιOfLECompιIso (Classical.choose h)).symm
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) F :=
    preservesLimitsOfShape_of_reflects_of_preserves F P'.ι
  have : PreservesLimitsOfShape WalkingCospan F :=
    preservesLimitsOfShape_of_reflects_of_preserves F P'.ι
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks F

/-- A cover-preserving, finite-limit-preserving functor out of a finitely complete site is a
morphism of sites. -/
private theorem isMorphismOfSites_of_coverPreserving {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] [HasFiniteLimits C] (F : C ⥤ D) [PreservesFiniteLimits F]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (hF : CoverPreserving J K F) :
    _root_.IsMorphismOfSites.{u + 1} F J K := by
  have : RepresentablyFlat F := flat_of_preservesFiniteLimits F
  have : F.IsContinuous J K :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat K F) hF
  have : PreservesFiniteLimits (F.op.lan :
      (Cᵒᵖ ⥤ Type (u + 1)) ⥤ Dᵒᵖ ⥤ Type (u + 1)) :=
    CategoryTheory.lan_preservesFiniteLimits_of_representablyFlat.{u, u, u + 1, u + 1, u + 1} F
  exact
    { __ := (inferInstance : F.IsContinuous J K)
      hasExactLeftAdjoint :=
        ⟨F.sheafPullback (Type (u + 1)) J K, ⟨F.sheafAdjunctionContinuous (Type (u + 1)) J K⟩,
          Functor.sheafPullbackConstruction.preservesFiniteLimits F (Type (u + 1)) J K⟩ }

/-- A scheme below the cutoff of a big site is below the cutoff of any big site containing
it. -/
abbrev largerContains {τ : CoveringTopology} {B B' : BigSite.{u} τ}
    (h : IsContained B B') {S : Scheme.{u}}
    (hS : S.size < cutoff τ B) : S.size < cutoff τ B' :=
  (Classical.choose h) S hS

/-- The full inclusion of a localized big site into the localization of a big site containing
it. -/
abbrev inclusionOver {τ : CoveringTopology} {B B' : BigSite.{u} τ}
    (h : IsContained B B') (S : Scheme.{u})
    (hS : S.size < cutoff τ B) :
    Over (base B S hS) ⥤ Over (base B' S (largerContains h hS)) :=
  Over.post (inclusion (Classical.choose h))

/-- The inclusion of a localized big site into a larger one is cocontinuous. -/
@[stacks 022K "the localized inclusion is cocontinuous"]
theorem inclusionOver_isCocontinuous {τ : CoveringTopology}
    (B B' : BigSite.{u} τ) (h : IsContained B B')
    (S : Scheme.{u}) (hS : S.size < cutoff τ B) :
    (inclusionOver h S hS).IsCocontinuous
      (overTopology τ B S hS)
      (overTopology τ B' S (largerContains h hS)) := by
  let hSize := Classical.choose h
  let F := inclusion hSize
  let J := siteTopology τ B
  let K := siteTopology τ B'
  let : F.IsCocontinuous J K := inclusion_isCocontinuous B B' h
  rw [overTopology_eq_over B S hS, overTopology_eq_over B' S (largerContains h hS)]
  change (Over.post (X := base B S hS) F).IsCocontinuous
    ((siteTopology τ B).over (base B S hS))
    ((siteTopology τ B').over (F.obj (base B S hS)))
  infer_instance

/-- The inclusion of a localized big site into a larger one is a morphism of sites. -/
@[stacks 022K "the localized inclusion is a morphism of sites"]
theorem inclusionOver_isMorphismOfSites {τ : CoveringTopology}
    (B B' : BigSite.{u} τ) (h : IsContained B B')
    (S : Scheme.{u}) (hS : S.size < cutoff τ B) :
    _root_.IsMorphismOfSites.{u + 1} (inclusionOver h S hS)
      (overTopology τ B S hS)
      (overTopology τ B' S (largerContains h hS)) := by
  classical
  let : PreservesFiniteLimits (inclusion (Classical.choose h)) :=
    inclusion_preservesFiniteLimits B B' h
  let : PreservesFiniteLimits (inclusionOver h S hS) := by
    change PreservesFiniteLimits (Over.post (X := base B S hS) (inclusion (Classical.choose h)))
    infer_instance
  refine isMorphismOfSites_of_coverPreserving _ _ _ ?_
  rw [overTopology_eq_over, overTopology_eq_over]
  exact (inclusion_coverPreserving _ (Classical.choose_spec h)).overPost (base B S hS)

/-- The inclusion of a localized big site into a larger one preserves finite limits. -/
@[stacks 022K "the localized inclusion preserves finite limits"]
theorem inclusionOver_preservesFiniteLimits {τ : CoveringTopology}
    (B B' : BigSite.{u} τ) (h : IsContained B B')
    (S : Scheme.{u}) (hS : S.size < cutoff τ B) :
    PreservesFiniteLimits (inclusionOver h S hS) := by
  let F := inclusion (Classical.choose h)
  let : PreservesFiniteLimits F := inclusion_preservesFiniteLimits B B' h
  change PreservesFiniteLimits (Over.post (X := base B S hS) F)
  infer_instance

/-! ### Abelian sheaves

The inclusion of a localized big site into a larger one is fully faithful, continuous and
cocontinuous, so Stacks 00XU applies to it: the pullback of abelian sheaves is fully faithful,
and the unit of the adjunction identifies an abelian sheaf with the restriction of its pullback.
-/

/-- The inclusion of a localized big site into a larger one is continuous. -/
instance inclusionOver_isContinuous {τ : CoveringTopology}
    (B B' : BigSite.{u} τ) (h : IsContained B B')
    (S : Scheme.{u}) (hS : S.size < cutoff τ B) :
    (inclusionOver h S hS).IsContinuous
      (overTopology τ B S hS)
      (overTopology τ B' S (largerContains h hS)) :=
  (inclusionOver_isMorphismOfSites B B' h S hS).toIsContinuous

/-- The inclusion of a localized big site into a larger one is full. -/
instance inclusionOver_full {τ : CoveringTopology} {B B' : BigSite.{u} τ}
    (h : IsContained B B') (S : Scheme.{u}) (hS : S.size < cutoff τ B) :
    (inclusionOver h S hS).Full := by
  let : (inclusion (Classical.choose h)).Full := by
    dsimp [inclusion]
    infer_instance
  change (Over.post (X := base B S hS) (inclusion (Classical.choose h))).Full
  infer_instance

/-- The localized inclusion of a big site into a larger one is faithful. -/
instance inclusionOver_faithful {τ : CoveringTopology} {B B' : BigSite.{u} τ}
    (h : IsContained B B') (S : Scheme.{u}) (hS : S.size < cutoff τ B) :
    (inclusionOver h S hS).Faithful := by
  let : (inclusion (Classical.choose h)).Faithful := by
    dsimp [inclusion]
    infer_instance
  change (Over.post (X := base B S hS) (inclusion (Classical.choose h))).Faithful
  infer_instance

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleDenseSubsite.lean
StacksFrontier/AlgebraicGeometry/Spaces/FiniteAffineRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; shorter proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import SchemeTheory.TopologiesOnSchemes.AffineRefinement

/-!
# The affine étale site is a dense subsite of the small étale site

The inclusion of the affine étale charts of an algebraic space into all its étale charts is special
cocontinuous, hence induces an equivalence of the two topoi.

## Main results

* `AlgebraicGeometry.Space.AffineEtale.exists_covering_refining_pullback`: a covering sieve of an
  étale chart, pulled back to an affine étale chart, contains a covering of the affine étale site.
* `AlgebraicGeometry.Space.AffineEtale.inclusion_isSpecialCocontinuous`: the inclusion is special
  cocontinuous.

## References

* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Finite affine families in a covering sieve -/

/-- A covering sieve of an affine étale chart contains a finite family of morphisms from affine
étale charts which is jointly surjective on points. -/
private theorem exists_finite_affine_family (X : AffineEtale B S hS F)
    {R : Sieve ((AffineEtale.inclusion B S hS F).obj X)}
    (hR : R ∈ SmallEtale.topology B S hS F _) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → AffineEtale B S hS F) (f : ∀ i, V i ⟶ X),
      (∀ i, R ((AffineEtale.inclusion B S hS F).map (f i))) ∧
        ∀ x, ∃ i, x ∈ Set.range ((AffineEtale.toScheme B S hS F).map (f i)) := by
  choose V g hg v hv using SmallEtale.exists_mem_range_of_mem_topology B S hS F hR
  choose W hW hvW _ using fun x ↦
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (v x))
  let c x := openChartInclusion B S hS F (V x) (W x) ≫ g x
  have hc x : x ∈ Set.range ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS F).map (c x))) := by
    obtain ⟨y, hy⟩ := (range_toScheme_map_openChartInclusion B S hS F (V x) (W x)).ge (hvW x)
    refine ⟨y, ?_⟩
    simp only [c]
    rw [Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply, hy, hv]
  have hopen x : IsOpen (Set.range ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS F).map (c x)))) :=
    have := etale_toScheme_toOver_map B S hS F (c x)
    (Scheme.Hom.isOpenMap _).isOpen_range
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj
    ((AffineEtale.inclusion B S hS F).obj X))) := X.property
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    fun x _ ↦ Set.mem_iUnion.2 ⟨x, hc x⟩
  refine ⟨t, inferInstance, fun i ↦ ⟨openChart B S hS F (V i) (W i), hW i⟩,
    fun i ↦ ObjectProperty.homMk (c i), fun i ↦ R.downward_closed (hg i) _, fun x ↦ ?_⟩
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨⟨i, hi⟩, hx⟩

variable {B S hS F} in
/-- A finite family of morphisms of affine étale charts which is jointly surjective on points
contains a covering of the affine étale site. -/
private theorem exists_isCovering_presieve₀_le_of_finite {X : AffineEtale B S hS F}
    (E : PreZeroHypercover.{u + 1} X) [Finite E.I₀]
    (hE : ∀ x, ∃ i, x ∈ Set.range ((AffineEtale.toScheme B S hS F).map (E.f i))) :
    ∃ D : PreZeroHypercover.{u + 1} X,
      AffineEtale.IsCovering B S hS F ⟨X, D⟩ ∧ D.presieve₀ ≤ E.presieve₀ := by
  let L := E.map (AffineEtale.toSchemes B S hS F)
  have hEtale {Y : AffineEtale B S hS F} (f : Y ⟶ X) :
      Etale ((AffineEtale.toScheme B S hS F).map f) :=
    etale_toScheme_toOver_map B S hS F ((AffineEtale.inclusion B S hS F).map f)
  have hL : IsEtaleCovering (⟨_, L⟩ : Covering B.Schemes) :=
    (Scheme.presieve₀_mem_precoverage_iff (P := @Etale) _).2 ⟨hE, fun i ↦ hEtale (E.f i)⟩
  obtain ⟨⟨T, G⟩, hG, hbase, hLG⟩ := exists_chosen_etaleCovering B _ hL
  obtain rfl : (AffineEtale.toSchemes B S hS F).obj X = T := hbase
  -- One index is chosen for each morphism of schemes, so that the index set is small enough.
  let s (j : (deduplicateFamily L).I₀) : E.I₀ := j.2.choose
  have hs (j : (deduplicateFamily L).I₀) :
      (⟨L.X (s j), L.f (s j)⟩ : Σ Y, Y ⟶ (AffineEtale.toSchemes B S hS F).obj X) = j.1 :=
    j.2.choose_spec
  have hD : IsEtaleCovering (⟨_, (E.restrictIndex s).map (AffineEtale.toSchemes B S hS F)⟩ :
      Covering B.Schemes) := by
    refine (Scheme.presieve₀_mem_precoverage_iff (P := @Etale) _).2
      ⟨fun x ↦ ?_, fun j ↦ hEtale (E.f (s j))⟩
    obtain ⟨i, hi⟩ := hE x
    exact ⟨⟨_, i, rfl⟩, (congrArg (fun p : Σ Y, Y ⟶ (AffineEtale.toSchemes B S hS F).obj X ↦
      x ∈ Set.range (B.inclusion.map p.2)) (hs ⟨_, i, rfl⟩)).mpr hi⟩
  have : Finite L.I₀ := inferInstanceAs (Finite E.I₀)
  exact ⟨E.restrictIndex s, ⟨⟨⟨isFppfCovering_schemeBelow_of_isEtaleCovering hD,
    (deduplicateFamily_card_le hLG).trans hG.1.2⟩, hD⟩, deduplicateFamily_finite L⟩,
    E.presieve₀_restrictIndex_le s⟩

/-- Let `R` be a covering sieve of an étale chart `U` and let `a : X ⟶ U` be a morphism from an
affine étale chart.  There is a covering of `X` in the affine étale site whose morphisms, composed
with `a`, lie in `R`. -/
theorem AffineEtale.exists_covering_refining_pullback
    {U : SmallEtale B S hS F} {R : Sieve U} (hR : R ∈ SmallEtale.topology B S hS F U)
    {X : AffineEtale B S hS F} (a : (AffineEtale.inclusion B S hS F).obj X ⟶ U) :
    ∃ P : Presieve X, P ∈ AffineEtale.precoverage B S hS F X ∧
      ∀ ⦃Z : AffineEtale B S hS F⦄ (g : Z ⟶ X), P g →
        R ((AffineEtale.inclusion B S hS F).map g ≫ a) := by
  obtain ⟨ι, _, V, f, hf, hV⟩ := exists_finite_affine_family B S hS F X
    ((SmallEtale.topology B S hS F).pullback_stable a hR)
  have : Finite (ULift.{u + 1} ι) := inferInstance
  obtain ⟨D, hD, hle⟩ := exists_isCovering_presieve₀_le_of_finite
    ⟨ULift.{u + 1} ι, fun i ↦ V i.down, fun i ↦ f i.down⟩
    (fun x ↦ let ⟨i, hi⟩ := hV x; ⟨⟨i⟩, hi⟩)
  refine ⟨D.presieve₀, ⟨D, rfl, hD⟩, fun Z g hg ↦ ?_⟩
  obtain ⟨i⟩ := hle _ _ hg
  exact hf i.down

/-! ### The dense subsite -/

/-- The inclusion of the affine étale charts into all étale charts is cocontinuous. -/
private theorem isCocontinuous_affineEtale_inclusion :
    (AffineEtale.inclusion B S hS F).IsCocontinuous (AffineEtale.topology B S hS F)
      (SmallEtale.topology B S hS F) := by
  constructor
  intro X R hR
  obtain ⟨P, hP, hPR⟩ := AffineEtale.exists_covering_refining_pullback B S hS F hR (𝟙 _)
  refine (AffineEtale.topology B S hS F).superset_covering
    ((Sieve.generate_le_iff _ _).2 fun Z g hg ↦ ?_) (Precoverage.generate_mem_toGrothendieck hP)
  have := hPR g hg
  rwa [Category.comp_id] at this

/-- The affine étale charts are cover dense in the small étale site. -/
private theorem isCoverDense_affineEtale_inclusion :
    (AffineEtale.inclusion B S hS F).IsCoverDense (SmallEtale.topology B S hS F) := by
  constructor
  intro U
  refine smallEtale_sieve_of_pointwise_covering B S hS F U _ fun z ↦ ?_
  obtain ⟨W, hW, hz, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top z)
  exact ⟨openChart B S hS F U W, openChartInclusion B S hS F U W,
    Presieve.in_coverByImage (AffineEtale.inclusion B S hS F)
      (Y := ⟨openChart B S hS F U W, hW⟩) (openChartInclusion B S hS F U W),
    (range_toScheme_map_openChartInclusion B S hS F U W).ge hz⟩

/-- The inclusion of the affine étale charts of an algebraic space into all its étale charts is
special cocontinuous.  Hence the affine étale topos and the small étale topos are equivalent. -/
@[stacks 04JS]
theorem AffineEtale.inclusion_isSpecialCocontinuous
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (_hF : IsAlgebraicSpace B S hS F) :
    IsSpecialCocontinuous
      (AffineEtale.topology B S hS F)
      (SmallEtale.topology B S hS F)
      (AffineEtale.inclusion B S hS F) := by
  have := isCocontinuous_affineEtale_inclusion B S hS F
  have := isCoverDense_affineEtale_inclusion B S hS F
  refine IsSpecialCocontinuous.of_precoverage_le_comap _ fun X R hR ↦ ?_
  obtain ⟨E, rfl, hE⟩ := (AffineEtale.mem_precoverage_iff B S hS F).1 hR
  rw [Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map]
  exact ⟨_, rfl, hE.1⟩

end AlgebraicGeometry.Space

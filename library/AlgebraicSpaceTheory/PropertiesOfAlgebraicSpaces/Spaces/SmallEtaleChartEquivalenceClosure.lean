/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartEquivalenceClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSheaves

/-!
# The small étale site of a chart as a localization

## Main results

* `AlgebraicGeometry.Space.SmallEtale.coverPreserving_chartLocalization`,
  `AlgebraicGeometry.Space.SmallEtale.coverPreserving_chartLocalizationInverse`: the functors
  between the étale site of the chart and the localization at the chart preserve coverings.
* `AlgebraicGeometry.Space.SmallEtale.chartLocalization_inducedTopology`: the étale topology of the
  chart `X` is induced from the localization at `X` of the étale topology of `F`.
* `AlgebraicGeometry.Space.SmallEtale.isEquivalence_chartLocalization`: the functor from the étale
  site of the chart to the localization at the chart is an equivalence.
* `AlgebraicGeometry.Space.SmallEtale.isDenseSubsite_chartLocalization`: the étale site of the chart
  is a dense subsite of the localization at the chart.
* `AlgebraicGeometry.Space.SmallEtale.isContinuous_chartLocalization`: the functor from the étale
  site of the chart to the localization is continuous.
* `AlgebraicGeometry.Space.isEtale_chartToSpace`: the structure morphism of an étale chart is étale.
* `AlgebraicGeometry.Space.isEtale_chartMap`: the morphism of algebraic spaces of a morphism of
  étale charts is étale.

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A presieve of an over category contains the morphisms whose underlying morphisms lie in its
image. -/
private theorem over_homMk_mem_of_map_forget {C : Type*} [Category* C] {X : C} {A : Over X}
    {R : Presieve A} {Z : C} {f : Z ⟶ A.left} (hf : R.map (Over.forget X) f) :
    R (Over.homMk f : Over.mk (f ≫ A.hom) ⟶ A) := by
  obtain ⟨T, hT, g, hg, hfac⟩ := Presieve.map_iff.mp hf
  obtain ⟨T₀, t, rfl⟩ := T.mk_surjective
  obtain rfl : T₀ = Z := by simpa using hT
  have hgl : g.left = f := by simpa using hfac
  obtain rfl : t = f ≫ A.hom := by simpa [hgl] using (Over.w g).symm
  simpa [(Over.OverMorphism.ext hgl : g = Over.homMk f)] using hg

/-- The image of an étale covering in the étale site of the chart is a covering. -/
private theorem presieve₀_map_chartLocalizationInverse_mem {X : SmallEtale B S hS F} {A : Over X}
    (E : PreZeroHypercover.{u + 1} A)
    (hE : B.etaleCovering ⟨(toSchemes B S hS F).obj A.left,
      (E.map (Over.forget X)).map (toSchemes B S hS F)⟩) :
    (E.map (chartLocalizationInverse B S hS F X)).presieve₀ ∈
      precoverage B S hS (yoneda.obj ((toOver B S hS F).obj X))
        ((chartLocalizationInverse B S hS F X).obj A) :=
  (mem_precoverage_iff B S hS (yoneda.obj ((toOver B S hS F).obj X))
    (X := (chartLocalizationInverse B S hS F X).obj A)
    (R := (E.map (chartLocalizationInverse B S hS F X)).presieve₀)).2 ⟨_, rfl, hE⟩

/-- The functor from the étale site of the chart to the localization at the chart is an equivalence.
-/
instance isEquivalence_chartLocalization (X : SmallEtale B S hS F) :
    (chartLocalization B S hS F X).IsEquivalence :=
  (chartLocalizationEquivalence B S hS F X).isEquivalence_functor

/-- The functor from the localization at a chart to the étale site of the chart is an equivalence.
-/
instance isEquivalence_chartLocalizationInverse (X : SmallEtale B S hS F) :
    (chartLocalizationInverse B S hS F X).IsEquivalence :=
  (chartLocalizationEquivalence B S hS F X).isEquivalence_inverse

/-- The functor from the localization at a chart to the étale site of the chart preserves coverings.
-/
theorem coverPreserving_chartLocalizationInverse (X : SmallEtale B S hS F) :
    CoverPreserving ((topology B S hS F).over X)
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      (chartLocalizationInverse B S hS F X) := by
  rw [over_topology_eq B S hS F X]
  refine coverPreserving_of_generators (chartLocalizationInverse B S hS F X) _ _ ?_
  intro A R hR
  change R.map (Over.forget X) ∈ precoverage B S hS F ((Over.forget X).obj A) at hR
  obtain ⟨E, hER, hE⟩ := (mem_precoverage_iff B S hS F
    (X := (Over.forget X).obj A) (R := R.map (Over.forget X))).mp hR
  let E' : PreZeroHypercover.{u + 1} A :=
    { I₀ := E.I₀
      X i := Over.mk (E.f i ≫ A.hom)
      f i := Over.homMk (E.f i) (by simp) }
  have hsub : E'.presieve₀ ≤ R := by
    rintro Z f ⟨i⟩
    exact over_homMk_mem_of_map_forget (hER ▸ E.presieve₀_f i)
  have hle : Sieve.generate (E'.presieve₀.map (chartLocalizationInverse B S hS F X)) ≤
      Sieve.generate (R.map (chartLocalizationInverse B S hS F X)) := by
    rw [Sieve.generate_map_eq_functorPushforward, Sieve.generate_map_eq_functorPushforward]
    exact Sieve.functorPushforward_monotone _ A (Sieve.generate_mono hsub)
  rw [← Sieve.generate_map_eq_functorPushforward]
  refine GrothendieckTopology.superset_covering _ hle ?_
  simpa [PreZeroHypercover.presieve₀_map] using Precoverage.generate_mem_toGrothendieck
    (presieve₀_map_chartLocalizationInverse_mem B S hS F E' hE)

/-- The functor from the étale site of a chart to the localization at the chart preserves
coverings. -/
theorem coverPreserving_chartLocalization (X : SmallEtale B S hS F) :
    CoverPreserving (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      ((topology B S hS F).over X) (chartLocalization B S hS F X) := by
  rw [over_topology_eq B S hS F X]
  refine coverPreserving_of_generators (chartLocalization B S hS F X) _ _ ?_
  intro A R hR
  obtain ⟨E, rfl, hE⟩ := (mem_precoverage_iff B S hS _).mp hR
  rw [← Sieve.generate_map_eq_functorPushforward]
  refine Precoverage.generate_mem_toGrothendieck ?_
  change Presieve.map (Over.forget X) (Presieve.map (chartLocalization B S hS F X) E.presieve₀) ∈
    precoverage B S hS F ((Over.forget X).obj ((chartLocalization B S hS F X).obj A))
  refine (mem_precoverage_iff B S hS F).2
    ⟨E.map (chartLocalization B S hS F X ⋙ Over.forget X), ?_, hE⟩
  simp [PreZeroHypercover.presieve₀_map]

/-- The étale topology of the chart `X` is induced from the localization at `X` of the étale
topology of `F`. -/
theorem chartLocalization_inducedTopology (X : SmallEtale B S hS F) :
    (chartLocalization B S hS F X).inducedTopology ((topology B S hS F).over X) =
      topology B S hS (yoneda.obj ((toOver B S hS F).obj X)) := by
  let e := chartLocalizationEquivalence B S hS F X
  let K := topology B S hS (yoneda.obj ((toOver B S hS F).obj X))
  let L := (topology B S hS F).over X
  have : e.inverse.IsCocontinuous L K :=
    (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving L K).2
      (coverPreserving_chartLocalization B S hS F X)
  have : e.functor.IsCocontinuous K L :=
    (e.toAdjunction.isCocontinuous_iff_coverPreserving K L).2
      (coverPreserving_chartLocalizationInverse B S hS F X)
  have : e.functor.IsContinuous K L :=
    Functor.isContinuous_iff_coverPreserving.2 (coverPreserving_chartLocalization B S hS F X)
  have hdense : e.functor.IsDenseSubsite K L :=
    Equivalence.isDenseSubsite_functor_of_isCocontinuous K L e
  refine e.functor.restrictedTopology_eq_inducedTopology_of_isContinuous ?_
  ext A R
  rw [Functor.mem_restrictedTopology_iff]
  exact hdense.functorPushforward_mem_iff

/-- The étale site of the chart is a dense subsite of the localization at the chart. -/
instance isDenseSubsite_chartLocalization (X : SmallEtale B S hS F) :
    (chartLocalization B S hS F X).IsDenseSubsite
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      ((topology B S hS F).over X) := by
  rw [← chartLocalization_inducedTopology B S hS F X]
  infer_instance

/-- The functor from the étale site of the chart to the localization is continuous. -/
instance isContinuous_chartLocalization (X : SmallEtale B S hS F) :
    (chartLocalization B S hS F X).IsContinuous
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      ((topology B S hS F).over X) :=
  @Functor.IsDenseSubsite.instIsContinuous _ _ _ _ _ _ _
    (isDenseSubsite_chartLocalization B S hS F X)

/-- The statement of `isDenseSubsite_chartLocalization` for the functor of the equivalence. -/
instance isDenseSubsite_chartLocalizationEquivalence_functor (X : SmallEtale B S hS F) :
    (chartLocalizationEquivalence B S hS F X).functor.IsDenseSubsite
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      ((topology B S hS F).over X) :=
  isDenseSubsite_chartLocalization B S hS F X

/-- The statement of `isContinuous_chartLocalization` for the functor of the equivalence. -/
instance isContinuous_chartLocalizationEquivalence_functor (X : SmallEtale B S hS F) :
    (chartLocalizationEquivalence B S hS F X).functor.IsContinuous
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      ((topology B S hS F).over X) :=
  isContinuous_chartLocalization B S hS F X

end AlgebraicGeometry.Space.SmallEtale

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The statement of `isDenseSubsite_chartLocalization` for the algebraic space of a chart. -/
instance isDenseSubsite_chartLocalization_chartSpace (U : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalization B S hS X.1 U).IsDenseSubsite
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
      ((SmallEtale.topology B S hS X.1).over U) :=
  SmallEtale.isDenseSubsite_chartLocalization B S hS X.1 U

/-- The statement of `isContinuous_chartLocalization` for the algebraic space of a chart. -/
instance isContinuous_chartLocalization_chartSpace (U : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalization B S hS X.1 U).IsContinuous
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
      ((SmallEtale.topology B S hS X.1).over U) :=
  @Functor.IsDenseSubsite.instIsContinuous _ _ _ _ _ _ _
    (isDenseSubsite_chartLocalization_chartSpace B S hS X U)

/-- The structure morphism of an étale chart is étale. -/
theorem isEtale_chartToSpace (U : SmallEtale B S hS X.1) :
    IsEtale B S hS (chartToSpace B S hS X U).hom :=
  ((comparisonFunctor B S hS X).obj U).2

/-- The morphism of algebraic spaces of a morphism of étale charts is étale. -/
theorem isEtale_chartMap {V U : SmallEtale B S hS X.1} (f : V ⟶ U) :
    IsEtale B S hS (chartMap B S hS X f).hom :=
  isEtale_of_presheaf_etale B S hS
    (SmallEtale.presheaf_etale_yoneda_map B S hS ((SmallEtale.toOver B S hS X.1).map f)
      V.property U.property (CostructuredArrow.w f.hom))

end AlgebraicGeometry.Space

end

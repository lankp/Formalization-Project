/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; shorter proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BigEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.SitesAndSheaves.Topos.SpecialCocontinuousOfPrecoverage

/-!
# The two small étale sites of an algebraic space

An étale chart of an algebraic space `X` represents an algebraic space étale over `X`.  This gives a
special cocontinuous functor from the small étale site of `X` to its spaces-étale site, hence an
equivalence of the two topoi.

## Main definitions

* `AlgebraicGeometry.Space.chartFunctor`: a morphism `yoneda.obj U ⟶ X` as an algebraic space over
  `X`.
* `AlgebraicGeometry.Space.comparisonFunctor`: the functor from the small étale site of `X` to its
  spaces-étale site.

## Main results

* `AlgebraicGeometry.Space.exists_isSurjective_chart`: every algebraic space has a surjective étale
  chart.
* `AlgebraicGeometry.Space.exists_scheme_chart_cover`: every algebraic space étale over `X` is
  covered by one étale chart of `X`.
* `AlgebraicGeometry.Space.comparisonFunctor_specialCocontinuous`: the comparison functor is special
  cocontinuous.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w w'

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The comparison functor -/

/-- The functor which sends a morphism `yoneda.obj U ⟶ X` to the algebraic space `yoneda.obj U` over
`X`. -/
def chartFunctor : CostructuredArrow yoneda X.1 ⥤ Over X where
  obj V := Over.mk (ObjectProperty.homMk V.hom :
    (⟨yoneda.obj V.left, isAlgebraicSpace_yoneda B S hS V.left⟩ : AlgebraicSpaces B S hS) ⟶ X)
  map {V W} f := Over.homMk
    (ObjectProperty.homMk (yoneda.map f.left) :
      (⟨yoneda.obj V.left, isAlgebraicSpace_yoneda B S hS V.left⟩ : AlgebraicSpaces B S hS) ⟶
        ⟨yoneda.obj W.left, isAlgebraicSpace_yoneda B S hS W.left⟩)
    (ObjectProperty.hom_ext _ (CostructuredArrow.w f))
  map_id V := by
    refine Over.OverMorphism.ext (ObjectProperty.hom_ext _ ?_)
    simp
  map_comp f g := by
    refine Over.OverMorphism.ext (ObjectProperty.hom_ext _ ?_)
    simp

/-- The algebraic space over `X` given by an étale chart of `X`. -/
def chartOver (U : SmallEtale B S hS X.1) : Over X :=
  Over.mk (ObjectProperty.homMk U.1.hom :
    (⟨yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U),
      isAlgebraicSpace_yoneda B S hS ((SmallEtale.toOver B S hS X.1).obj U)⟩ :
        AlgebraicSpaces B S hS) ⟶ X)

/-- The comparison functor from the small étale site of an algebraic space `X` to its spaces-étale
site. -/
@[stacks 03G1 "the functor"]
def comparisonFunctor : SmallEtale B S hS X.1 ⥤ SpacesEtale B S hS X :=
  ObjectProperty.lift (IsEtaleOver B S hS X)
    (SmallEtale.inclusion B S hS X.1 ⋙ chartFunctor B S hS X)
    (fun U ↦ isEtale_of_presheaf_etale B S hS U.2)

/-- The comparison functor sends an étale chart to the algebraic space which it represents. -/
@[stacks 03G1 "canonical action on objects"]
theorem comparisonFunctor_obj (U : SmallEtale B S hS X.1) :
    ((comparisonFunctor B S hS X).obj U).1 = chartOver B S hS X U := rfl

/-- The comparison functor sends a morphism of étale charts to the morphism which it represents. -/
@[stacks 03G1 "canonical action on arrows"]
theorem comparisonFunctor_map {U V : SmallEtale B S hS X.1} (f : U ⟶ V) :
    HEq ((comparisonFunctor B S hS X).map f).hom.left.hom
      (yoneda.map ((SmallEtale.toOver B S hS X.1).map f)) := HEq.rfl

/-- The comparison functor is full. -/
theorem comparisonFunctor_full : (comparisonFunctor B S hS X).Full := by
  constructor
  intro U V f
  let α := f.hom.left.hom
  let g : U.1.left ⟶ V.1.left := yoneda.preimage α
  have hα : yoneda.map g = α := yoneda.map_preimage α
  have htriangle : yoneda.map g ≫ V.1.hom = U.1.hom := by
    have hw := congrArg (fun q ↦ q.hom) f.hom.w
    change α ≫ V.1.hom = U.1.hom at hw
    rwa [hα]
  exact ⟨ObjectProperty.homMk (CostructuredArrow.homMk g htriangle),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (ObjectProperty.hom_ext _ hα))⟩

/-- The comparison functor is faithful. -/
theorem comparisonFunctor_faithful : (comparisonFunctor B S hS X).Faithful := by
  constructor
  intro U V f g h
  refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ?_)
  have hh := congrArg (fun q ↦ q.hom.left.hom) h
  change yoneda.map f.hom.left = yoneda.map g.hom.left at hh
  exact yoneda.map_injective hh

/-! ### Cover density -/

/-- Every algebraic space has an étale chart which is surjective on points. -/
theorem exists_isSurjective_chart :
    ∃ V : SmallEtale B S hS X.1, IsSurjective B S hS V.1.hom := by
  obtain ⟨T, a, hsurj, hetale⟩ := X.property.exists_atlas
  exact ⟨⟨CostructuredArrow.mk a, hetale⟩,
    (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.property T a).1 hsurj⟩

/-- Every algebraic space étale over `X` has a morphism from an étale chart of `X` which is
surjective on points. -/
private theorem exists_isCovering_singleton (U : SpacesEtale B S hS X) :
    ∃ (V : SmallEtale B S hS X.1) (f : (comparisonFunctor B S hS X).obj V ⟶ U),
      SpacesEtale.IsCovering B S hS X ⟨U, PreZeroHypercover.singleton f⟩ := by
  set Usp := (SpacesEtale.toSpaces B S hS X).obj U
  obtain ⟨T, a, hasurj, haetale⟩ := Usp.property.exists_atlas
  have hbEtale : IsEtale B S hS
      (a ≫ (((SpacesEtale.inclusion B S hS X).obj U).hom.hom)) :=
    isEtale_comp B S hS (isEtale_of_presheaf_etale B S hS haetale) U.property
  refine ⟨⟨CostructuredArrow.mk (a ≫ (((SpacesEtale.inclusion B S hS X).obj U).hom.hom)),
      presheaf_etale_of_isEtale B S hS hbEtale⟩,
    ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk a) rfl), fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS Usp.1 Usp.property
    T a).mp hasurj x
  exact ⟨default, y, hy⟩

/-- Every algebraic space étale over `X` is covered by one étale chart of `X`. -/
@[stacks 03H7 "a scheme chart covering the étale space"]
theorem exists_scheme_chart_cover (U : SpacesEtale B S hS X) :
    ∃ (V : SmallEtale B S hS X.1) (f : (comparisonFunctor B S hS X).obj V ⟶ U),
      Sieve.generate (Presieve.singleton f) ∈ SpacesEtale.topology B S hS X U := by
  obtain ⟨V, f, hf⟩ := exists_isCovering_singleton.{u, u + 1} B S hS X U
  refine ⟨V, f, ?_⟩
  rw [← PreZeroHypercover.presieve₀_singleton f]
  exact Precoverage.generate_mem_toGrothendieck ⟨_, rfl, hf⟩

/-! ### Cocontinuity -/

/-- Every covering sieve of the spaces-étale site contains a covering. -/
private theorem exists_isCovering_presieve₀_le
    {Y : SpacesEtale B S hS X} {R : Sieve Y}
    (hR : R ∈ SpacesEtale.topology B S hS X Y) :
    ∃ E : PreZeroHypercover.{u + 1} Y,
      SpacesEtale.IsCovering B S hS X ⟨_, E⟩ ∧ E.presieve₀ ≤ R := by
  rw [SpacesEtale.topology, Precoverage.mem_toGrothendieck_iff] at hR
  induction hR with
  | of Y P hP =>
      obtain ⟨E, hEq, hE⟩ := hP
      exact ⟨E, hE, by rw [hEq]; exact Sieve.le_generate _⟩
  | top Y =>
      exact ⟨PreZeroHypercover.singleton (𝟙 Y),
        (SpacesEtale.isSite B S hS X).1 (𝟙 Y), fun _ _ _ ↦ trivial⟩
  | pullback Y R hR Z f ih =>
      obtain ⟨E, hE, hle⟩ := ih
      obtain ⟨P, p₁, p₂, hpb, hP⟩ := (SpacesEtale.isSite B S hS X).2.2 ⟨Y, E⟩ hE Z f
      refine ⟨⟨E.I₀, P, p₂⟩, hP, ?_⟩
      rw [Presieve.ofArrows_le_iff]
      intro i
      rw [Sieve.pullback_apply, ← (hpb i).w]
      exact R.downward_closed (hle _ _ ⟨i⟩) (p₁ i)
  | transitive Y R Q hR hRQ ihR ihRQ =>
      obtain ⟨E, hE, hle⟩ := ihR
      choose F hF hFle using fun i : E.I₀ ↦ ihRQ (hle _ _ ⟨i⟩)
      refine ⟨E.bind F, (SpacesEtale.isSite B S hS X).2.1 ⟨Y, E⟩ hE
        (fun i ↦ ⟨E.X i, F i⟩) hF (fun _ ↦ rfl), ?_⟩
      rw [Presieve.ofArrows_le_iff]
      rintro ⟨i, j⟩
      change Q ((F i).f j ≫ E.f i)
      exact hFle i _ _ ⟨j⟩

/-- The comparison functor is cocontinuous. -/
private theorem comparisonFunctor_isCocontinuous :
    Functor.IsCocontinuous (comparisonFunctor B S hS X)
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) := by
  have := comparisonFunctor_full B S hS X
  constructor
  intro U R hR
  refine smallEtale_sieve_of_pointwise_covering B S hS X.1 U _ fun z ↦ ?_
  obtain ⟨E, hE, hER⟩ := exists_isCovering_presieve₀_le B S hS X hR
  obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS U.1.left z
  obtain ⟨i, y, hy⟩ := hE w
  obtain ⟨V, f, hf⟩ := exists_isCovering_singleton.{u, 0} B S hS X (E.X i)
  obtain ⟨_, t, ht⟩ := hf y
  obtain ⟨g, hg⟩ := (comparisonFunctor B S hS X).map_surjective (f ≫ E.f i)
  have hgR : R ((comparisonFunctor B S hS X).map g) :=
    hg ▸ R.downward_closed (hER _ _ ⟨i⟩) f
  have hgt : pointsMap B S hS _ (yoneda.map ((SmallEtale.toOver B S hS X.1).map g)) t = w := by
    change pointsMap B S hS _
      ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map g)).hom t = w
    rw [hg]
    exact (pointsMap_comp_apply B S hS ((SpacesEtale.toSpaces B S hS X).map f).hom
      ((SpacesEtale.toSpaces B S hS X).map (E.f i)).hom t).trans ((congrArg _ ht).trans hy)
  exact ⟨V, g, hgR, pointsToScheme B S hS V.1.left t,
    (pointsToScheme_pointsMap_yoneda B S hS _ t).symm.trans (congrArg _ hgt)⟩

/-! ### The equivalence of topoi -/

/-- The comparison functor maps coverings to coverings. -/
private theorem isCovering_map_comparisonFunctor (U : SmallEtale B S hS X.1)
    (E : PreZeroHypercover.{u + 1} U) (hE : SmallEtale.IsCovering B S hS X.1 ⟨U, E⟩) :
    SpacesEtale.IsCovering B S hS X
      ⟨(comparisonFunctor B S hS X).obj U, E.map (comparisonFunctor B S hS X)⟩ := by
  intro x
  obtain ⟨i, y, hy⟩ := ((Scheme.presieve₀_mem_precoverage_iff (P := @Etale) _).1 hE.2).1
    (pointsToScheme B S hS U.1.left x)
  obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS
    ((SmallEtale.toOver B S hS X.1).obj (E.X i)) y
  refine ⟨i, w, injective_pointsToScheme B S hS U.1.left ?_⟩
  exact (pointsToScheme_pointsMap_yoneda B S hS
    ((SmallEtale.toOver B S hS X.1).map (E.f i)) w).trans hy

/-- The comparison functor is special cocontinuous. -/
@[stacks 03G1 "special cocontinuity"]
theorem comparisonFunctor_specialCocontinuous :
    IsSpecialCocontinuous (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)
      (comparisonFunctor B S hS X) := by
  have := comparisonFunctor_full B S hS X
  have := comparisonFunctor_faithful B S hS X
  have := comparisonFunctor_isCocontinuous B S hS X
  have : (comparisonFunctor B S hS X).IsCoverDense (SpacesEtale.topology B S hS X) :=
    Functor.isCoverDense_of_generate_singleton_functor_π_mem _ _
      (exists_scheme_chart_cover B S hS X)
  refine IsSpecialCocontinuous.of_precoverage_le_comap _ fun U R hR ↦ ?_
  obtain ⟨E, rfl, hE⟩ := (SmallEtale.mem_precoverage_iff B S hS X.1).1 hR
  rw [Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map]
  exact ⟨_, rfl, isCovering_map_comparisonFunctor B S hS X U E hE⟩

/-- The comparison functor makes the small étale site a dense subsite of the spaces-étale site. -/
instance comparisonFunctor_isDenseSubsite :
    (comparisonFunctor B S hS X).IsDenseSubsite
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) :=
  (comparisonFunctor_specialCocontinuous B S hS X).2

/-- The comparison functor is continuous. -/
instance comparisonFunctor_isContinuous :
    (comparisonFunctor B S hS X).IsContinuous
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) := inferInstance

/-- Restriction along the comparison functor is an equivalence of the categories of sheaves with
values in any category which has the necessary limits. -/
@[stacks 03G1 "equivalence of topoi"]
instance comparisonFunctor_sheafEquivalence (A : Type w) [Category.{w'} A]
    [∀ Y, HasLimitsOfShape (StructuredArrow Y (comparisonFunctor B S hS X).op) A] :
    ((comparisonFunctor B S hS X).sheafPushforwardContinuous A
      (SmallEtale.topology B S hS X.1)
      (SpacesEtale.topology B S hS X)).IsEquivalence := inferInstance

end AlgebraicGeometry.Space

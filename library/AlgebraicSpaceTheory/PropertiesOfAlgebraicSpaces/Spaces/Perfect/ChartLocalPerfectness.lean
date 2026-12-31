/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ChartLocalPerfectness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackChartInjectives
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackEtale
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOnSites.Localization.RestrictionPreservesInjectivesEssentiallySmall
public import Preliminaries.CohomologyOnSites.Perfect.LocalModelsGeneral
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators

/-!
# Perfectness on an algebraic space is local on étale charts

Let `X` be an algebraic space and `E` an object of `D(𝒪_X)`. If every étale chart `U` has an étale
covering `{V ⟶ U}` such that the derived pullback of `E` to each `V` is isomorphic to a bounded
complex of direct summands of finite free modules, then `E` is perfect.

## Main definitions

* `AlgebraicGeometry.Space.sliceToChartModules`: the functor from modules on the slice of the small
  étale site of `X` at a chart to modules on the chart.

## Main results

* `AlgebraicGeometry.Space.isPerfect_of_hasStrictlyPerfectModel_chart`: the criterion for perfect
  objects.
* `AlgebraicGeometry.Space.isPseudoCoherentFrom_of_chart_approximation`: the criterion for
  `m`-pseudo-coherent objects.
* `AlgebraicGeometry.Space.exists_slice_model_of_chart_model`: a strictly perfect complex on a chart
  gives one on the slice.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08G6](https://stacks.math.columbia.edu/tag/08G6)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- Abelian presheaves on the slice at `V` have sheafifications. -/
local instance chartLocalHasSheafifyOver (V : SmallEtale B S hS X.1) :
    HasSheafify ((SmallEtale.topology B S hS X.1).over V) AddCommGrpCat.{u} :=
  SmallEtale.instHasSheafifyOver B S hS X.1 _ V

/-- On the slice at `V` the sheafification inverts exactly the locally bijective morphisms. -/
local instance chartLocalWEqualsLocallyBijectiveOver (V : SmallEtale B S hS X.1) :
    ((SmallEtale.topology B S hS X.1).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  SmallEtale.instWEqualsLocallyBijectiveOver B S hS X.1 _ V

/-- The restriction of modules to the slice at `V` preserves finite limits. -/
local instance chartLocalPreservesFiniteLimitsOverFunctor (V : SmallEtale B S hS X.1) :
    PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X) V) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits V

/-- The restriction of modules to the slice at `V` preserves finite colimits. -/
local instance chartLocalPreservesFiniteColimitsOverFunctor (V : SmallEtale B S hS X.1) :
    PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X) V) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits.{u + 1, u, u} V

/-- Abelian presheaves on the small étale site of the chart `V` have sheafifications. -/
local instance chartLocalHasSheafifyChartSpace (V : SmallEtale B S hS X.1) :
    HasSheafify (SmallEtale.topology B S hS (chartSpace B S hS X V).1) AddCommGrpCat.{u} :=
  SmallEtale.instHasSheafify B S hS _ _

/-- On the small étale site of the chart `V` the sheafification inverts exactly the locally
bijective morphisms. -/
local instance chartLocalWEqualsLocallyBijectiveChartSpace (V : SmallEtale B S hS X.1) :
    (SmallEtale.topology B S hS (chartSpace B S hS X V).1).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  SmallEtale.instWEqualsLocallyBijective B S hS _ _

/-- The functor from modules on the slice at a chart `V` to modules on the chart. -/
def sliceToChartModules (V : SmallEtale B S hS X.1) :
    SheafOfModules.{u} ((structureRingSheaf B S hS X).over V) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V)) :=
  chartModuleSliceReindex B S hS X V

/-- The functor `sliceToChartModules V` is an equivalence. -/
instance sliceToChartModules_isEquivalence (V : SmallEtale B S hS X.1) :
    (sliceToChartModules (B := B) (S := S) (hS := hS) (X := X) V).IsEquivalence :=
  (chartLocalizationModuleEquivalence B S hS X
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C)).isEquivalence_functor

/-- The functor `sliceToChartModules V` is additive. -/
instance sliceToChartModules_additive (V : SmallEtale B S hS X.1) :
    (sliceToChartModules (B := B) (S := S) (hS := hS) (X := X) V).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The derived pullback of `E` to the chart `V` is the image under `sliceToChartModules V` of a
complex that represents the restriction of `E` to the slice at `V`. -/
theorem exists_smallEtaleDerivedModulePullback_chartToSpace_iso_reindex
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (V : SmallEtale B S hS X.1) :
    ∃ K : CochainComplex (SheafOfModules.{u} ((structureRingSheaf B S hS X).over V)) ℤ,
      Nonempty ((DerivedCategory.Q).obj K ≅
        (SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X) V).mapDerivedCategory.obj
          E) ∧
      Nonempty ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E ≅
        (DerivedCategory.Q).obj
          (((sliceToChartModules V).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
  let E₀ : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ :=
    DerivedCategory.Q.objPreimage E
  let eE₀ : (DerivedCategory.Q).obj E₀ ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let O : SheafOfModules.{u} (structureRingSheaf B S hS X) ⥤
      SheafOfModules.{u} ((structureRingSheaf B S hS X).over V) :=
    SheafOfModules.overFunctor (structureRingSheaf B S hS X) V
  let Fr := sliceToChartModules (B := B) (S := S) (hS := hS) (X := X) V
  have e1 : (smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E ≅
      (DerivedCategory.Q).obj
        (((modulePullback B S hS (chartToSpace B S hS X V)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj E₀) :=
    (smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).mapIso eE₀.symm ≪≫
      smallEtaleDerivedModulePullbackObjQIsoOfIsEtale _ (isEtale_chartToSpace B S hS X V) E₀
  have e2 : ((modulePullback B S hS (chartToSpace B S hS X V)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj E₀ ≅
      (Fr.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((O.mapHomologicalComplex (ComplexShape.up ℤ)).obj E₀) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (chartModuleRestrictionSliceIso B S hS X V).app (E₀.X i))
      (fun i j _ ↦ ((chartModuleRestrictionSliceIso B S hS X V).hom.naturality (E₀.d i j)).symm)
  exact ⟨(O.mapHomologicalComplex (ComplexShape.up ℤ)).obj E₀,
    ⟨(O.mapDerivedCategoryFactors.app E₀).symm ≪≫ O.mapDerivedCategory.mapIso eE₀⟩,
    ⟨e1 ≪≫ (DerivedCategory.Q).mapIso e2⟩⟩

/-- The image of a bounded complex of direct summands of finite free modules on a chart under an
additive functor to modules on the slice that preserves the structure sheaf is strictly perfect. -/
private theorem isStrictlyPerfect_mapHomologicalComplex (V : SmallEtale B S hS X.1)
    (G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V)) ⥤
      SheafOfModules.{u} ((structureRingSheaf B S hS X).over V)) [G.Additive]
    (η : SheafOfModules.unit ((structureRingSheaf B S hS X).over V) ≅
      G.obj (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))))
    (P : CochainComplex
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) ℤ)
    (hP : ∀ j, IsRetractOfFiniteFree
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) (P.X j))
    (a b : ℤ) (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b) :
    IsStrictlyPerfect ((structureRingSheaf B S hS X).over V)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
  refine ⟨(Set.finite_Icc a b).subset fun i hi ↦ ?_, fun j ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hi
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    refine hi (G.map_isZero ?_)
    rcases hnot with hlt | hlt
    · exact P.isZero_of_isStrictlyGE a i hlt
    · exact P.isZero_of_isStrictlyLE b i hlt
  · obtain ⟨n, i, r, hir⟩ := IsRetractOfFiniteFree.map (F := G) η.symm (hP j)
    let O := SheafOfModules.unit ((structureRingSheaf B S hS X).over V)
    let e : SheafOfModules.free (R := (structureRingSheaf B S hS X).over V)
        (ULift.{u} (Fin n)) ≅ ⨁ fun _ : Fin n ↦ O :=
      (Sigma.reindex Equiv.ulift.symm (fun _ : ULift.{u} (Fin n) ↦ O)).symm ≪≫
        (biproduct.isoCoproduct _).symm
    exact (isDirectSummandOfFiniteFree_iff_free _ _).2
      ⟨n, i ≫ e.inv, e.hom ≫ r, by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact hir⟩

section Homology

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] (G : C ⥤ D) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] {K L : DerivedCategory C}
  {K' L' : DerivedCategory D} (e : K' ≅ G.mapDerivedCategory.obj K)
  (e' : G.mapDerivedCategory.obj L ≅ L') (φ : K ⟶ L)

/-- If a morphism is an isomorphism on the cohomology in degree `j`, then so is its image under the
derived functor of an exact functor. -/
private theorem isIso_homologyFunctor_map_comp_mapDerivedCategory_comp (j : ℤ)
    (h : IsIso ((DerivedCategory.homologyFunctor _ j).map φ)) :
    IsIso ((DerivedCategory.homologyFunctor _ j).map
      (e.hom ≫ G.mapDerivedCategory.map φ ≫ e'.hom)) := by
  rw [Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso'
    ((G.isIso_homologyFunctor_map_mapDerivedCategory_map_iff φ j).2 (Functor.map_isIso G _))
    inferInstance)

/-- If a morphism is an epimorphism on the cohomology in degree `j`, then so is its image under the
derived functor of an exact functor. -/
private theorem epi_homologyFunctor_map_comp_mapDerivedCategory_comp (j : ℤ)
    (h : Epi ((DerivedCategory.homologyFunctor _ j).map φ)) :
    Epi ((DerivedCategory.homologyFunctor _ j).map
      (e.hom ≫ G.mapDerivedCategory.map φ ≫ e'.hom)) := by
  rw [Functor.map_comp, Functor.map_comp]
  exact epi_comp' (IsIso.epi_of_iso _) (epi_comp'
    ((NatIso.epi_map_iff (G.mapDerivedCategoryHomologyIso j) φ).2 (G.map_epi _))
    (IsIso.epi_of_iso _))

end Homology

/-- Let `P` be a bounded complex of direct summands of finite free modules on a chart `V` and
`φ : P ⟶ E|_V` a morphism of the derived category. Then there are a strictly perfect complex `P'` on
the slice at `V` and a morphism `P' ⟶ E|_V` that is an isomorphism, or an epimorphism, on the
cohomology in each degree in which `φ` is, and an isomorphism if `φ` is. -/
theorem exists_slice_model_of_chart_model
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (V : SmallEtale B S hS X.1)
    (P : CochainComplex
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) ℤ)
    (hP : ∀ j, IsRetractOfFiniteFree
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) (P.X j))
    (a b : ℤ) (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b)
    (φ : (DerivedCategory.Q).obj P ⟶
      (smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E) :
    ∃ P' : CochainComplex (SheafOfModules.{u} ((structureRingSheaf B S hS X).over V)) ℤ,
      IsStrictlyPerfect ((structureRingSheaf B S hS X).over V) P' ∧
      ∃ β : (DerivedCategory.Q).obj P' ⟶
          (SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X) V).mapDerivedCategory.obj
            E,
        (∀ j : ℤ, IsIso ((DerivedCategory.homologyFunctor _ j).map φ) →
          IsIso ((DerivedCategory.homologyFunctor _ j).map β)) ∧
        (∀ j : ℤ, Epi ((DerivedCategory.homologyFunctor _ j).map φ) →
          Epi ((DerivedCategory.homologyFunctor _ j).map β)) ∧
        (IsIso φ → IsIso β) := by
  obtain ⟨K, ⟨eK⟩, ⟨e'⟩⟩ := exists_smallEtaleDerivedModulePullback_chartToSpace_iso_reindex E V
  let Eqv := chartLocalizationModuleEquivalence B S hS X
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C)
  let G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V)) ⥤
      SheafOfModules.{u} ((structureRingSheaf B S hS X).over V) := Eqv.inverse
  have : G.IsEquivalence := Eqv.isEquivalence_inverse
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  let η : SheafOfModules.unit ((structureRingSheaf B S hS X).over V) ≅
      G.obj (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) :=
    Eqv.unitIso.app _ ≪≫ G.mapIso (Iso.refl _)
  let F := sliceToChartModules (B := B) (S := S) (hS := hS) (X := X) V
  let θ : F ⋙ G ≅ 𝟭 (SheafOfModules.{u} ((structureRingSheaf B S hS X).over V)) :=
    Eqv.unitIso.symm
  let c : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅ K :=
    (Functor.mapHomologicalComplexCompIso θ (ComplexShape.up ℤ)).app K ≪≫
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app K
  let e₁ := (G.mapDerivedCategoryFactors.app P).symm
  let e₂ := G.mapDerivedCategory.mapIso e' ≪≫ G.mapDerivedCategoryFactors.app _ ≪≫
    (DerivedCategory.Q).mapIso c ≪≫ eK
  exact ⟨(G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    isStrictlyPerfect_mapHomologicalComplex V G η P hP a b ha hb,
    e₁.hom ≫ G.mapDerivedCategory.map φ ≫ e₂.hom,
    isIso_homologyFunctor_map_comp_mapDerivedCategory_comp G e₁ e₂ φ,
    epi_homologyFunctor_map_comp_mapDerivedCategory_comp G e₁ e₂ φ,
    fun hφ ↦ IsIso.comp_isIso' inferInstance
      (IsIso.comp_isIso' (Functor.map_isIso _ _) inferInstance)⟩

/-- If every étale chart `U` of `X` has an étale covering `{V ⟶ U}` such that the derived pullback
of `E` to each `V` is isomorphic to a bounded complex of direct summands of finite free modules,
then `E` is perfect. -/
theorem isPerfect_of_hasStrictlyPerfectModel_chart
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (h : ∀ U : SmallEtale B S hS X.1,
      ∃ R : Presieve U, Sieve.generate R ∈ SmallEtale.topology B S hS X.1 U ∧
        ∀ ⦃V : SmallEtale B S hS X.1⦄ (g : V ⟶ U), R g →
          HasStrictlyPerfectModel B S hS
            ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E)) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E := by
  refine RingedSite.isPerfect_of_forall_coveringFamily_strictlyPerfect_general
    (smallEtaleRingedSite B S hS X.1 X.2) E fun U ↦ ?_
  obtain ⟨R, hR, hmod⟩ := h U
  refine ⟨R, hR, fun (V : SmallEtale B S hS X.1) g hg ↦ ?_⟩
  obtain ⟨P, hP, ⟨a, b, ha, hb⟩, ⟨e⟩⟩ := hmod g hg
  obtain ⟨P', hP', β, -, -, hβ⟩ := exists_slice_model_of_chart_model E V P hP a b ha hb e.inv
  exact ⟨P', hP', ⟨@asIso _ _ _ _ β (hβ inferInstance)⟩⟩

/-- If every étale chart `U` of `X` has an étale covering `{V ⟶ U}` such that on each `V` a bounded
complex of direct summands of finite free modules maps to the derived pullback of `E`,
isomorphically on the cohomology in degrees `> m` and surjectively in degree `m`, then `E` is
`m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_chart_approximation
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) (m : ℤ)
    (h : ∀ U : SmallEtale B S hS X.1,
      ∃ R : Presieve U, Sieve.generate R ∈ SmallEtale.topology B S hS X.1 U ∧
        ∀ ⦃V : SmallEtale B S hS X.1⦄ (g : V ⟶ U), R g →
          ∃ P : CochainComplex (SheafOfModules.{u}
              (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) ℤ,
            (∀ j, IsRetractOfFiniteFree (SheafOfModules.unit
              (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) (P.X j)) ∧
            (∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b) ∧
            ∃ φ : (DerivedCategory.Q).obj P ⟶
                (smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E,
              (∀ j : ℤ, m < j → IsIso ((DerivedCategory.homologyFunctor _ j).map φ)) ∧
              Epi ((DerivedCategory.homologyFunctor _ m).map φ)) :
    RingedSite.IsPseudoCoherentFrom (smallEtaleRingedSite B S hS X.1 X.2) E m := by
  refine RingedSite.isPseudoCoherentFrom_of_locally_isApproximation
    (smallEtaleRingedSite B S hS X.1 X.2) E m fun U ↦ ?_
  obtain ⟨R, hR, hmod⟩ := h U
  refine ⟨R, hR, fun (V : SmallEtale B S hS X.1) g hg ↦ ?_⟩
  obtain ⟨P, hP, ⟨a, b, ha, hb⟩, φ, hiso, hepi⟩ := hmod g hg
  obtain ⟨P', hP', β, hβi, hβe, -⟩ := exists_slice_model_of_chart_model E V P hP a b ha hb φ
  exact ⟨P', hP', β, fun j hj ↦ hβi j (hiso j hj), hβe m hepi⟩

end AlgebraicGeometry.Space

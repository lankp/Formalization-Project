/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationQcqsPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ApproximationQcqsRestrict
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ChartLocalPerfectness
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Approximation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Excision
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SquareLocality
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.MoreOnAlgebra.DerivedCategory.PerfectApproximation
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# Pseudo-coherent objects on a quasi-compact algebraic space are bounded above

## Main results

* `AlgebraicGeometry.Space.exists_isZero_homology_of_isPseudoCoherentFrom`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u'

/-- The equivalence between modules on the slice at a chart and modules on the chart space takes a
direct summand of a finite free module to a retract of a finite free module. -/
private theorem isRetractOfFiniteFree_sliceToChartModules {B : BigFppfSite.{u'}}
    {S : Scheme.{u'}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
    (V : SmallEtale B S hS X.1) (M : SheafOfModules.{u'} ((structureRingSheaf B S hS X).over V))
    (hM : IsDirectSummandOfFiniteFree ((structureRingSheaf B S hS X).over V) M) :
    IsRetractOfFiniteFree (SheafOfModules.unit
      (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V)))
      ((sliceToChartModules V).obj M) := by
  let Fr := chartModuleSliceReindex B S hS X V
  have : PreservesFiniteLimits Fr := inferInstance
  have : Fr.Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryProducts Fr
    Functor.additive_of_preservesBinaryBiproducts Fr
  obtain ⟨n, i, r, hir⟩ := (isDirectSummandOfFiniteFree_iff_free _ _).1 hM
  let O₁ := SheafOfModules.unit ((structureRingSheaf B S hS X).over V)
  let eb : SheafOfModules.free (R := (structureRingSheaf B S hS X).over V)
      (ULift.{u'} (Fin n)) ≅ ⨁ fun _ : Fin n ↦ O₁ :=
    (Sigma.reindex Equiv.ulift.symm (fun _ : ULift.{u'} (Fin n) ↦ O₁)).symm ≪≫
      (biproduct.isoCoproduct _).symm
  have hret : IsRetractOfFiniteFree O₁ M :=
    ⟨n, i ≫ eb.hom, eb.inv ≫ r, by simp [hir]⟩
  exact IsRetractOfFiniteFree.map (F := Fr)
    ((chartModuleRestrictionSliceIso B S hS X V).symm.app
        (SheafOfModules.unit (structureRingSheaf B S hS X)) ≪≫
      modulePullbackUnitIso B S hS (chartToSpace B S hS X V)) hret

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

/-- The restriction of `𝒪_X`-modules to a chart is computed by restriction to the slice, on derived
categories: `(E|_{slice})` corresponds to `Lj^*E` for a complex `E` of `𝒪_X`-modules. -/
private noncomputable def mapDerivedCategorySliceToChartModulesIso {B : BigFppfSite.{u'}}
    {S : Scheme.{u'}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS} (V : SmallEtale B S hS X.1)
    [PreservesFiniteLimits (sliceToChartModules (B := B) (S := S) (hS := hS) (X := X) V)]
    [PreservesFiniteColimits (sliceToChartModules (B := B) (S := S) (hS := hS) (X := X) V)]
    (E : CochainComplex (SheafOfModules.{u'} (ringedToposStructureRingSheaf B S hS X)) ℤ) :
    (sliceToChartModules (B := B) (S := S) (hS := hS) (X := X) V).mapDerivedCategory.obj
        ((DerivedCategory.Q).obj (((SheafOfModules.overFunctor.{u'} (structureRingSheaf B S hS X)
          V).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) ≅
      (smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj
        ((DerivedCategory.Q).obj E) :=
  (sliceToChartModules V).mapDerivedCategoryFactors.app _ ≪≫
    (DerivedCategory.Q).mapIso (HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (chartModuleRestrictionSliceIso B S hS X V).app (E.X i))
      (fun i j _ ↦ ((chartModuleRestrictionSliceIso B S hS X V).hom.naturality (E.d i j)).symm) :
        ((modulePullback B S hS (chartToSpace B S hS X V)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj E ≅
        ((sliceToChartModules (B := B) (S := S) (hS := hS) (X := X) V).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (((SheafOfModules.overFunctor.{u'} (structureRingSheaf B S hS X)
            V).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)).symm ≪≫
    (smallEtaleDerivedModulePullbackObjQIsoOfIsEtale _ (isEtale_chartToSpace B S hS X V) E).symm

/-- The functor on derived categories that an exact functor `F` induces takes a morphism that is an
isomorphism on cohomology in degrees above `m` and an epimorphism in degree `m` to one with the same
property. -/
private theorem approximatesFrom_mapDerivedCategory_map {C D : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [Category* D] [Abelian D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {P K : DerivedCategory C}
    (β : P ⟶ K) {m : ℤ} (hβ : DerivedCategory.ApproximatesFrom β m) :
    DerivedCategory.ApproximatesFrom (F.mapDerivedCategory.map β) m :=
  have := hβ.2
  ⟨fun j hj ↦ have := hβ.1 j hj
    (F.isIso_homologyFunctor_map_mapDerivedCategory_map_iff β j).2 (Functor.map_isIso F _),
    (NatIso.epi_map_iff (F.mapDerivedCategoryHomologyIso m) β).2 (F.map_epi _)⟩

/-- A functor that preserves zero morphisms takes a complex with finitely many nonzero terms to a
bounded complex. -/
private theorem exists_isStrictlyGE_isStrictlyLE_mapHomologicalComplex {C D : Type*} [Category* C]
    [Abelian C] [Category* D] [Abelian D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (P : CochainComplex C ℤ) (hP : {i | ¬ IsZero (P.X i)}.Finite) :
    ∃ a b : ℤ, CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) a ∧
      CochainComplex.IsStrictlyLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) b := by
  obtain ⟨b, hb⟩ := hP.bddAbove
  obtain ⟨a, ha⟩ := hP.bddBelow
  exact ⟨a, b, (CochainComplex.isStrictlyGE_iff _ a).2 fun i hi ↦
      F.map_isZero (not_not.1 fun h ↦ absurd (ha h) (by lia)),
    (CochainComplex.isStrictlyLE_iff _ b).2 fun i hi ↦
      F.map_isZero (not_not.1 fun h ↦ absurd (hb h) (by lia))⟩

/-- An `m`-pseudo-coherent object has strictly perfect approximations on the chart spaces of an
étale covering of each chart. -/
private theorem exists_chart_approximation {B : BigFppfSite.{u'}}
    {S : Scheme.{u'}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
    (E : DerivedCategory (SheafOfModules.{u'} (ringedToposStructureRingSheaf B S hS X))) (m : ℤ)
    (hE : RingedSite.IsPseudoCoherentFrom (smallEtaleRingedSite B S hS X.1 X.2) E m)
    (U : SmallEtale B S hS X.1) :
    ∃ R : Presieve U, Sieve.generate R ∈ SmallEtale.topology B S hS X.1 U ∧
      ∀ ⦃V : SmallEtale B S hS X.1⦄ (g : V ⟶ U), R g →
        ∃ P : CochainComplex (SheafOfModules.{u'}
            (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) ℤ,
          (∀ j, IsRetractOfFiniteFree (SheafOfModules.unit
            (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) (P.X j)) ∧
          (∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b) ∧
          ∃ φ : (DerivedCategory.Q).obj P ⟶
              (smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E,
            (∀ j : ℤ, m < j → IsIso ((DerivedCategory.homologyFunctor _ j).map φ)) ∧
            Epi ((DerivedCategory.homologyFunctor _ m).map φ) := by
  obtain ⟨E', hE', ⟨eE⟩⟩ := hE
  obtain ⟨R, hR, hP⟩ := hE' U
  refine ⟨R, hR, fun V g hg ↦ ?_⟩
  obtain ⟨P, ⟨hbd, hterm⟩, α, hαi, hαe⟩ := hP g hg
  have : HasSheafify ((SmallEtale.topology B S hS X.1).over V) AddCommGrpCat.{u'} :=
    SmallEtale.instHasSheafifyOver B S hS X.1 _ V
  have : ((SmallEtale.topology B S hS X.1).over V).WEqualsLocallyBijective AddCommGrpCat.{u'} :=
    SmallEtale.instWEqualsLocallyBijectiveOver B S hS X.1 _ V
  have : HasSheafify (SmallEtale.topology B S hS (chartSpace B S hS X V).1) AddCommGrpCat.{u'} :=
    SmallEtale.instHasSheafify B S hS _ _
  have : (SmallEtale.topology B S hS (chartSpace B S hS X V).1).WEqualsLocallyBijective
      AddCommGrpCat.{u'} :=
    SmallEtale.instWEqualsLocallyBijective B S hS _ _
  let P₀ : CochainComplex (SheafOfModules.{u'} ((structureRingSheaf B S hS X).over V)) ℤ := P
  let α₀ : P₀ ⟶ ((SheafOfModules.overFunctor.{u'} (structureRingSheaf B S hS X)
    V).mapHomologicalComplex (ComplexShape.up ℤ)).obj E' := α
  let Fr' := sliceToChartModules (B := B) (S := S) (hS := hS) (X := X) V
  have : PreservesFiniteColimits Fr' := inferInstance
  have hβ : DerivedCategory.ApproximatesFrom ((DerivedCategory.Q).map α₀) m :=
    ⟨fun j hj ↦ (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ j) α₀).2 (hαi j hj),
      (NatIso.epi_map_iff (DerivedCategory.homologyFunctorFactors _ m) α₀).2 hαe⟩
  have hφ := (DerivedCategory.approximatesFrom_iso_comp_iff
    (Fr'.mapDerivedCategoryFactors.app P₀).symm _ m).2
      ((DerivedCategory.approximatesFrom_comp_iso_iff _
        (mapDerivedCategorySliceToChartModulesIso V E' ≪≫
          (smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).mapIso eE) m).2
        (approximatesFrom_mapDerivedCategory_map Fr' _ hβ))
  exact ⟨(Fr'.mapHomologicalComplex (ComplexShape.up ℤ)).obj P₀,
    fun j ↦ isRetractOfFiniteFree_sliceToChartModules V _ (hterm j),
    exists_isStrictlyGE_isStrictlyLE_mapHomologicalComplex Fr' P₀ hbd, _, hφ.1, hφ.2⟩

end AlgebraicGeometry.Space

end

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The support of a module that restricts to zero on the slice at a chart `V` does not meet the
image of `V`. -/
theorem supportOfSheaf_inter_range_eq_empty_of_isZero_over (X : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS X.1 X.2) (V : SmallEtale B S hS X.1)
    (hM : IsZero (M.over (V : (smallEtaleRingedSite B S hS X.1 X.2).C))) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) ∩
      Set.range (pointsMap B S hS _ (chartToSpace B S hS X V).hom) = ∅ := by
  have h0 : IsZero ((etaleModulePullback B S hS (chartToSpace B S hS X V)
      (isEtale_chartToSpace B S hS X V)).obj M) := by
    refine (isZero_etaleModulePullback_chartToSpace_iff B S hS X V M).2 fun W g ↦ ?_
    have hz := (SheafOfModules.evaluation _ (op (Over.mk g))).map_isZero hM
    exact ModuleCat.subsingleton_of_isZero hz
  have hempty := (supportOfSheaf_eq_empty_iff_isZero B S hS (chartSpace B S hS X V) _).2 h0
  rw [supportOfSheaf_chartToSpace] at hempty
  refine Set.eq_empty_of_forall_notMem fun x ⟨hx, y, hy⟩ ↦ ?_
  subst hy
  exact (Set.eq_empty_iff_forall_notMem.mp hempty) y hx

/-- Let the étale chart `a : U₀ ⟶ X` be surjective, and let the sieve that `R` generates cover it.
Then every point of `X` lies in the image of a member of `R`. -/
private theorem exists_mem_range_pointsMap_of_generate_mem_topology {X : AlgebraicSpaces B S hS}
    {C₀ : SmallEtale B S hS X.1} (hC₀ : IsSurjective B S hS C₀.1.hom) {R : Presieve C₀}
    (hR : Sieve.generate R ∈ SmallEtale.topology B S hS X.1 C₀) (x : points B S hS X.1) :
    ∃ (V : SmallEtale B S hS X.1) (h : V ⟶ C₀), R h ∧
      x ∈ Set.range (pointsMap B S hS _ (chartToSpace B S hS X V).hom) := by
  obtain ⟨u, rfl⟩ := hC₀ x
  obtain ⟨V, g, ⟨V', k, h, hh, rfl⟩, w, hw⟩ :=
    (SmallEtale.mem_topology_iff_exists_mem_range B S hS X.1 _).1 hR (pointsToScheme B S hS _ u)
  obtain ⟨w', rfl⟩ := surjective_pointsToScheme B S hS _ w
  refine ⟨V', h, hh, pointsMap B S hS _ (yoneda.map ((SmallEtale.toOver B S hS X.1).map k)) w', ?_⟩
  have hu : pointsMap B S hS _ (yoneda.map ((SmallEtale.toOver B S hS X.1).map (k ≫ h))) w' = u :=
    injective_pointsToScheme B S hS _ (by rw [pointsToScheme_pointsMap_yoneda]; exact hw)
  have hV : V'.1.hom = yoneda.map ((SmallEtale.toOver B S hS X.1).map h) ≫ C₀.1.hom :=
    (CostructuredArrow.w h.hom).symm
  rw [← hu]
  change pointsMap B S hS _ V'.1.hom _ = _
  refine (congrFun (pointsMap_comp B S hS _ (yoneda.map
    ((SmallEtale.toOver B S hS X.1).map k)) V'.1.hom) w').symm.trans (Eq.trans ?_
      (congrFun (pointsMap_comp B S hS _ (yoneda.map
        ((SmallEtale.toOver B S hS X.1).map (k ≫ h))) C₀.1.hom) w'))
  rw [hV, Functor.map_comp, Functor.map_comp, Category.assoc]

/-- The cohomology sheaves of an `m`-pseudo-coherent object on a quasi-compact algebraic space
vanish in all large degrees. -/
theorem exists_isZero_homology_of_isPseudoCoherentFrom (X : AlgebraicSpaces B S hS)
    (hX : IsQuasiCompactSpace B S hS X.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m) :
    ∃ b : ℤ, ∀ j : ℤ, b < j →
      IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) j).obj E) := by
  classical
  let := pointTopology B S hS X.1
  have := compactSpace_points_of_isQuasiCompactSpace B S hS X.2 hX
  obtain ⟨U₀, a, ha_surj, ha_et⟩ := X.2.exists_atlas
  let C₀ : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk a, ha_et⟩
  obtain ⟨R, hR, hbd⟩ := RingedSite.exists_local_isZero_homology_gt
    (smallEtaleRingedSite B S hS X.1 X.2) hE (C₀ : (smallEtaleRingedSite B S hS X.1 X.2).C)
  let I := Σ V : SmallEtale B S hS X.1, {h : V ⟶ C₀ // R h}
  let O : I → Set (points B S hS X.1) := fun i ↦
    Set.range (pointsMap B S hS _ (chartToSpace B S hS X i.1).hom)
  have hO : ∀ i, IsOpen (O i) := fun i ↦
    let := pointTopology B S hS (yoneda.obj i.1.1.left)
    (isOpenMap_pointsMap_of_isEtale B S hS _ (isAlgebraicSpace_yoneda B S hS _) X.2
      ((isEtale_iff_presheaf_of_yoneda B S hS _).2 i.1.2)).isOpen_range
  have hcov : Set.univ ⊆ ⋃ i, O i := fun x _ ↦ by
    obtain ⟨V, h, hh, hx⟩ :=
      exists_mem_range_pointsMap_of_generate_mem_topology B S hS (C₀ := C₀)
        ((presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U₀ a).1 ha_surj) hR x
    exact Set.mem_iUnion.2 ⟨⟨V, h, hh⟩, hx⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover O hO hcov
  choose b hb using fun i : I ↦ hbd i.2.1 i.2.2
  refine ⟨∑ i ∈ F, |b i|, fun j hj ↦ ?_⟩
  refine isZero_of_supportOfSheaf_eq_empty B S hS X _ ?_
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ x))
  have hbi : b i < j := ((le_abs_self (b i)).trans (Finset.single_le_sum (f := fun i ↦ |b i|)
    (fun _ _ ↦ abs_nonneg _) hi)).trans_lt hj
  have hz := hb i j hbi
  have := supportOfSheaf_inter_range_eq_empty_of_isZero_over B S hS X _ i.1 hz
  exact (Set.eq_empty_iff_forall_notMem.mp this) x ⟨hx, hxi⟩

/-- An `m`-pseudo-coherent object has strictly perfect approximations on the chart spaces of an
étale covering of each chart. -/
theorem exists_chart_approximation_of_isPseudoCoherentFrom {X : AlgebraicSpaces B S hS}
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) (m : ℤ)
    (hE : RingedSite.IsPseudoCoherentFrom (smallEtaleRingedSite B S hS X.1 X.2) E m)
    (U : SmallEtale B S hS X.1) :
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
            Epi ((DerivedCategory.homologyFunctor _ m).map φ) :=
  exists_chart_approximation E m hE U

/-- Composing an approximation from `m` with an isomorphism of the target is an approximation
from `m`. -/
theorem _root_.DerivedCategory.ApproximatesFrom.comp_iso {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {P K K' : DerivedCategory C} (φ : P ⟶ K) (e : K ≅ K') (m : ℤ)
    (h : DerivedCategory.ApproximatesFrom φ m) :
    DerivedCategory.ApproximatesFrom (φ ≫ e.hom) m := by
  exact (DerivedCategory.approximatesFrom_comp_iso_iff φ e m).2 h

end AlgebraicGeometry.Space

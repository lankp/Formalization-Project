/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleSliceComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# The derived pullback along an étale morphism, and strictly perfect models

Let $f \colon X \to Y$ be a morphism of algebraic spaces. If $f$ is étale, or for a bounded above
complex of flat modules, $Lf^*$ is the pullback of complexes. Perfect objects of $D(\mathcal O_X)$
are given by strictly perfect complexes on the charts of an étale covering.

## Main definitions

* `AlgebraicGeometry.Space.HasStrictlyPerfectModel`: the objects of $D(\mathcal O_Y)$ isomorphic to
  a bounded complex of retracts of finite free modules.

## Main results

* `AlgebraicGeometry.Space.nonempty_smallEtaleDerivedModulePullback_obj_Q_iso_modulePullback`: the
  derived pullback of a bounded above complex of flat modules.
* `AlgebraicGeometry.Space.exists_hasStrictlyPerfectModel_chart_of_isPerfect`: perfect objects have
  strictly perfect models locally.

## References

* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- For $f$ étale, $Lf^*$ of a complex of modules is its pullback. -/
def smallEtaleDerivedModulePullbackObjQIsoOfIsEtale (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ) :
    (smallEtaleDerivedModulePullback B S hS f).obj ((DerivedCategory.Q).obj K) ≅
      (DerivedCategory.Q).obj
        (((modulePullback B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  haveI := etaleModulePullback_additive B S hS f hf
  haveI := preservesFiniteLimits_etaleModulePullback B S hS f hf
  haveI := preservesFiniteColimits_etaleModulePullback B S hS f hf
  (smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).app _ ≪≫
    (etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategoryFactors.app K ≪≫
    (DerivedCategory.Q).mapIso ((NatIso.mapHomologicalComplex
      (modulePullbackIsoEtaleModulePullback B S hS f hf).symm (ComplexShape.up ℤ)).app K)

/-- For $f$ étale, the cohomology sheaves of $Lf^*K$ are the pullbacks of those of $K$. -/
def smallEtaleDerivedModulePullbackHomologyIsoOfIsEtale (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) (j : ℤ) :
    (DerivedCategory.homologyFunctor (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
        j).obj ((smallEtaleDerivedModulePullback B S hS f).obj K) ≅
      (modulePullback B S hS f).obj ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) j).obj K) :=
  haveI := etaleModulePullback_additive B S hS f hf
  haveI := preservesFiniteLimits_etaleModulePullback B S hS f hf
  haveI := preservesFiniteColimits_etaleModulePullback B S hS f hf
  (DerivedCategory.homologyFunctor (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
      j).mapIso ((smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).app K) ≪≫
    ((etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategoryHomologyIso j).app K ≪≫
    (modulePullbackIsoEtaleModulePullback B S hS f hf).symm.app _

/-- The derived pullback of a bounded above complex of flat modules is its pullback. -/
theorem nonempty_smallEtaleDerivedModulePullback_obj_Q_iso_modulePullback (f : X ⟶ Y)
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ) (n : ℤ)
    [K.IsStrictlyLE n]
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) (K.X i)) :
    Nonempty ((smallEtaleDerivedModulePullback B S hS f).obj ((DerivedCategory.Q).obj K) ≅
      (DerivedCategory.Q).obj
        (((modulePullback B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
  obtain ⟨e⟩ := nonempty_smallEtaleDerivedModulePullback_obj_Q_iso f K n hflat
  let F := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f).toModulesHom
  let G : type_of% F := modulePullback B S hS f
  have : G.Additive := modulePullback_additive f
  exact ⟨e ≪≫ (DerivedCategory.Q).mapIso ((NatIso.mapHomologicalComplex (F := F) (G := G)
    (pullbackModulesIsoModulePullback B S hS f) (ComplexShape.up ℤ)).app K)⟩

variable (B S hS) in
/-- An object of $D(\mathcal O_Y)$ has a strictly perfect model if it is isomorphic to a bounded
complex of retracts of finite free modules. -/
def HasStrictlyPerfectModel {Y : AlgebraicSpaces B S hS}
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) : Prop :=
  ∃ P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ,
    (∀ j, IsRetractOfFiniteFree (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y))
      (P.X j)) ∧
    (∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b) ∧
    Nonempty (K ≅ (DerivedCategory.Q).obj P)

/-- If $K$ has a strictly perfect model, so has $Lf^*K$. -/
theorem HasStrictlyPerfectModel.smallEtaleDerivedModulePullback_obj (f : X ⟶ Y)
    {K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    (hK : HasStrictlyPerfectModel B S hS K) :
    HasStrictlyPerfectModel B S hS ((smallEtaleDerivedModulePullback B S hS f).obj K) := by
  obtain ⟨P, hP, ⟨a, b, ha, hb⟩, ⟨e⟩⟩ := hK
  let F := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f).toModulesHom
  let G : type_of% F := modulePullback B S hS f
  have : G.Additive := modulePullback_additive f
  obtain ⟨e'⟩ := nonempty_smallEtaleDerivedModulePullback_obj_Q_iso_modulePullback f P b
    (fun i ↦ isFlat_of_isRetractOfFiniteFree B S hS _ (hP i))
  refine ⟨(G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    fun j ↦ IsRetractOfFiniteFree.map (F := modulePullback B S hS f)
      (modulePullbackUnitIso B S hS f) (hP j), ⟨a, b, inferInstance, inferInstance⟩,
    ⟨(smallEtaleDerivedModulePullback B S hS f).mapIso e ≪≫ e'⟩⟩

/-- An object isomorphic to one with a strictly perfect model has a strictly perfect model. -/
theorem HasStrictlyPerfectModel.of_iso
    {K K' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    (hK : HasStrictlyPerfectModel B S hS K) (e : K ≅ K') :
    HasStrictlyPerfectModel B S hS K' := by
  obtain ⟨P, hP, hb, ⟨e'⟩⟩ := hK
  exact ⟨P, hP, hb, ⟨e.symm ≪≫ e'⟩⟩

/-- For a morphism $V' \to V$ of étale charts, if $E|_V$ has a strictly perfect model, so has
$E|_{V'}$. -/
theorem HasStrictlyPerfectModel.chartRestriction
    {E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))}
    {V V' : SmallEtale B S hS X.1} (k : V' ⟶ V)
    (hV : HasStrictlyPerfectModel B S hS
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E)) :
    HasStrictlyPerfectModel B S hS
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V')).obj E) :=
  (hV.smallEtaleDerivedModulePullback_obj (chartMap B S hS X k)).of_iso
    ((smallEtaleDerivedModulePullbackCompIso B S hS (chartMap B S hS X k)
        (chartToSpace B S hS X V)).app E ≪≫
      (smallEtaleDerivedModulePullbackCongr B S hS
        (chartMap_comp_chartToSpace B S hS X k)).app E)

/-- Let $V$ be an étale chart of $X$ and $P$ a direct summand of a finite free module on the slice
of the small étale site of $X$ over $V$. The module on $V$ which corresponds to $P$ is a retract of
a finite free module. -/
private theorem isRetractOfFiniteFree_chartModuleSliceReindex_obj (V : SmallEtale B S hS X.1)
    {P : SheafOfModules.{u} ((structureRingSheaf B S hS X).over V)}
    (hP : IsDirectSummandOfFiniteFree ((structureRingSheaf B S hS X).over V) P)
    [(chartModuleSliceReindex B S hS X V).Additive] :
    IsRetractOfFiniteFree
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V)))
      ((chartModuleSliceReindex B S hS X V).obj P) := by
  obtain ⟨n, i, r, hir⟩ := (isDirectSummandOfFiniteFree_iff_free _ _).1 hP
  let O := SheafOfModules.unit ((structureRingSheaf B S hS X).over V)
  let e : SheafOfModules.free (R := (structureRingSheaf B S hS X).over V)
      (ULift.{u} (Fin n)) ≅ ⨁ fun _ : Fin n ↦ O :=
    (Sigma.reindex Equiv.ulift.symm (fun _ : ULift.{u} (Fin n) ↦ O)).symm ≪≫
      (biproduct.isoCoproduct _).symm
  have h : IsRetractOfFiniteFree O P := ⟨n, i ≫ e.hom, e.inv ≫ r, by simp [hir]⟩
  exact IsRetractOfFiniteFree.map (F := chartModuleSliceReindex B S hS X V)
    ((chartModuleRestrictionSliceIso B S hS X V).symm.app
        (SheafOfModules.unit (structureRingSheaf B S hS X)) ≪≫
      modulePullbackUnitIso B S hS (chartToSpace B S hS X V)) h

/-- Let $V$ be an étale chart of $X$. The pullback of a complex of modules to $V$ is its restriction
to the slice of the small étale site over $V$. -/
private def modulePullbackComplexSliceIso (V : SmallEtale B S hS X.1)
    [(chartModuleSliceReindex B S hS X V).Additive]
    (E : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) :
    ((modulePullback B S hS (chartToSpace B S hS X V)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E ≅
      ((chartModuleSliceReindex B S hS X V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X) V).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj E) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (chartModuleRestrictionSliceIso B S hS X V).app (E.X i))
    (fun i j _ ↦ ((chartModuleRestrictionSliceIso B S hS X V).hom.naturality (E.d i j)).symm)

/-- A perfect object of $D(\mathcal O_X)$ has a strictly perfect model on the charts of an étale
covering of every étale chart ([Stacks, Tag 08G5]). -/
theorem exists_hasStrictlyPerfectModel_chart_of_isPerfect
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (U : SmallEtale B S hS X.1) :
    ∃ R : Presieve U, Sieve.generate R ∈ SmallEtale.topology B S hS X.1 U ∧
      ∀ ⦃V : SmallEtale B S hS X.1⦄ (g : V ⟶ U), R g →
        HasStrictlyPerfectModel B S hS
          ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E) := by
  obtain ⟨E', hE', ⟨eE⟩⟩ := hE
  obtain ⟨R, hR, hP⟩ := hE' U
  refine ⟨R, hR, fun V g hg ↦ ?_⟩
  obtain ⟨P, ⟨hbd, hterm⟩, q, hq⟩ := hP g hg
  let E₀ : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ := E'
  have eE₀ : (DerivedCategory.Q).obj E₀ ≅ E := eE
  let O := SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X) V
  let P₀ : CochainComplex (SheafOfModules.{u} ((structureRingSheaf B S hS X).over V)) ℤ := P
  let q₀ : P₀ ⟶ (O.mapHomologicalComplex (ComplexShape.up ℤ)).obj E₀ := q
  have hq₀ : QuasiIso q₀ := hq
  let Fr := chartModuleSliceReindex B S hS X V
  have : PreservesFiniteLimits Fr := inferInstance
  have : Fr.Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryProducts Fr
    Functor.additive_of_preservesBinaryBiproducts Fr
  have : PreservesFiniteColimits Fr := inferInstance
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _
    ((Fr.mapHomologicalComplex (ComplexShape.up ℤ)).map q₀)).2 inferInstance
  obtain ⟨⟨b, hb⟩, a, ha⟩ := And.intro hbd.bddAbove hbd.bddBelow
  refine ⟨(Fr.mapHomologicalComplex (ComplexShape.up ℤ)).obj P₀,
    fun j ↦ isRetractOfFiniteFree_chartModuleSliceReindex_obj V (hterm j),
    ⟨a, b, (CochainComplex.isStrictlyGE_iff _ a).2 fun i hi ↦
        Fr.map_isZero (by_contra fun h ↦ (ha h).not_gt hi),
      (CochainComplex.isStrictlyLE_iff _ b).2 fun i hi ↦
        Fr.map_isZero (by_contra fun h ↦ (hb h).not_gt hi)⟩,
    ⟨(smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).mapIso eE₀.symm ≪≫
      smallEtaleDerivedModulePullbackObjQIsoOfIsEtale _ (isEtale_chartToSpace B S hS X V) E₀ ≪≫
      (DerivedCategory.Q).mapIso (modulePullbackComplexSliceIso V E₀) ≪≫
      (asIso ((DerivedCategory.Q).map
        ((Fr.mapHomologicalComplex (ComplexShape.up ℤ)).map q₀))).symm⟩⟩

end AlgebraicGeometry.Space

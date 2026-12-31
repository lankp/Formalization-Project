/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationQcqsRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ChartLocalPerfectness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ExtensionByZeroConservative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection

/-!
# Perfectness is local for étale coverings

## Main results

* `AlgebraicGeometry.Space.isPerfect_of_forall_isPerfect_etaleRestrict`: an object of `D(𝒪_X)` is
  perfect if its restrictions along étale morphisms that cover `X` are perfect.
* `AlgebraicGeometry.Space.exists_chart_lift_of_isEtale`: for `Y ⟶ X` étale, a point of a chart of
  `X` over the image of a point of `Y` comes from a chart of `Y`.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Restrict

variable {X Y : AlgebraicSpaces B S hS}

/-- An object isomorphic to a perfect object of `D(𝒪_X)` is perfect. -/
theorem isPerfect_of_iso {E E' : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E) (e : E ≅ E') :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E' := by
  obtain ⟨K, hK, ⟨e'⟩⟩ := hE
  exact ⟨K, hK, ⟨e' ≪≫ e⟩⟩

open ZeroObject in
/-- A zero object of `D(𝒪_X)` is perfect. -/
theorem isPerfect_of_isZero {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (hE : IsZero E) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E := by
  refine isPerfect_of_hasStrictlyPerfectModel_chart _ fun U ↦ ⟨⊤, by simp, fun V _ _ ↦ ?_⟩
  have h0 : ∀ i, IsZero ((0 : CochainComplex (SheafOfModules.{u}
      (ringedToposStructureRingSheaf B S hS (chartSpace B S hS X V))) ℤ).X i) := fun i ↦
    (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
  refine ⟨0, fun j ↦ ⟨0, 0, 0, (h0 j).eq_of_src _ _⟩, ⟨0, 0, ?_, ?_⟩, ⟨?_⟩⟩
  · exact (CochainComplex.isStrictlyGE_iff _ 0).2 fun i _ ↦ h0 i
  · exact (CochainComplex.isStrictlyLE_iff _ 0).2 fun i _ ↦ h0 i
  · exact IsZero.iso (Functor.map_isZero _ hE) (Functor.map_isZero _ (isZero_zero _))

/-- Let `f : Y ⟶ X` be étale, `U` a chart of `X`, and `u` a point of `U` with the same image in `X`
as a point `y` of `Y`. Then there are a chart `V` of `Y` and a morphism `V ⟶ U` over `X` with `u` in
its image. -/
theorem exists_chart_lift_of_isEtale (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (U : SmallEtale B S hS X.1) (u : points B S hS (yoneda.obj U.1.left))
    (y : points B S hS Y.1)
    (hy : pointsMap B S hS _ U.1.hom u = pointsMap B S hS Y.1 f.hom y) :
    ∃ (V : SmallEtale B S hS Y.1) (p : V.1.left ⟶ U.1.left),
      yoneda.map p ≫ U.1.hom = V.1.hom ≫ f.hom ∧
        pointsToScheme B S hS U.1.left u ∈
          Set.range ((BigFppfOver.toScheme B S hS).map p) := by
  have sq := IsPullback.of_hasPullback U.1.hom f.hom
  obtain ⟨q, hq1, -⟩ := exists_points_of_isPullback B S hS sq u y hy
  have hU : IsEtale B S hS U.1.hom := (isEtale_iff_presheaf_of_yoneda B S hS _).2 U.2
  have hQ : IsAlgebraicSpace B S hS (pullback U.1.hom f.hom) :=
    isAlgebraicSpace_pullback B S hS _ _ (isAlgebraicSpace_yoneda B S hS _) Y.2 X.2
  have hfst : IsEtale B S hS (pullback.fst U.1.hom f.hom) := by
    have h := isEtale_pullback_snd B S hS (isAlgebraicSpace_yoneda B S hS _) X.2 Y.2
      f.hom U.1.hom hf
    have e : pullback.fst U.1.hom f.hom =
        (pullbackSymmetry U.1.hom f.hom).hom ≫ pullback.snd f.hom U.1.hom := by simp
    rw [e]
    exact isEtale_comp B S hS (isEtale_of_isIso B S hS _) h
  have hsnd : IsEtale B S hS (pullback.snd U.1.hom f.hom) :=
    isEtale_pullback_snd B S hS Y.2 X.2 (isAlgebraicSpace_yoneda B S hS _) U.1.hom f.hom hU
  obtain ⟨A, a, w, ha, hw, -, -⟩ :=
    exists_etale_scheme_chart_through_point B S hS hQ (pullback.fst U.1.hom f.hom) hfst q
  have hV : IsEtaleChart B S hS Y.1 (CostructuredArrow.mk (a ≫ pullback.snd U.1.hom f.hom)) :=
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_comp B S hS ha hsnd)
  refine ⟨⟨CostructuredArrow.mk (a ≫ pullback.snd U.1.hom f.hom), hV⟩,
    yoneda.preimage (a ≫ pullback.fst U.1.hom f.hom), ?_, ?_⟩
  · rw [Functor.map_preimage]
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)
  · refine ⟨pointsToScheme B S hS A w, (pointsToScheme_pointsMap_yoneda B S hS _ w).symm.trans
      (congrArg _ ?_)⟩
    rw [Functor.map_preimage, pointsMap_comp]
    exact (congrArg _ hw).trans hq1

/-- Let `f : Y ⟶ X` be étale, `U` a chart of `X`, `u` a point of `U` with the same image in `X` as a
point `y` of `Y`, and `E` an object of `D(𝒪_X)` with perfect restriction to `Y`. Then there is a
morphism `W ⟶ U` of charts with `u` in its image such that the derived pullback of `E` to `W` is
isomorphic to a strictly perfect complex. -/
private theorem exists_hasStrictlyPerfectModel_chart_of_isEtale (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategory.obj E))
    (U : SmallEtale B S hS X.1) (u : points B S hS (yoneda.obj U.1.left)) (y : points B S hS Y.1)
    (hy : pointsMap B S hS _ U.1.hom u = pointsMap B S hS Y.1 f.hom y) :
    ∃ (W : SmallEtale B S hS X.1) (g : W ⟶ U),
      HasStrictlyPerfectModel B S hS
        ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X W)).obj E) ∧
      pointsToScheme B S hS U.1.left u ∈ Set.range
        ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map g)) := by
  obtain ⟨V, p, hp, w, hw⟩ := exists_chart_lift_of_isEtale B S hS f hf U u y hy
  obtain ⟨R, hR, hR'⟩ := exists_hasStrictlyPerfectModel_chart_of_isPerfect _
    (isPerfect_of_iso B S hS hE
      ((smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).app E).symm) V
  obtain ⟨W', m, ⟨W, m', m'', hm'', rfl⟩, w', hw'⟩ :=
    (SmallEtale.mem_topology_iff_exists_mem_range B S hS Y.1 _).1 hR w
  have hm : yoneda.map ((SmallEtale.toOver B S hS Y.1).map m'') ≫ V.1.hom = W.1.hom :=
    CostructuredArrow.w m''.hom
  let g : (smallEtalePostcomp B S hS f hf).obj W ⟶ U := ObjectProperty.homMk
    (CostructuredArrow.homMk ((SmallEtale.toOver B S hS Y.1).map m'' ≫ p) (by
      change yoneda.map (_ ≫ p) ≫ U.1.hom = W.1.hom ≫ f.hom
      rw [Functor.map_comp, Category.assoc, hp, ← Category.assoc, hm]))
  refine ⟨_, g, (hR' m'' hm'').of_iso
      ((smallEtaleDerivedModulePullbackCompIso B S hS (chartToSpace B S hS Y W) f).app E),
    (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Y.1).map m') w', ?_⟩
  change (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Y.1).map m'' ≫ p) _ = _
  rw [← hw, ← hw', Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]

/-- An object `E` of `D(𝒪_X)` is perfect if its restrictions along étale morphisms `Y_i ⟶ X` whose
images cover `X` are perfect. -/
theorem isPerfect_of_forall_isPerfect_etaleRestrict {ι : Type*} (Y : ι → AlgebraicSpaces B S hS)
    (f : ∀ i, Y i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)
    (hsurj : ∀ x : points B S hS X.1, ∃ i, ∃ y : points B S hS (Y i).1,
      pointsMap B S hS _ (f i).hom y = x)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : ∀ i, (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).IsPerfect
      ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).mapDerivedCategory.obj E)) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E := by
  refine isPerfect_of_hasStrictlyPerfectModel_chart _ fun U ↦ ?_
  let R : Presieve U := fun V _ ↦ HasStrictlyPerfectModel B S hS
    ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X V)).obj E)
  refine ⟨R, ?_, fun V g hg ↦ hg⟩
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro z
  obtain ⟨u, rfl⟩ := surjective_pointsToScheme B S hS U.1.left z
  obtain ⟨i, y, hy⟩ := hsurj (pointsMap B S hS _ U.1.hom u)
  obtain ⟨W, g, hW, w, hw⟩ :=
    exists_hasStrictlyPerfectModel_chart_of_isEtale B S hS (f i) (hf i) E (hE i) U u y hy.symm
  exact ⟨W, g, Sieve.le_generate R _ _ hW, w, hw⟩

end Restrict

end AlgebraicGeometry.Space

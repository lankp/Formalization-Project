/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Charts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleChartsAtPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.LocalRingDepth
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOverField
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedDepth
public import TopicsForDerivedCategoriesInGeometry.Duality.DualizingSupport

/-!
# The dualizing complex and the depth at a closed point

Let `f : X ⟶ Spec k` be a proper morphism from an algebraic space to the spectrum of a field.  At a
closed point `x` the top degree of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is
$-\operatorname{depth}_x(X)$: on an affine étale chart the complex is a dualizing complex normalized
at the closed points.

## Main results

* `DCAG.Duality.exists_depth_stalk_eq_and_isGreatest`: the statement for a scheme.
* `DCAG.Duality.exists_localRingDepth_eq_and_supAt_upperShriek_eq`: the statement
  above.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Theorem 5.2.
* [GL26, Lemma 2.21]
* [GL26b, Lemma 3.2]
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A7U, 0AWL, 0AWR.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)

namespace DCAG.Duality

open DCAG.IntegralTransform
open DCAG.AlgebraicSpace

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Isomorphic objects with quasi-coherent cohomology have nonzero cohomology at a point of a scheme
in the same degrees. -/
theorem isZero_cohomologyStalk_iff_of_iso {U : BigFppfOver B S hS}
    {K K' : D B S hS (yonedaSpace B S hS U)} (e : K ≅ K') (hK : Dqc _ K) (hK' : Dqc _ K')
    (i : ℤ) (u : (BigFppfOver.toScheme B S hS).obj U) :
    IsZero (cohomologyStalk K i u) ↔ IsZero (cohomologyStalk K' i u) := by
  rw [isZero_cohomologyStalk_iff hK, isZero_cohomologyStalk_iff hK', cohomologyDegrees_eq_of_iso e]

/-- Let `U` be a scheme, `M` an object of $D_{\operatorname{QCoh}}(\mathcal{O}_U)$ and `E` a complex
which represents `M`.  The object of $D_{\operatorname{qc}}(h_U)$ which corresponds to `M` has
nonzero cohomology at a point `u` in the degrees in which the complex of stalks $E_u$ has. -/
theorem isZero_cohomologyStalk_functor_obj_iff {U : BigFppfOver B S hS}
    (M : @DCAG.Duality.quasiCoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj U)
      (Scheme.Modules.hasDerivedCategory _))
    (E : CochainComplex ((BigFppfOver.toScheme B S hS).obj U).Modules ℤ)
    (eE : (@DerivedCategory.Q _ _ _ (Scheme.Modules.hasDerivedCategory _)).obj E ≅ M.obj) (i : ℤ)
    (u : (BigFppfOver.toScheme B S hS).obj U) :
    IsZero (cohomologyStalk
        ((representedDualityQuasicoherentDerivedEquivalence B S hS U).functor.obj M).obj i u) ↔
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        (DCAG.Duality.derivedStalkOfComplex u E)) := by
  let U₀ := (BigFppfOver.toScheme B S hS).obj U
  let c := DCAG.DerivedModel.schemeModulesComparison U₀
  let e : c.inverse.obj M.obj ≅ DerivedCategory.Q.obj E :=
    c.inverse.mapIso (eE.symm ≪≫ (Scheme.Modules.derivedModelEquivCompQIso U₀).symm.app E ≪≫
      (Scheme.Modules.schemeModulesComparisonFunctorIso U₀).symm.app _) ≪≫
      c.unitIso.symm.app _
  have hq (i : ℤ) : ((DerivedCategory.homologyFunctor U₀.Modules i).obj
      (c.inverse.obj M.obj)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((DCAG.DerivedModel.grothendieckModelEquivHomologyIso U₀.Modules i).symm.app _ ≪≫
        (@DerivedCategory.homologyFunctor U₀.Modules _ _
          (Scheme.Modules.hasDerivedCategory _) i).mapIso (c.counitIso.app M.obj)).symm
      (M.property i)
  exact isZero_cohomologyStalk_iff_derivedStalk (representedDualityFunctorObjIso U M) hq E e.symm
    i u

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {X : AlgebraicSpaces B S hS} {f : X ⟶ AlgebraicSpace.fieldSpace hS hk σ}

/-- Let `g : U ⟶ Spec k` be a separated morphism of finite type from a scheme, with underlying
morphism of schemes `p`, and `E` a complex which represents
$p^!\mathcal{O}_{\operatorname{Spec}(k)}$. Then $g^!\mathcal{O}_{\operatorname{Spec}(k)}$ has
nonzero cohomology at a point `u` in the degrees in which the complex of stalks $E_u$ has. -/
theorem isZero_cohomologyStalk_upperShriek_iff {U : BigFppfOver B S hS}
    (g : U ⟶ AlgebraicSpace.fieldObject hS hk σ)
    (p : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [AlgebraicGeometry.IsSeparated p]
    [LocallyOfFiniteType p] [QuasiCompact p] (hp : (BigFppfOver.toScheme B S hS).map g = p)
    (j : CompactificationOf (Over.mk p)) (c : Compactification (representedSpaceMap B S hS g))
    (E : CochainComplex ((BigFppfOver.toScheme B S hS).obj U).Modules ℤ)
    (eE : (@DerivedCategory.Q _ _ _ (Scheme.Modules.hasDerivedCategory _)).obj E ≅
      ((DCAG.Duality.schemeShriek (DCAG.Duality.ftsHomToBase p) j).obj
        (DCAG.Duality.DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj) (i : ℤ)
    (u : (BigFppfOver.toScheme B S hS).obj U) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    IsZero (cohomologyStalk ((upperShriek c hk'.1 hk'.2.1).obj
        (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj i u) ↔
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        (DCAG.Duality.derivedStalkOfComplex u E)) := by
  intro hk'
  subst hp
  have : AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g) := ‹_›
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) := ‹_›
  have : QuasiCompact ((BigFppfOver.toScheme B S hS).map g) := ‹_›
  have hN : AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of k)))
  obtain ⟨e⟩ := nonempty_representedShriek_iso g j c
  let e' := (e.app _ ≪≫ (upperShriek c hk'.1 hk'.2.1).mapIso
    (C1764Prereq.representedDualityStructureSheafIso (AlgebraicSpace.fieldObject hS hk σ)))
  exact (isZero_cohomologyStalk_iff_of_iso ((ObjectProperty.ι _).mapIso e')
    (ObjectProperty.FullSubcategory.property _) (ObjectProperty.FullSubcategory.property _) i
    u).symm.trans (isZero_cohomologyStalk_functor_obj_iff _ E eE i u)

/-- **The dualizing complex of a scheme over a field at a closed point.**  Let `g : U ⟶ Spec k` be a
separated morphism of finite type from a scheme and `u` a closed point of `U`.  The largest degree
in which $g^!\mathcal{O}_{\operatorname{Spec}(k)}$ has nonzero cohomology at `u` is
$-\operatorname{depth}(\mathcal{O}_{U,u})$. -/
theorem exists_depth_stalk_eq_and_isGreatest {U : BigFppfOver B S hS}
    (g : U ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g)]
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g)]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map g)]
    (c : Compactification (representedSpaceMap B S hS g))
    {u : (BigFppfOver.toScheme B S hS).obj U}
    (hu : IsClosed ({u} : Set ((BigFppfOver.toScheme B S hS).obj U))) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    ∃ δ : ℕ, Module.depth (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)
        (IsLocalRing.maximalIdeal _) (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) = δ ∧
      IsGreatest {i | ¬ IsZero (cohomologyStalk ((upperShriek c hk'.1 hk'.2.1).obj
        (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj i u)} (-δ) := by
  intro hk'
  let p : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k) := (BigFppfOver.toScheme B S hS).map g
  have : AlgebraicGeometry.IsSeparated p := ‹_›
  have : LocallyOfFiniteType p := ‹_›
  have : QuasiCompact p := ‹_›
  have := (DCAG.Duality.isFiniteTypeOverNoetherian_of_field p).source_noetherian
  let j := DCAG.Duality.nagataCompactification p (DCAG.Duality.isShriekable_of_field p)
  let M := (DCAG.Duality.schemeShriek (DCAG.Duality.ftsHomToBase p) j).obj
    (DCAG.Duality.DerivedPushforward.derivedStructureSheaf (Spec (.of k)))
  obtain ⟨E, ⟨eE⟩⟩ : ∃ E, Nonempty ((@DerivedCategory.Q _ _ _
      (Scheme.Modules.hasDerivedCategory _)).obj E ≅ M.obj) :=
    ⟨_, ⟨(@DerivedCategory.Q _ _ _ (Scheme.Modules.hasDerivedCategory _)).objObjPreimageIso M.obj⟩⟩
  have hn := DCAG.Duality.isNormalizedDualizingComplex_derivedStalk_upperShriek_of_field p hu E eE
  obtain ⟨δ, hδ, h⟩ := hn.exists_depth_eq_and_isGreatest
  refine ⟨δ, hδ, ?_⟩
  convert h using 1
  ext i
  exact (isZero_cohomologyStalk_upperShriek_iff g p rfl j c E eE i u).not

/-- Let `φ : U ⟶ Spec k` be a morphism of finite type from an affine scheme and `u` a closed point
of `U`.  The largest degree in which $\varphi^!\mathcal{O}_{\operatorname{Spec}(k)}$ has nonzero
cohomology at `u` is $-\operatorname{depth}(\mathcal{O}_{U,u})$. -/
theorem exists_depth_stalk_eq_and_isGreatest_of_isAffine {U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    {φ : yonedaSpace B S hS U ⟶ AlgebraicSpace.fieldSpace hS hk σ}
    (hφ : IsFiniteType B S hS φ.hom) (c : Compactification φ)
    {u : (BigFppfOver.toScheme B S hS).obj U}
    (hu : IsClosed ({u} : Set ((BigFppfOver.toScheme B S hS).obj U))) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    ∃ δ : ℕ, Module.depth (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)
        (IsLocalRing.maximalIdeal _) (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) = δ ∧
      IsGreatest {i | ¬ IsZero (cohomologyStalk ((upperShriek c hk'.1 hk'.2.1).obj
        (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj i u)} (-δ) := by
  obtain ⟨g, rfl⟩ : ∃ g : U ⟶ AlgebraicSpace.fieldObject hS hk σ,
      (ObjectProperty.homMk (yoneda.map g) : yonedaSpace B S hS U ⟶
        AlgebraicSpace.fieldSpace hS hk σ) = φ :=
    ⟨yoneda.preimage φ.hom, ObjectProperty.hom_ext _ (yoneda.map_preimage _)⟩
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) :=
    (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      isEtaleLocalOnSourceAndTarget_locallyOfFiniteType g).1 hφ.1
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
    inferInstanceAs (IsAffine (Spec (.of k)))
  have : AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g) := inferInstance
  exact exists_depth_stalk_eq_and_isGreatest g c hu

/-- **The top degree of the dualizing complex at a closed point is minus the depth** ([Lan26k,
Theorem 5.2, proof]).  Let `f : X ⟶ Spec k` be proper and `x` a closed point of `X`.  Then
$\operatorname{depth}_x(X)$ is finite and
$\operatorname{sup}_x(f^!\mathcal{O}_{\operatorname{Spec}(k)}) = -\operatorname{depth}_x(X)$. -/
theorem exists_localRingDepth_eq_and_supAt_upperShriek_eq (hf : IsProperHom f)
    (c : Compactification f) {x : Pts X} (hx : IsClosedPt x) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    ∃ δ : ℕ, AlgebraicGeometry.Space.localRingDepth B S hS x = δ ∧
      supAt ((upperShriek c hk'.1 hk'.2.1).obj
        (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj x =
        -δ := by
  intro hk'
  obtain ⟨hd, -, -⟩ := isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf
  obtain ⟨U, a, u, hU, ha, hu⟩ := exists_isAffine_isEtale_chartPoint x
  have ha' := (isEtale_iff_presheaf_of_yoneda B S hS _).1 ha
  obtain ⟨hX, -, -, hUsep, hUft⟩ :=
    isSeparated_and_isFiniteType_comp_of_isEtale hf.1 hf.2.1 hU ha
  obtain ⟨c'⟩ := nonempty_compactification (a ≫ f) hk'.1 hk'.2.1 hUsep hUft
  obtain ⟨e⟩ := nonempty_pull_upperShriek_fieldSpace_iso hf.1 hf.2.1 c hU ha c'
  have hcl := isClosed_singleton_of_chartPoint hd ha' hu hx
  obtain ⟨δ, hδ, h⟩ := exists_depth_stalk_eq_and_isGreatest_of_isAffine hUft c' hcl
  refine ⟨δ, (localRingDepth_eq_of_chartPoint X.2 hX.2.2 ha' hu).trans hδ, ?_⟩
  have hω :=
    ((upperShriek c hk'.1 hk'.2.1).obj
      (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).property
  rw [supAt_eq_sSup]
  refine Eq.trans (congrArg sSup (Set.ext fun i ↦ ?_)) h.csSup_eq
  exact (mem_cohomologyDegrees_iff ha hu hω i).trans (isZero_cohomologyStalk_iff_of_iso e
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS a _ hω)
    (ObjectProperty.FullSubcategory.property _) i u).not

end DCAG.Duality

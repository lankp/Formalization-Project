/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/PrescribedLowCohomologyFieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.AlgebraicCurves.PrescribedLowCohomologyBaseChange
public import SchemeTheory.PicardSchemesOfCurves.Degree.Relative
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.Varieties.Curve.DegreeFieldExtension
import Preliminaries.CommutativeAlgebra.Spectrum.Prime.IrreducibleFibres
import SchemeTheory.Descent.GermSourceAndTarget.Flat
import SchemeTheory.Descent.LocalProperties.Regular
import SchemeTheory.Descent.SchemeProperty.Regular
import SchemeTheory.LimitsOfSchemes.IntegralFamily
import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.EtaleLocalStructure
import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricComponentCountConstructible
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
import SchemeTheory.MorphismsOfSchemes.GeometricComponents
import SchemeTheory.MorphismsOfSchemes.Open.OverField
import SchemeTheory.PicardSchemesOfCurves.Curves.BaseChangeTwistLowCohomology
import SchemeTheory.Schemes.IdealSheafComapPullback
import SchemeTheory.Varieties.AmpleDegreeCriterion.CurveAmple
import SchemeTheory.Varieties.Curves.LargeDegreeVanishing
import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed
import SchemeTheory.Varieties.Morphisms.Fibres.BertiniFamilyDivisors
import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres

/-!
# Picard classes of prescribed low cohomology on a base-changed curve

Let $k$ be a separably closed field, $X$ a smooth proper curve of genus $g$ over $k$, $K/k$ a
field extension and $p \colon X_K \to X$ the projection of the base change.  Every Picard class
$c$ on $X_K$ has a twist $c + p^*c_0$ by a class on $X$ with $\dim_K H^0 = 1$ and $H^1 = 0$.  For
$c$ of degree $0$ and a class $\theta$ of degree $g$ on $X$, the class $c_0$ in $c + p^*c_0 +
p^*\theta$ can be taken of degree $0$, by Riemann–Roch.

## Main results

* `AlgebraicGeometry.exists_finrank_cohomologyOverField_add_schemePullbackClass_eq_one`: the twist
  $c + p^*c_0$.
* `AlgebraicGeometry.exists_invertibleCurveDegreeHom_eq_zero_finrank_cohomologyOverField_eq_one`:
  the twist $c + p^*c_0 + p^*\theta$ with $\deg c_0 = 0$.

## References

* [Stacks Project, Tag 0B9Y](https://stacks.math.columbia.edu/tag/0B9Y)
* [Stacks Project, Tag 0BY9](https://stacks.math.columbia.edu/tag/0BY9)
* [Stacks Project, Tag 0B59](https://stacks.math.columbia.edu/tag/0B59)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.RingedSpace (structureIsSheaf)

universe u

namespace AlgebraicGeometry

variable (k K : Type u) [Field k] [Field K] [Algebra k K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k))

local notation3 "𝔞" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation3 "𝔛" => Limits.pullback (C := Scheme) f 𝔞
local notation3 "𝔣" => pullback.snd f 𝔞
local notation3 "𝔭" => pullback.fst f 𝔞

/-- The base change of a curve to a field extension has dimension at most one. -/
theorem topologicalKrullDim_pullback_le_one [IsCurve k f] :
    topologicalKrullDim (pullback (C := Scheme.{u}) f 𝔞) ≤ 1 := by
  rw [topologicalKrullDim_baseChange k K _ _ f (IsPullback.of_hasPullback f 𝔞)]
  exact (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le

/-- The base change of a smooth geometrically irreducible scheme over a field is integral. -/
private theorem isIntegral_pullback_of_smooth [Smooth f] [GeometricallyIrreducible f] :
    IsIntegral (pullback (C := Scheme.{u}) f 𝔞) := by
  have : UniversallyOpen f := universallyOpen_of_field k f
  have : IsReduced (pullback (C := Scheme.{u}) f 𝔞) :=
    isReduced_of_smooth_of_isAffine (pullback.snd f _)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- A smooth proper geometrically irreducible scheme $X$ over a field $k$ has
$\dim_k H^0(X, \mathcal{O}_X) = 1$. -/
private theorem finrank_cohomologyOverField_zero_unit_eq_one [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] :
    Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) = 1 := by
  have := isIntegral_pullback_of_smooth k (AlgebraicClosure k) f
  have hunit : (Scheme.Modules.pullback (pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))).obj
      (SheafOfModules.unit X.ringCatSheaf) ≅ SheafOfModules.unit (pullback (C := Scheme.{u}) f
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).ringCatSheaf :=
    Scheme.Modules.pullbackUnitIso _
  refine (finrank_cohomologyOverField_baseChange_field k (AlgebraicClosure k) _ _ f
    (IsPullback.of_hasPullback f _) _ 0).symm.trans ?_
  refine (finrank_cohomologyOverField_eq_of_iso (AlgebraicClosure k) _ hunit 0).trans ?_
  rw [finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections]
  exact finrank_globalSections_eq_one (AlgebraicClosure k) _

/-- Riemann–Roch on the base change $X_K$ of a smooth proper geometrically irreducible curve $X$ of
genus $g$: a Picard class $m$ on $X_K$ satisfies
$\dim_K H^0(X_K, m) - \dim_K H^1(X_K, m) = \deg m + 1 - g$. -/
private theorem finrank_zero_sub_finrank_one_picardRepresentative_pullback [IsProper f]
    [IsCurve k f] [Smooth f] [GeometricallyIrreducible f] (m : DCAG.Picard.ofScheme 𝔛) :
    (Module.finrank K (cohomologyOverField K 𝔣
        (DCAG.Picard.picardRepresentative (𝔛).toRingedSpace m).obj 0) : ℤ)
      - (Module.finrank K (cohomologyOverField K 𝔣
        (DCAG.Picard.picardRepresentative (𝔛).toRingedSpace m).obj 1) : ℤ) =
      invertibleCurveDegreeHom K 𝔣 (topologicalKrullDim_pullback_le_one k K f) m
        + 1 - (genus f : ℤ) := by
  have h := finrank_cohomologyOverField_zero_sub_one_eq K (pullback.snd f 𝔞)
    (topologicalKrullDim_pullback_le_one k K f)
    (DCAG.Picard.picardRepresentative (pullback (C := Scheme.{u}) f 𝔞).toRingedSpace m).obj
    (DCAG.Picard.picardRepresentative (pullback (C := Scheme.{u}) f 𝔞).toRingedSpace m).property
  rw [finrank_cohomologyOverField_zero_unit_eq_one K 𝔣,
    genus_baseChange k K _ _ f (IsPullback.of_hasPullback f 𝔞)] at h
  exact h

/-- A zero vector space has dimension zero. -/
private theorem finrank_eq_zero_of_isZero {R : Type u} [Field R] {M : ModuleCat.{u} R}
    (h : IsZero M) : Module.finrank R M = 0 :=
  have := ModuleCat.subsingleton_of_isZero h
  Module.finrank_zero_of_subsingleton

/-- The Picard class $c + p^*[\mathcal{L}_0]$ is that of $\mathcal{L} \otimes p^*\mathcal{L}_0$,
where $\mathcal{L}$ represents $c$. -/
private theorem nonempty_baseChangeTwist_iso_picardRepresentative {X X' : Scheme.{u}} (p : X' ⟶ X)
    (c : DCAG.Picard.ofScheme X') (L₀ : X.Modules)
    (hL₀ : DCAG.SheafOfModules.IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) L₀) :
    Nonempty (baseChangeTwist p (DCAG.Picard.picardRepresentative X'.toRingedSpace c).obj L₀ ≅
      (DCAG.Picard.picardRepresentative X'.toRingedSpace (c + DCAG.Picard.schemePullbackClass p
        (DCAG.SheafOfModules.picardClass _ _ L₀ hL₀))).obj) := by
  have hc := (DCAG.Picard.picardRepresentative X'.toRingedSpace c).property
  have hp := DCAG.RingedSpace.modulePullback_isInvertible_of p.toLRSHom.toShHom L₀ hL₀
  have hT : DCAG.SheafOfModules.IsInvertible X'.presheaf (structureIsSheaf X'.toRingedSpace)
      (baseChangeTwist p (DCAG.Picard.picardRepresentative X'.toRingedSpace c).obj L₀) :=
    @DCAG.SheafOfModules.tensorProduct_isInvertible _ _ _ _ _ _ _ _ _ hc hp
  refine (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ hT
    (DCAG.Picard.picardRepresentative X'.toRingedSpace _).property).1 ?_
  refine Eq.trans ?_ (DCAG.Picard.classOf_picardRepresentative X'.toRingedSpace _).symm
  refine (DCAG.SheafOfModules.picardClass_tensorSheaf _ _ _ _ hc hp hT).symm.trans ?_
  exact congrArg₂ (· + ·) (DCAG.Picard.classOf_picardRepresentative X'.toRingedSpace c)
    (DCAG.Picard.pullbackClass_classOf _ _ hL₀).symm

/-- Let $k$ be a separably closed field, $X$ a smooth proper curve over $k$, $K/k$ a field
extension and $p \colon X_K \to X$ the projection.  For every Picard class $c$ on $X_K$ there is a
Picard class $c_0$ on $X$ with $\dim_K H^0(X_K, c + p^*c_0) = 1$ and $H^1(X_K, c + p^*c_0) = 0$.
-/
@[stacks 0B9Y "on Picard classes: the class c of the invertible sheaf L on X_K and the class \
c₀ of L₀ on X, with c + p^*c₀ the class of L ⊗ L₀|_{X_K}; H¹ = 0 is stated as vanishing, which \
gives dim_K H¹ = 0. Properness of X is used in place of projectivity"]
theorem exists_finrank_cohomologyOverField_add_schemePullbackClass_eq_one
    [IsSepClosed k] [IsProper f] [IsCurve k f] [Smooth f] (c : DCAG.Picard.ofScheme 𝔛) :
    ∃ c₀ : DCAG.Picard.ofScheme X,
      Module.finrank K (cohomologyOverField K 𝔣
        (DCAG.Picard.picardRepresentative (𝔛).toRingedSpace
          (c + DCAG.Picard.schemePullbackClass 𝔭 c₀)).obj 0) = 1 ∧
      IsZero (cohomologyOverField K 𝔣
        (DCAG.Picard.picardRepresentative (𝔛).toRingedSpace
          (c + DCAG.Picard.schemePullbackClass 𝔭 c₀)).obj 1) := by
  have : DCAG.Ample.IsInvertibleModule 𝔛
      (DCAG.Picard.picardRepresentative (𝔛).toRingedSpace c).obj :=
    (DCAG.Picard.picardRepresentative (𝔛).toRingedSpace c).property
  obtain ⟨L₀, hL₀, h⟩ := exists_hasPrescribedLowCohomology_baseChangeTwist k K f 𝔣 𝔭
    (IsPullback.of_hasPullback f 𝔞) (DCAG.Picard.picardRepresentative (𝔛).toRingedSpace c).obj
  obtain ⟨e⟩ := nonempty_baseChangeTwist_iso_picardRepresentative 𝔭 c L₀ hL₀
  exact ⟨_, (h.of_iso e).finrank_zero, (h.of_iso e).isZero_one⟩

/-- Let $X$ be a smooth proper curve of genus $g$ over a separably closed field $k$, $K/k$ a field
extension and $p \colon X_K \to X$ the projection.  For Picard classes $c$ of degree $0$ on $X_K$
and $\theta$ of degree $g$ on $X$ there is a Picard class $c_0$ of degree $0$ on $X$ with $\dim_K
H^0(X_K, c + p^*c_0 + p^*\theta) = 1$ and $H^1(X_K, c + p^*c_0 + p^*\theta) = 0$. -/
theorem exists_invertibleCurveDegreeHom_eq_zero_finrank_cohomologyOverField_eq_one
    [IsSepClosed k] [IsProper f] [IsCurve k f] [Smooth f]
    (c : DCAG.Picard.ofScheme 𝔛)
    (hc : invertibleCurveDegreeHom K 𝔣 (topologicalKrullDim_pullback_le_one k K f) c = 0)
    (θ : DCAG.Picard.ofScheme X)
    (hθ : invertibleCurveDegreeHom k f (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le
      θ = genus f) :
    ∃ c₀ : DCAG.Picard.ofScheme X,
      invertibleCurveDegreeHom k f (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le
        c₀ = 0 ∧
      Module.finrank K (cohomologyOverField K 𝔣
        (DCAG.Picard.picardRepresentative (𝔛).toRingedSpace
          (c + DCAG.Picard.schemePullbackClass 𝔭 c₀ +
            DCAG.Picard.schemePullbackClass 𝔭 θ)).obj 0) = 1 ∧
      IsZero (cohomologyOverField K 𝔣
        (DCAG.Picard.picardRepresentative (𝔛).toRingedSpace
          (c + DCAG.Picard.schemePullbackClass 𝔭 c₀ +
            DCAG.Picard.schemePullbackClass 𝔭 θ)).obj 1) := by
  have := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f
  set hdim : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le
  obtain ⟨D, h0, h1⟩ :=
    exists_finrank_cohomologyOverField_add_schemePullbackClass_eq_one k K f c
  have hrr := finrank_zero_sub_finrank_one_picardRepresentative_pullback k K f
    (c + DCAG.Picard.schemePullbackClass 𝔭 D)
  rw [h0, finrank_eq_zero_of_isZero h1, map_add, hc,
    invertibleCurveDegreeHom_schemePullbackClass_of_isPullback k K
    (IsPullback.of_hasPullback f 𝔞) hdim (topologicalKrullDim_pullback_le_one k K f)] at hrr
  have hsum : c + DCAG.Picard.schemePullbackClass 𝔭 (D - θ) +
      DCAG.Picard.schemePullbackClass 𝔭 θ = c + DCAG.Picard.schemePullbackClass 𝔭 D := by
    rw [add_assoc, ← DCAG.Picard.pullbackClass_add, sub_add_cancel]
  refine ⟨D - θ, ?_, hsum ▸ h0, hsum ▸ h1⟩
  rw [map_sub, hθ]
  push_cast at hrr
  linarith

end AlgebraicGeometry

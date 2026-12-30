/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularFibreProduct
public import SchemeTheory.AlgebraicCurves.InseparablePlaneCubicBaseChange
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.IsIso
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.ZeroKernel

/-!
# Singularity categories and inseparable field extensions

Let `k = 𝔽₃(t)`, and let `C` be the plane cubic `y²z + x³ - tz³ = 0` over `k`.  The curve `C` is
regular, so its singularity category is trivial.  After the purely inseparable extension
`L = k(∛t)` of `k` the curve is singular, so the singularity category of `C_L` is not trivial.
Hence the endofunctor of `D_sg(C)` defined by the zero kernel is an equivalence, and its base change
to `L` is not.

## Main results

* `DCAG.Examples.exists_not_isRegularSpace_pullback_negPlaneCubic`: the singularity
  categories of `C` and `C_L` (`ex:kollar`).
* `DCAG.Examples.exists_isEquivalence_and_not_isEquivalence_fibreTransformSg`: an
  equivalence of singularity categories that does not base change (`rmk:kollar_curve`).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 1.3, Remark 5.4.
* [Kol11] J. Kollár, *Simultaneous normalization and algebra husks*, Asian J. Math. 15 (2011),
  no. 3, 437–450, Remark 16.
* [GL26b, Example 1.2]

## Tags

singularity category, inseparable extension, plane cubic, base change
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)
open DCAG.SingularityCategory
open DCAG.AlgebraicSpace
open DCAG.Curves.InseparableGenus DCAG.AlgebraicGeometry.ProjPolyChart

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] MvPolynomial.gradedAlgebra

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- Every element `t` of a field `k` of characteristic `3` is a cube in a finite purely inseparable
extension of `k`. -/
theorem exists_isPurelyInseparable_pow_three_eq (k : Type u) [Field k] [CharP k 3] (t : k) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), Module.Finite k L ∧ IsPurelyInseparable k L ∧
      ∃ b : L, b ^ 3 = algebraMap k L t := by
  have : ExpChar k 3 := .prime Nat.prime_three
  obtain ⟨b, hb⟩ : ∃ b : AlgebraicClosure k, b ^ 3 = algebraMap k _ t :=
    IsAlgClosed.exists_pow_nat_eq _ three_pos
  refine ⟨IntermediateField.adjoin k {b}, inferInstance, inferInstance,
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral b),
    (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem k _ 3).2 ⟨1, t, ?_⟩,
    ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩, Subtype.ext hb⟩
  rw [pow_one, hb]

/-- The spectrum of a finite extension of a field is proper over the spectrum of the field. -/
instance isProper_specMap_of_finite (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] : IsProper (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 ‹_›)
  infer_instance

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The morphism of algebraic spaces `Spec L ⟶ Spec k` of a finite field extension is
quasi-affine. -/
theorem isQuasiAffineHom_overFieldHom_specMap (L : Type u) [Field L] [Algebra k L]
    [Module.Finite k L] :
    AlgebraicSpace.IsQuasiAffineHom
      (overFieldHom hS hk σ (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine
    DCAG.AlgebraicSpace.isNoetherianSpace_fieldSpace.2.1
    (overFieldObject hS hk σ (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (inferInstanceAs (Scheme.IsQuasiAffine (Spec (.of L)))) _

/-- Let `Y` be a proper scheme over `k` and `L` a finite extension of `k`.  The fibre product of `Y`
and `Spec L` as algebraic spaces is regular if and only if the scheme `Y ×_k Spec L` is. -/
theorem isRegularSpace_pullback_overFieldHom_iff {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    [IsProper f] (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] :
    IsRegularSpace (pullback (overFieldHom hS hk σ f)
        (overFieldHom hS hk σ (Spec.map (CommRingCat.ofHom (algebraMap k L))))) ↔
      IsRegular (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  isRegularSpace_pullback_iff (overFieldSiteHom hS hk σ f) (overFieldSiteHom hS hk σ _)
    (IsPullback.of_hasPullback _ _)

section PlaneCubic

variable [CharP k 3] {t : k} {L : Type u} [Field L] [Algebra k L] [Module.Finite k L]

/-- Let `k` be a field of characteristic `3`, let `t ∈ k` not be a cube, and let `C` be the plane
cubic `y²z + x³ - tz³ = 0`.  Then `D_sg(C)` is trivial; and for a finite extension `L` of `k` in
which `t` is a cube, `C_L` is not regular and `D_sg(C_L)` is not trivial. -/
theorem forall_isZero_dsg_negPlaneCubic_and_not (ht : ∀ b : k, b ^ 3 ≠ t) {b : L}
    (hb : b ^ 3 = algebraMap k L t) :
    let f := overFieldHom hS hk σ (negPlaneCubicHom t)
    let g := overFieldHom hS hk σ (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (IsRegularSpace (yonedaSpace B S hS (overFieldObject hS hk σ (negPlaneCubicHom t))) ∧
      ∀ A : Dsg (yonedaSpace B S hS (overFieldObject hS hk σ (negPlaneCubicHom t))),
        IsZero A) ∧
      ¬ IsRegularSpace (pullback f g) ∧ ¬ ∀ A : Dsg (pullback f g), IsZero A := by
  intro f g
  have : ExpChar k 3 := .prime Nat.prime_three
  have hT := DCAG.AlgebraicSpace.isNoetherianSpace_fieldSpace (hS := hS) (hk := hk)
      (σ := σ)
  have hf : IsProperHom f := isProperHom_overFieldHom hk σ _
  have hL := BaseChange.isNoetherianSpace_of_isProperHom g hT
    (isProperHom_overFieldHom hk σ _)
  have hreg := isRegularSpace_overFieldObject (hS := hS) hk σ (negPlaneCubicHom t)
    (isRegular_negPlaneCubicCurve _ _ ht)
  have hnot : ¬ IsRegularSpace (pullback f g) := fun h ↦
    not_isRegular_of_isPullback_negPlaneCubicCurve k t hb (IsPullback.of_hasPullback _ _)
      ((isRegularSpace_pullback_overFieldHom_iff hk σ _ L).1 h)
  exact ⟨⟨hreg, (isRegularSpace_iff_forall_isZero_dsg
      (BaseChange.isNoetherianSpace_of_isProperHom f hT hf)).1 hreg⟩, hnot,
    fun h ↦ hnot ((isRegularSpace_iff_forall_isZero_dsg (BaseChange.isNoetherianSpace_of_isProperHom
      _ hL (BaseChange.isProperHom_snd hf))).2 h)⟩

end PlaneCubic

/-- The plane cubic `y²z + x³ - tz³ = 0` over a field of characteristic `3` in which `t` is not a
cube is an integral scheme of dimension one. -/
theorem isIntegral_and_topologicalKrullDim_negPlaneCubicCurve [CharP k 3] {t : k}
    (ht : ∀ b : k, b ^ 3 ≠ t) :
    IsIntegral (negPlaneCubicCurve k t) ∧ topologicalKrullDim (negPlaneCubicCurve k t) = 1 := by
  have : ExpChar k 3 := .prime Nat.prime_three
  have := irreducibleSpace_planeCubicCurve k (-t)
  let e := (negPlaneCubicCurveIso k t).schemeIsoToHomeo
  have : IrreducibleSpace (negPlaneCubicCurve k t) := e.irreducibleSpace_iff.2 this
  exact ⟨isIntegral_of_isRegular (isRegular_negPlaneCubicCurve _ _ ht),
    (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).trans
      (topologicalKrullDim_planeCubicCurve k (-t))⟩

/-- The plane cubic `y²z + x³ - tz³ = 0` is projective over `k` in the sense of AxiomMath's
`IsProjectiveMorphism` (Stacks, Tag 01W8): it is a closed subscheme of `ℙ²_k`. -/
theorem isProjectiveMorphism_negPlaneCubicHom (k : Type u) [Field k] (t : k) :
    IsProjectiveMorphism (negPlaneCubicHom t) :=
  ⟨2, negPlaneCubicEmbedding k t ≫ projCompare k 2, inferInstance,
    (Category.assoc _ _ _).trans (congrArg _ (projCompare_fst k 2))⟩

/-- **Example 1.3** (`ex:kollar`).  Let `k = 𝔽₃(t)`, and let `C` be the plane cubic
`y²z + x³ - tz³ = 0` over `k`.  Then `C` is a closed subscheme of `ℙ²_k`, integral and of dimension
one, and it is regular; there is a finite purely inseparable extension `L` of `k`, in which `t` is a
cube, such that `C_L` is not regular.  All objects of `D_sg(C)` are zero, and not all objects of
`D_sg(C_L)` are.

Source statement: "Koll\'{a}r constructs a projective curve over a field of positive characteristic
which is regular. However, the curve is singular after a purely inseparable field extension
\cite[Remark 16]{Kollar:2011}. Hence, its singularity category is trivial, whereas that of its base
change is not." -/
@[paper Lan26g "ex:kollar"]
theorem exists_not_isRegularSpace_pullback_negPlaneCubic
    (σ : Spec (.of RatFuncThree.{u}) ⟶ S) :
    haveI hk := Space.contains_spec_of_countable B RatFuncThree.{u}
    let C := yonedaSpace B S hS
      (overFieldObject hS hk σ (negPlaneCubicHom RatFuncThree.t))
    let f := overFieldHom hS hk σ (negPlaneCubicHom RatFuncThree.t)
    (IsClosedImmersion (negPlaneCubicEmbedding _ RatFuncThree.t.{u}) ∧
      IsIntegral (negPlaneCubicCurve _ RatFuncThree.t.{u}) ∧
      topologicalKrullDim (negPlaneCubicCurve _ RatFuncThree.t.{u}) = 1) ∧
    (IsRegularSpace C ∧ ∀ A : Dsg C, IsZero A) ∧
    ∃ (L : Type u) (_ : Field L) (_ : Algebra RatFuncThree.{u} L)
      (_ : Module.Finite RatFuncThree.{u} L), IsPurelyInseparable RatFuncThree.{u} L ∧
        (∃ b : L, b ^ 3 = algebraMap _ L RatFuncThree.t) ∧
        let g := overFieldHom hS hk σ (Spec.map (CommRingCat.ofHom (algebraMap RatFuncThree.{u} L)))
        ¬ IsRegularSpace (pullback f g) ∧ ¬ ∀ A : Dsg (pullback f g), IsZero A := by
  have hk := Space.contains_spec_of_countable B RatFuncThree.{u}
  obtain ⟨L, _, _, _, hL, b, hb⟩ :=
    exists_isPurelyInseparable_pow_three_eq RatFuncThree.{u} RatFuncThree.t
  have h := forall_isZero_dsg_negPlaneCubic_and_not (hS := hS) hk σ RatFuncThree.pow_three_ne_t hb
  exact ⟨⟨inferInstance,
    isIntegral_and_topologicalKrullDim_negPlaneCubicCurve RatFuncThree.pow_three_ne_t⟩, h.1,
    L, inferInstance, inferInstance, inferInstance, hL, ⟨b, hb⟩, h.2⟩

/-- **Remark 5.4** (`rmk:kollar_curve`), equivalences on singularity categories need not base
change.  Let `k = 𝔽₃(t)`, and let `C` be the plane cubic `y²z + x³ - tz³ = 0` over `k`.  For the
zero kernel on `C ×_k C` the functor `Φ_0^sg : D_sg(C) ⥤ D_sg(C)` is an equivalence; and there is a
finite purely inseparable extension `L` of `k` such that its base change `D_sg(C_L) ⥤ D_sg(C_L)` is
not.

Source statement: "Indeed, equivalences on singularity categories need not base change. See e.g.\
\cite[Example 1.2]{GuisadoVillalgordo/Lank:2026b}. Loc.\ cit.\ gives a projective scheme $X$ over a
field $k$ which is regular but its base change $X_L$ along a suitable field extension $L/k$ is
singular. Hence, $D_{\operatorname{sg}}(X)$ is the trivial category, whereas
$D_{\operatorname{sg}}(X_L)$ is nontrivial."  The last sentence is
`exists_not_isRegularSpace_pullback_negPlaneCubic`. -/
@[paper Lan26g "rmk:kollar_curve"]
theorem exists_isEquivalence_and_not_isEquivalence_fibreTransformSg
    (σ : Spec (.of RatFuncThree.{u}) ⟶ S) :
    haveI hk := Space.contains_spec_of_countable B RatFuncThree.{u}
    let f := overFieldHom hS hk σ (negPlaneCubicHom RatFuncThree.t)
    let hT := DCAG.AlgebraicSpace.isNoetherianSpace_fieldSpace (hS := hS) (hk := hk)
      (σ := σ)
    let hf : IsProperHom f := isProperHom_overFieldHom hk σ _
    let hfl : IsFlatHom f := isFlatHom_overFieldHom hk σ _
    let h₀ := isZero_zero (D B S hS (pullback f f))
    (transformSg f f hT hf hf (DbCoh_of_isZero h₀) (isRelativelyPerfect_of_isZero _ h₀)
        (isRelativelyPerfect_of_isZero _ h₀)).IsEquivalence ∧
      ∃ (L : Type u) (_ : Field L) (_ : Algebra RatFuncThree.{u} L)
        (_ : Module.Finite RatFuncThree.{u} L), IsPurelyInseparable RatFuncThree.{u} L ∧
          ¬ (fibreTransformSg f f
              (overFieldHom hS hk σ (Spec.map (CommRingCat.ofHom (algebraMap RatFuncThree.{u} L))))
              hT (BaseChange.isNoetherianSpace_of_isProperHom _ hT
                (isProperHom_overFieldHom hk σ _))
              (isQuasiAffineHom_overFieldHom_specMap hk σ L) hf hfl hf hfl (DbCoh_of_isZero h₀)
              (isRelativelyPerfect_of_isZero _ h₀)
              (isRelativelyPerfect_of_isZero _ h₀)).IsEquivalence := by
  have hk := Space.contains_spec_of_countable B RatFuncThree.{u}
  intro f hT hf hfl h₀
  obtain ⟨-, ⟨hreg, -⟩, L, _, _, _, hL, -, hnot, -⟩ :=
    exists_not_isRegularSpace_pullback_negPlaneCubic (hS := hS) σ
  exact ⟨(isEquivalence_transformSg_iff_of_isZero _ _ _ _ _ _ _ _ h₀).2 ⟨hreg, hreg⟩,
    L, inferInstance, inferInstance, inferInstance, hL, fun h ↦ hnot
      ((isEquivalence_fibreTransformSg_iff_of_isZero _ _ _ _ _ _ _ _ _ _ _ _ _ h₀).1 h).1⟩

end DCAG.Examples

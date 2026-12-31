/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusOne/TwistDimensions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, texts, proofs.
-/
module

public import SchemeTheory.Varieties.IrreducibleComponentSubscheme.Basic
public import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothConnected
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import SchemeTheory.Varieties.AmpleDegreeCriterion.CurveAmple
public import SchemeTheory.Varieties.AmpleDegreeCriterion.CurveInputs
public import SchemeTheory.Varieties.Curve.DivisorDegreeTwist
public import SchemeTheory.Varieties.Curves.LargeDegreeVanishing
public import SchemeTheory.Varieties.NumericalIntersections.DivisorFirstDifference
public import SchemeTheory.Varieties.OneDimensional.MultiplePointSectionDimension

/-!
# The degree of a rational point of a curve

Let $k$ be a field and $X$ a scheme that is proper and smooth of relative dimension one over $k$,
with $\dim_k H^0(X, \mathcal{O}_X) = 1$.

## Main results

* `AlgebraicGeometry.finrank_globalSections_eq_one_of_section`: an integral scheme $Z$ that is
  universally closed over $k$ and has a $k$-rational point has $\Gamma(Z, \mathcal{O}_Z) = k$.
* `AlgebraicGeometry.divisorInvertibleDegree_vanishingIdeal_of_section`: a $k$-rational point of $X$
  has degree one.

## References

* [Stacks Project, Tag 04L2](https://stacks.math.columbia.edu/tag/04L2)
* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.Divisors TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **An integral scheme `Z` universally closed over `k` with a `k`-rational point has
`dim_k Γ(Z, 𝒪_Z) = 1`.** -/
theorem finrank_globalSections_eq_one_of_section {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k))
    [IsIntegral Z] [UniversallyClosed g] (q : Spec (.of k) ⟶ Z) (hq : q ≫ g = 𝟙 _) :
    letI : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.finrank k Γ(Z, ⊤) = 1 := by
  let : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  let : Field Γ(Z, ⊤) := (isField_of_universallyClosed k g).toField
  let φ : Γ(Z, ⊤) →+* k := (q.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
  have hcomp : (Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ q.appTop ≫
      (Scheme.ΓSpecIso (.of k)).hom = 𝟙 _ := by
    rw [← Category.assoc g.appTop, ← Scheme.Hom.comp_appTop, hq, Scheme.Hom.id_appTop,
      Category.id_comp, Iso.inv_hom_id]
  have hφ : ∀ c : k, φ (algebraMap k Γ(Z, ⊤) c) = c := fun c ↦
    congrArg (fun h ↦ h.hom c) hcomp
  have hbij : Function.Bijective (algebraMap k Γ(Z, ⊤)) :=
    ⟨(algebraMap k Γ(Z, ⊤)).injective, fun z ↦ ⟨φ z, φ.injective (hφ (φ z))⟩⟩
  rw [← (AlgEquiv.ofBijective (Algebra.ofId k Γ(Z, ⊤)) hbij).toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- A `k`-rational point `p` of a separated scheme factors through the reduced closed subscheme on
its image. -/
private theorem exists_section_subscheme_vanishingIdeal [IsSeparated f] (p : Spec (.of k) ⟶ X)
    (hp : p ≫ f = 𝟙 _) :
    ∃ q : Spec (.of k) ⟶ (Scheme.IdealSheafData.vanishingIdeal
        (⟨{p (IsLocalRing.closedPoint k)}, isClosed_singleton_of_section f p hp⟩ :
          Closeds X)).subscheme,
      q ≫ Scheme.IdealSheafData.subschemeι _ ≫ f = 𝟙 _ := by
  have hrange : Set.range p = {p (IsLocalRing.closedPoint k)} :=
    (Set.subsingleton_range p).eq_singleton_of_mem ⟨_, rfl⟩
  refine ⟨IsClosedImmersion.lift _ p ?_, by rw [IsClosedImmersion.lift_fac_assoc, hp]⟩
  rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
  refine le_of_eq (congrArg Scheme.IdealSheafData.vanishingIdeal (Closeds.ext ?_))
  rw [Closeds.coe_closure, hrange, (isClosed_singleton_of_section f p hp).closure_eq,
    Closeds.coe_mk]

/-- **A `k`-rational point of a proper smooth curve with `dim_k H⁰(X, 𝒪_X) = 1` has degree one.** -/
theorem divisorInvertibleDegree_vanishingIdeal_of_section [IsProper f]
    [SmoothOfRelativeDimension 1 f] (h0 : Module.finrank k (structureSheafCohomology f 0) = 1)
    (p : Spec (.of k) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    divisorInvertibleDegree k f (Scheme.IdealSheafData.vanishingIdeal
      (⟨{p (IsLocalRing.closedPoint k)}, isClosed_singleton_of_section f p hp⟩ : Closeds X)) =
      1 := by
  have := isCurve_of_finrank_eq_one f h0
  have hdim : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (f := f)).le
  set D := Scheme.IdealSheafData.vanishingIdeal
    (⟨{p (IsLocalRing.closedPoint k)}, isClosed_singleton_of_section f p hp⟩ : Closeds X)
  obtain ⟨q, hq⟩ : ∃ q : Spec (.of k) ⟶ D.subscheme, q ≫ D.subschemeι ≫ f = 𝟙 _ :=
    exists_section_subscheme_vanishingIdeal f p hp
  have : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_of_section f h0 p hp
  have : IsIntegral D.subscheme :=
    DCAG.ComponentIntersection.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _
      isIrreducible_singleton
  have : IsFinite (D.subschemeι ≫ f) := isFinite_divisorSubscheme k f hdim D
  have key := curveDegree_invertibleSheaf_eq_finrank_globalSections k f hdim D
  rw [finrank_globalSections_eq_one_of_section (D.subschemeι ≫ f) q hq] at key
  have := isFiniteLocallyFreeOfRank_one_invertibleSheaf D
  rw [← invertibleCurveDegree_eq_divisorInvertibleDegree k f hdim D,
    invertibleCurveDegree_eq_curveDegree]
  exact_mod_cast key

end AlgebraicGeometry

end

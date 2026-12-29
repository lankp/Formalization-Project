/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusOne/TwistDimensions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusOne.Basic
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import SchemeTheory.Varieties.AmpleDegreeCriterion.CurveAmple
public import SchemeTheory.Varieties.AmpleDegreeCriterion.CurveInputs
public import SchemeTheory.Varieties.Curve.DivisorTwistDegree
public import SchemeTheory.Varieties.Curves.LargeDegreeVanishing
public import SchemeTheory.Varieties.NumericalIntersections.DivisorFirstDifference
public import SchemeTheory.Varieties.OneDimensional.MultiplePointSectionDimension

/-!
# Riemann–Roch dimension counts on a curve of genus one

Let `k` be a field and `f : X ⟶ Spec k` proper and smooth of relative dimension one, with
`dim_k H⁰(X, 𝒪_X) = 1` and genus one, and let `p` be a `k`-rational point of `X`. Riemann–Roch
reads `dim_k H⁰(X, ℒ) - dim_k H¹(X, ℒ) = deg ℒ` on such a curve, because the two correction
terms `dim_k H⁰(X, 𝒪_X)` and `g` cancel. This file records the consequences of that identity used
to analyse `X` through the tensor powers of an invertible module of positive degree, and computes
the degree of the divisor `n · p`.

## Main results

* `AlgebraicGeometry.GenusOne.finrank_globalSections_eq_one_of_section`: an integral scheme
  universally closed over `k` with a `k`-rational point has `Γ(Z, 𝒪_Z) = k`.

## Implementation notes

**Tensor powers.** The powers in the statements are the iterated powers
`DCAG.TensorPowers.natTensorPow`, for the monoidal structure on `X.Modules` used by
`StacksFrontier/AlgebraicGeometry/Curves/GenusOne/SectionRing.lean`. The library's degree and
vanishing theorems are stated over the integer powers
`DCAG.SheafOfModules.Invertible.tensorPower`; the two are compared by
`DCAG.PowerFamilyBridge.invertibleTensorPowerModuleIso` and
`DCAG.AmplePullbackPart1.natTensorPowIsoTensorPowModule`, and dimensions of cohomology are
carried along the comparison by `AlgebraicGeometry.cohomologyOverFieldIso`.

**Serre vanishing.** A module of positive degree is ample by [Stacks, Tag 0B5X], and the
implication (1) ⟹ (2) of [Stacks, Tag 0B5U] at the structure sheaf kills `H¹` of its large
powers.

**The degree of the point.** The degree of `𝒪_X(D)` is `dim_k Γ(D, 𝒪_D)`
(`AlgebraicGeometry.curveDegree_invertibleSheaf_eq_finrank_globalSections`). For the reduced point
`D = x`, the subscheme is integral and proper over `k`, so `Γ(D, 𝒪_D)` is a field finite over
`k`; the section `p` factors through `D` because `Spec k` is reduced with image `{x}`, and the
factorisation is a `k`-point of `D`, which splits `k ⟶ Γ(D, 𝒪_D)`. Multiplicativity in `n` is
`AlgebraicGeometry.divisorInvertibleDegree_pow_succ`.

## References

* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 0B5U](https://stacks.math.columbia.edu/tag/0B5U)
* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.TensorPowers (natTensorPow)
open DCAG.SheafOfModules.Invertible (tensorPower tensorPower_isInvertible)
open DCAG.Divisors

universe u

namespace AlgebraicGeometry.GenusOne

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The degree of a multiple of a rational point -/

/-- **An integral scheme universally closed over `k` with a `k`-rational point has
`Γ(Z, 𝒪_Z) = k`.** The ring of global functions is a field ([Stacks, Tag 04L2] (1)); the point
gives a ring map `Γ(Z, 𝒪_Z) ⟶ k` left inverse to the structure map, and a ring map out of a field
is injective, so the structure map is bijective. -/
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
  have hφ : ∀ c : k, φ (algebraMap k Γ(Z, ⊤) c) = c := fun c =>
    congrArg (fun h => h.hom c) hcomp
  have hbij : Function.Bijective (algebraMap k Γ(Z, ⊤)) :=
    ⟨(algebraMap k Γ(Z, ⊤)).injective, fun z => ⟨φ z, φ.injective (hφ (φ z))⟩⟩
  rw [← (AlgEquiv.ofBijective (Algebra.ofId k Γ(Z, ⊤)) hbij).toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- **The reduced point `x = p(Spec k)` has degree one**: `deg 𝒪_X(x) = dim_k Γ(x, 𝒪_x) = 1`,
the residue field at `x` being `k` because `p` is a section. -/
theorem divisorInvertibleDegree_vanishingIdeal_point [IsProper f] [SmoothOfRelativeDimension 1 f]
    (h0 : Module.finrank k (structureSheafCohomology f 0) = 1) (p : Spec (.of k) ⟶ X)
    (hp : p ≫ f = 𝟙 _) :
    divisorInvertibleDegree k f
      (Scheme.IdealSheafData.vanishingIdeal (⟨{point p}, isClosed_point f p hp⟩ : Closeds X)) =
      1 := by
  have := isCurve f h0
  have hdim : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (f := f)).le
  set D := Scheme.IdealSheafData.vanishingIdeal (⟨{point p}, isClosed_point f p hp⟩ : Closeds X)
  have : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor f h0 p hp
  have : IsIntegral D.subscheme := isIntegral_subscheme_vanishingIdeal (isClosed_point f p hp)
  have hrange : Set.range p = ({point p} : Set X) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      rw [Set.mem_singleton_iff]
      exact congrArg p (Subsingleton.elim _ _)
    · rintro rfl
      exact ⟨_, rfl⟩
  have hker : D.subschemeι.ker ≤ p.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
    refine le_of_eq (congrArg Scheme.IdealSheafData.vanishingIdeal ?_)
    ext1
    rw [Closeds.coe_closure, hrange, (isClosed_point f p hp).closure_eq]
    rfl
  let q : Spec (.of k) ⟶ D.subscheme := IsClosedImmersion.lift D.subschemeι p hker
  have hq : q ≫ D.subschemeι ≫ f = 𝟙 _ := by
    rw [IsClosedImmersion.lift_fac_assoc, hp]
  have : IsFinite (D.subschemeι ≫ f) := isFinite_divisorSubscheme k f hdim D
  have key := curveDegree_invertibleSheaf_eq_finrank_globalSections k f hdim D
  rw [finrank_globalSections_eq_one_of_section (D.subschemeι ≫ f) q hq] at key
  rw [← invertibleCurveDegree_eq_divisorInvertibleDegree k f hdim D]
  have := isFiniteLocallyFreeOfRank_one_invertibleSheaf D
  rw [invertibleCurveDegree_eq_curveDegree]
  exact_mod_cast key

end AlgebraicGeometry.GenusOne

end

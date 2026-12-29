/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/DivisorDegreeTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.Varieties.CurveDegreeTensor.Devissage
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import Preliminaries.CohomologyOfSheaves.Perfect.ProperFlatFamily.UniversalDirectImage
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.Varieties.Curve.SectionDegree

/-!
# The degree of `𝒪_X(D)` through its canonical section, and the symmetry of `D ∩ D'`

Let `k` be a field, let `X` be proper of dimension at most one over `k` and let `D ⊆ X` be an
effective Cartier divisor. This file computes `deg(𝒪_X(D)) = dim_k Γ(D, 𝒪_D)` by way of the
zero scheme of the canonical section `1_D`, and develops the restriction of a canonical section
to a second closed subscheme together with the symmetry of the scheme-theoretic intersection
`D ∩ D'`.

This file states no part of [Stacks, Tag 0AYY]: all three of its assertions are stated together,
and carry the tag, as `AlgebraicGeometry.isFinite_and_curveDegree_tensorSheaf_invertibleSheaf`.

## Main results

The elided prefix throughout is `AlgebraicGeometry`.

* `invertibleCurveDegree_tensorSheaf_eq_add`: the invertible case of [Stacks, Tag 0AYX],
  `deg(ℒ ⊗ ℳ) = deg(ℒ) + deg(ℳ)`.
* `invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_unit_zeroScheme`: for a regular
  global section `s` of an invertible module `ℒ`, `deg(ℒ) = dim_k H⁰(Z(s), 𝒪_{Z(s)})`.
* `invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections`:
  `deg(𝒪_X(D)) = dim_k Γ(D, 𝒪_D)`.

## References

* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

open DCAG.Divisors (IsEffectiveCartierDivisor modulesInvertibleSheaf canonicalSections)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The invertible case of Tag 0AYX -/

/-- **The invertible case of [Stacks, Tag 0AYX]**, `deg(ℒ ⊗ ℳ) = deg(ℒ) + deg(ℳ)` for
invertible modules on a scheme proper of dimension at most one over a field. -/
theorem invertibleCurveDegree_tensorSheaf_eq_add [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L M : X.Modules)
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [hLM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨(X.toRingedSpace).presheaf, (X.toRingedSpace).IsSheaf⟩).obj (L)).obj (M)))] :
    invertibleCurveDegree k f hdim ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨(X.toRingedSpace).presheaf, (X.toRingedSpace).IsSheaf⟩).obj (L)).obj (M))) =
      invertibleCurveDegree k f hdim L + invertibleCurveDegree k f hdim M := by
  rw [invertibleCurveDegree_eq_curveDegree_one k f hdim L,
    invertibleCurveDegree_eq_curveDegree_one k f hdim M,
    invertibleCurveDegree_eq_curveDegree_one k f hdim
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨(X.toRingedSpace).presheaf, (X.toRingedSpace).IsSheaf⟩).obj (L)).obj (M)))]
  simpa using curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one k f hdim L M 1 1

/-! ### The degree of an invertible module through its zero scheme -/

/-- **The degree of an invertible module with a regular global section is the dimension of the
global sections of the structure sheaf of the zero scheme of that section**,
`deg(ℒ) = dim_k H⁰(Z(s), 𝒪_{Z(s)})`, for an invertible module on a scheme proper of dimension at
most one over a field. -/
theorem invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_unit_zeroScheme [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    @invertibleCurveDegree k _ X f _ hdim L hL =
      (Module.finrank k (cohomologyOverField k
        ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f)
        (SheafOfModules.unit
          (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf) 0) : ℤ) := by
  obtain ⟨e⟩ := nonempty_pullback_zeroScheme_iso_unit_of_isRegularSection k f hdim L s hreg
  rw [invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme_of_isRegularSection k f
      hdim L s hreg (forall_finiteDimensional_cohomologyOverField_unit k f),
    finrank_cohomologyOverField_eq_of_iso k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) e 0]

/-- **The degree of `𝒪_X(D)` is the dimension of `H⁰(D, 𝒪_D)`** for an effective Cartier divisor
`D` on a scheme proper of dimension at most one over a field. -/
theorem invertibleCurveDegree_invertibleSheaf_eq_finrank_cohomologyOverField_zero [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (D : X.IdealSheafData)
    [hD : DCAG.Divisors.IsEffectiveCartierDivisor D] :
    invertibleCurveDegree k f hdim (DCAG.Divisors.modulesInvertibleSheaf D) =
      (Module.finrank k (cohomologyOverField k (D.subschemeι ≫ f)
        (SheafOfModules.unit D.subscheme.ringCatSheaf) 0) : ℤ) := by
  have key := invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_unit_zeroScheme k f hdim
    (DCAG.Divisors.modulesInvertibleSheaf D) (DCAG.Divisors.canonicalSections D)
    (DCAG.Divisors.isRegularSection_canonicalSections D)
  rwa [DCAG.Divisors.zeroScheme_canonicalSections D] at key

/-- **The rank-one case of the second assertion of [Stacks, Tag 0AYY]**,
`deg(𝒪_X(D)) = deg(D)`, the degree of the divisor being the dimension `dim_k Γ(D, 𝒪_D)` of its
ring of global sections, which is the rank at which `D ⟶ Spec(k)` is finite locally free. -/
theorem invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (D : X.IdealSheafData)
    [hD : DCAG.Divisors.IsEffectiveCartierDivisor D] :
    letI : Algebra k Γ(D.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
    invertibleCurveDegree k f hdim (DCAG.Divisors.modulesInvertibleSheaf D) =
      (Module.finrank k Γ(D.subscheme, ⊤) : ℤ) := by
  let : Algebra k Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
  rw [invertibleCurveDegree_invertibleSheaf_eq_finrank_cohomologyOverField_zero k f hdim D]
  exact congrArg _
    (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k (D.subschemeι ≫ f))

end AlgebraicGeometry

end

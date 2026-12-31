/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/DivisorDegreeTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.CurveDegreeTensor.Devissage

/-!
# The degree of an invertible module with a regular section

Let `X` be a proper scheme of dimension at most one over a field `k`. The degree of invertible
modules on `X` is additive for the tensor product. The degree of an invertible module with a regular
global section is the dimension of the ring of global sections of its zero scheme; in particular
`deg(𝒪_X(D)) = dim_k Γ(D, 𝒪_D)` for an effective Cartier divisor `D`.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `invertibleCurveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one`:
  `deg(ℒ ⊗ ℳ) = deg(ℒ) + deg(ℳ)`.
* `invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_unit_zeroScheme`:
  `deg(ℒ) = dim_k H⁰(Z(s), 𝒪_{Z(s)})` for a regular global section `s` of `ℒ`.
* `invertibleCurveDegree_invertibleSheaf_eq_finrank_cohomologyOverField_zero`:
  `deg(𝒪_X(D)) = dim_k H⁰(D, 𝒪_D)`.
* `invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections`:
  `deg(𝒪_X(D)) = dim_k Γ(D, 𝒪_D)`.
* `curveDegree_invertibleSheaf_eq_finrank_globalSections`: the same for `𝒪_X(D)` as a finite locally
  free module of rank one.

## References

* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

open DCAG.Divisors (IsEffectiveCartierDivisor modulesInvertibleSheaf canonicalSections)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The degree of a tensor product of invertible modules -/

/-- Let `ℒ` and `ℳ` be invertible modules on a proper scheme of dimension at most one over a field.
Then `deg(ℒ ⊗ ℳ) = deg(ℒ) + deg(ℳ)`. This is the invertible case of [Stacks, Tag 0AYX]. -/
theorem invertibleCurveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L M : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [hM : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [hLM : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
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

/-- Let `ℒ` be an invertible module on a proper scheme of dimension at most one over a field `k`,
and let `s` be a regular global section of `ℒ` with zero scheme `Z(s)`. Then `deg(ℒ) = dim_k
H⁰(Z(s), 𝒪_{Z(s)})`. -/
theorem invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_unit_zeroScheme [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    @invertibleCurveDegree k _ X f _ hdim L hL =
      (Module.finrank k (cohomologyOverField k
        ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f)
        (SheafOfModules.unit
          (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf) 0) : ℤ) := by
  obtain ⟨e⟩ := nonempty_pullback_zeroScheme_iso_unit_of_isRegularSection k f hdim L s hreg
  rw [invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme_of_isRegularSection k f
      hdim L s hreg,
    finrank_cohomologyOverField_eq_of_iso k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) e 0]

/-- Let `D` be an effective Cartier divisor on a proper scheme `X` of dimension at most one over a
field `k`. Then `deg(𝒪_X(D)) = dim_k H⁰(D, 𝒪_D)`. -/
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

/-- Let `D` be an effective Cartier divisor on a proper scheme `X` of dimension at most one over a
field `k`. Then the degree of the invertible module `𝒪_X(D)` is the degree `dim_k Γ(D, 𝒪_D)` of `D`
over `k`. See also [Stacks, Tag 0AYY]. -/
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

section Divisor

variable [IsProper f] (hdim : topologicalKrullDim X ≤ 1) (D : X.IdealSheafData)
  [IsEffectiveCartierDivisor D]

/-! ### The module `𝒪_X(D)` as a finite locally free module -/

/-- The sheaf `𝒪_X(D)` of an effective Cartier divisor `D` is finite locally free of rank one. See
also [Stacks, Tag 01WX]. -/
theorem isFiniteLocallyFreeOfRank_one_invertibleSheaf :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (R := X.ringCatSheaf)
      (DCAG.Divisors.invertibleSheaf' D) 1 :=
  have : DCAG.Ample.IsInvertibleModule X (DCAG.Divisors.invertibleSheaf' D) :=
    DCAG.Divisors.invertibleSheaf_isInvertible D
  DCAG.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule X _

/-- The ideal sheaf `𝒪_X(-D)` of an effective Cartier divisor `D` is finite locally free of rank
one. -/
theorem isFiniteLocallyFreeOfRank_one_negativeTwist :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (R := X.ringCatSheaf)
      (DCAG.Divisors.negativeTwist' D) 1 :=
  have : DCAG.Ample.IsInvertibleModule X (DCAG.Divisors.negativeTwist' D) :=
    DCAG.Divisors.isInvertible_negativeTwist D
  DCAG.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule X _

/-- Let `D` be an effective Cartier divisor on a proper scheme `X` of dimension at most one over a
field `k`. Then the degree of `𝒪_X(D)`, as a finite locally free sheaf of rank one, is `dim_k Γ(D,
𝒪_D)`. See also [Stacks, Tag 0AYY]. -/
theorem curveDegree_invertibleSheaf_eq_finrank_globalSections :
    letI : Algebra k Γ(D.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
    @curveDegree k _ X f _ hdim (DCAG.Divisors.invertibleSheaf' D) 1
        (isFiniteLocallyFreeOfRank_one_invertibleSheaf D) =
      (Module.finrank k Γ(D.subscheme, ⊤) : ℤ) := by
  have := isFiniteLocallyFreeOfRank_one_invertibleSheaf D
  exact (invertibleCurveDegree_eq_curveDegree_one k f hdim _).symm.trans
    (invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections k f hdim D)

end Divisor

end AlgebraicGeometry

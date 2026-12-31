/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/DegreeAtLeastGenus.lean
StacksFrontier/AlgebraicGeometry/Picard/AbelMapDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, texts, proofs.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.RiemannRoch
public import SchemeTheory.Varieties.Curve.DivisorDegreeTwist
import SchemeTheory.Divisors.RegularSectionIntegral
import SchemeTheory.Divisors.ZeroSchemeIdealSheaf
import SchemeTheory.Divisors.ZeroSchemeRegular
import SchemeTheory.Varieties.Curve.DivisorDegree

/-!
# Effective divisors on a curve and the genus

Let $X$ be an integral scheme, proper of dimension at most one over a field $k$, with
$H^0(X, \mathcal{O}_X) = k$, and let $g$ be its genus. An invertible module of degree at least $g$
is $\mathcal{O}_X(D)$ for an effective Cartier divisor $D$.

## Main results

* `AlgebraicGeometry.invertibleCurveDegree_eq_finrank_globalSections_zeroScheme`: the degree of an
  invertible module is that of the zero scheme of a nonzero section.
* `AlgebraicGeometry.euler_divisorSheaf_eq`: Riemann-Roch for $\mathcal{O}_X(D)$.
* `AlgebraicGeometry.exists_isEffectiveCartierDivisor_of_genus_le_invertibleCurveDegree`: the
  divisor of a module of degree at least $g$.

## References

* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (hdim : topologicalKrullDim X ≤ 1)

/-- **The degree of an invertible module is that of the zero scheme `D` of a nonzero section**: it
is the dimension of `Γ(D, 𝒪_D)` over `k`. -/
theorem invertibleCurveDegree_eq_finrank_globalSections_zeroScheme [IsIntegral X]
    (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) (D : X.IdealSheafData)
    (hD : zeroScheme X L (s.eval (op ⊤)) = D) :
    letI : Algebra k Γ(D.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
    @invertibleCurveDegree k _ X f _ hdim L hL =
      (Module.finrank k Γ(D.subscheme, ⊤) : ℤ) := by
  subst hD
  rw [invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_unit_zeroScheme k f hdim L s
      (isRegularSection_of_eval_top_ne_zero L s hs),
    finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections]

include hdim in
/-- **Riemann-Roch for `𝒪_X(D)`.** Let `X` be a scheme, proper of dimension at most one
over a field `k`, with `H⁰(X, 𝒪_X) = k`. For an effective Cartier divisor `D` on `X`
`dim_k H⁰(X, 𝒪_X(D)) - dim_k H¹(X, 𝒪_X(D)) = dim_k Γ(D, 𝒪_D) + 1 - g`. -/
theorem euler_divisorSheaf_eq [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)]
    (D : X.IdealSheafData) [DCAG.Divisors.IsEffectiveCartierDivisor D] :
    letI : Algebra k Γ(D.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
    (Module.finrank k (cohomologyOverField k f (DCAG.Divisors.divisorSheaf D) 0) : ℤ) -
        Module.finrank k (cohomologyOverField k f (DCAG.Divisors.divisorSheaf D) 1) =
      Module.finrank k Γ(D.subscheme, ⊤) + 1 - genus f := by
  have := DCAG.Divisors.isInvertible_divisorSheaf D
  let : Algebra k Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
  rw [finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k f hdim]
  exact congrArg (· + 1 - (genus f : ℤ))
    (invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections k f hdim D)

/-- An invertible module of degree at least the genus has a nonzero section. -/
private theorem exists_section_ne_zero_of_genus_le
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hdeg : (genus f : ℤ) ≤ invertibleCurveDegree k f hdim L) :
    ∃ s : L.sections, s.eval (op ⊤) ≠ 0 := by
  have hRR := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k f hdim L
  have : Nontrivial (cohomologyOverField k f L 0) :=
    Module.nontrivial_of_finrank_pos (R := k) (by lia)
  have : Nontrivial Γ(L, ⊤) := (cohomologyOverFieldZeroEquivSections k f L).injective.nontrivial
  obtain ⟨t, ht⟩ := exists_ne (0 : Γ(L, ⊤))
  exact ⟨DCAG.PresheafOfModules.sectionOfTop L.val t, fun h ↦
    ht ((DCAG.PresheafOfModules.sectionOfTop_val_top L.val t).symm.trans h)⟩

/-- **An invertible module of degree at least the genus is that of an effective divisor.** Let `X`
be an integral scheme, proper of dimension at most one over a field `k`, with `H⁰(X, 𝒪_X) = k`.
Every invertible module of degree `d ≥ g` is `𝒪_X(D)` for an effective Cartier divisor `D` that is
finite locally free of rank `d` over `k`. On `k`-points this is the surjectivity of `γ_d` in
[Stacks, Tag 0BA0] (5). -/
theorem exists_isEffectiveCartierDivisor_of_genus_le_invertibleCurveDegree [IsIntegral X]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hdeg : (genus f : ℤ) ≤ @invertibleCurveDegree k _ X f _ hdim L hL) :
    ∃ (D : X.IdealSheafData) (d : ℕ), DCAG.Divisors.IsEffectiveCartierDivisor D ∧
      Nonempty (L ≅ DCAG.Divisors.invertibleSheaf' D) ∧
      DCAG.Morphisms.IsFiniteLocallyFreeOfRank (D.subschemeι ≫ f) d ∧
      (d : ℤ) = @invertibleCurveDegree k _ X f _ hdim L hL := by
  obtain ⟨s, hs⟩ := exists_section_ne_zero_of_genus_le k f hdim L hdeg
  have hL' : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL
  set D := zeroScheme X L (s.eval (op ⊤))
  let _ : Algebra k Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
  have hreg := isRegularSection_of_eval_top_ne_zero L s hs
  have hD : DCAG.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).2 hreg
  exact ⟨D, Module.finrank k Γ(D.subscheme, ⊤), hD,
    ⟨invertibleSheafIsoZeroSchemeOfIsRegularSection L s hreg⟩,
    isFiniteLocallyFreeOfRank_divisorSubscheme k f hdim D,
    (invertibleCurveDegree_eq_finrank_globalSections_zeroScheme k f hdim L s hs D rfl).symm⟩

end AlgebraicGeometry

end

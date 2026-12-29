/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreeRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.TopDegreeBaseChange.Basic

/-!
# Right exactness of the top higher direct image

For an additive functor `F` between abelian categories, with enough injectives in the source, and
a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, the sequence
`R^n F(X₁) ⟶ R^n F(X₂) ⟶ R^n F(X₃)` is exact, and `R^{n₀} F(X₂) ⟶ R^{n₀} F(X₃)` is an
epimorphism as soon as `R^{n₀+1} F(X₁)` vanishes: the connecting morphism out of `R^{n₀} F(X₃)`
lands in `R^{n₀+1} F(X₁)`. Applied to the pushforward of sheaves of modules along a morphism of
schemes `f`, this gives the right exact sequence

> `R^d f_*(M₁) ⟶ R^d f_*(M₂) ⟶ R^d f_*(M₃) ⟶ 0`

of [Stacks, Tag 0EX3] (b) when the higher direct images of quasi-coherent modules vanish above
the degree `d`.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.epi_rightDerivedPlus_map_g_of_isZero`: for an
  additive functor between abelian categories, `R^{n₀} F(X₂) ⟶ R^{n₀} F(X₃)` is epi as soon as
  `R^{n₀+1} F(X₁)` vanishes.

## References

* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
* [Stacks Project, Tag 015D](https://stacks.math.columbia.edu/tag/015D)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Pretriangulated

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

attribute [local instance] DCAG.DerivedIndexing.commShiftRightDerivedFunctorPlus
  DCAG.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit
  DCAG.DerivedIndexing.isTriangulated_rightDerivedFunctorPlus

/-- **One degree of right exactness from one degree of vanishing.** For an additive functor `F`
between abelian categories, with enough injectives in the source, and a short exact sequence
`S : 0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, the map `R^{n₀} F(X₂) ⟶ R^{n₀} F(X₃)` is an epimorphism as soon as
`R^{n₁} F(X₁)` vanishes, where `n₁ = n₀ + 1`. -/
theorem epi_rightDerivedPlus_map_g_of_isZero (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (h₁ : IsZero ((F.rightDerivedPlus n₁).obj S.X₁)) :
    Epi ((F.rightDerivedPlus n₀).map S.g) :=
  ((DerivedCategory.Plus.homologyFunctor D 0).homologySequence_epi_shift_map_mor₂_iff _
      (F.rightDerivedFunctorPlus.map_distinguished _
        (DCAG.DerivedIndexing.singleTrianglePlus_distinguished hS)) n₀ n₁ h).2
    (h₁.eq_of_tgt _ _)

/-- For a short exact sequence `S`, the maps `R^n F(X₁) ⟶ R^n F(X₂) ⟶ R^n F(X₃)` compose to
zero. -/
theorem rightDerivedPlus_map_f_comp_map_g (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℤ) :
    (F.rightDerivedPlus n).map S.f ≫ (F.rightDerivedPlus n).map S.g = 0 :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequence_comp _
    (F.rightDerivedFunctorPlus.map_distinguished _
      (DCAG.DerivedIndexing.singleTrianglePlus_distinguished hS)) n

/-- **Exactness of the derived sequence in the middle.** For an additive functor `F` between
abelian categories and a short exact sequence `S`, the sequence
`R^{n} F(X₁) ⟶ R^{n} F(X₂) ⟶ R^{n} F(X₃)` is exact in every degree. -/
theorem exact_map_rightDerivedPlus (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk ((F.rightDerivedPlus n).map S.f) ((F.rightDerivedPlus n).map S.g)
      (rightDerivedPlus_map_f_comp_map_g F hS n)).Exact :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequence_exact₂ _
    (F.rightDerivedFunctorPlus.map_distinguished _
      (DCAG.DerivedIndexing.singleTrianglePlus_distinguished hS)) n

/-- **Right exactness of `R^{n₀} F` on one short exact sequence.** When `R^{n₁} F(X₁)` vanishes,
for `n₁ = n₀ + 1`, the sequence

> `R^{n₀} F(X₁) ⟶ R^{n₀} F(X₂) ⟶ R^{n₀} F(X₃) ⟶ 0`

is exact. -/
theorem exact_and_epi_map_rightDerivedPlus_of_isZero (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (h₁ : IsZero ((F.rightDerivedPlus n₁).obj S.X₁)) :
    (ShortComplex.mk ((F.rightDerivedPlus n₀).map S.f) ((F.rightDerivedPlus n₀).map S.g)
        (rightDerivedPlus_map_f_comp_map_g F hS n₀)).Exact ∧
      Epi ((F.rightDerivedPlus n₀).map S.g) :=
  ⟨exact_map_rightDerivedPlus F hS n₀,
    epi_rightDerivedPlus_map_g_of_isZero F hS n₀ n₁ h h₁⟩

end General

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

end

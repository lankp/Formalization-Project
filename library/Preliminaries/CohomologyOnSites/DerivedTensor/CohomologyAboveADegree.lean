/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/CohomologyAboveADegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology of a derived tensor product above a degree

Let `(C, O)` be a ringed site, let `α : K ⟶ L` be a map of `D(Mod(O))`, let `F` be a sheaf of
`O`-modules and let `n` be an integer.

1. If `H^i(α)` is an isomorphism for every `i ≥ n`, then so is
   `H^i(α ⊗_O^{L} 1_F)`.
2. If `H^i(α)` is an isomorphism for every `i > n` and a surjection for `i = n`, then
   `H^i(α ⊗_O^{L} 1_F)` is an isomorphism for every `i > n` and a surjection for `i = n`.

Both are read off the third vertex of the cocone triangle of `α`. Saying that `H^i(α)` is an
isomorphism above `n` and a surjection at `n` is saying that that vertex lies in
`D^{≤ n - 1}(Mod(O))`; the derived tensor product is right t-exact, so tensoring keeps it
there; and the same dictionary read backwards is part (2). Part (1) is part (2) together with
injectivity in degree `n`, which needs one more step: the connecting map
`H^{n-1}(C ⊗^{L} F) ⟶ H^n(K ⊗^{L} F)` vanishes because `H^{n-1}(L ⊗^{L} F) ⟶ H^{n-1}(C ⊗^{L} F)`
is surjective, and that in turn is part (2) applied to the composite
`τ^{<n} L ⟶ L ⟶ C`, whose source and target both have vanishing cohomology above `n - 1`.

## Main definitions

* `DCAG.DerivedTensor.RingedSite.derivedTensorSingle`: the functor `- ⊗_O^{L} F` on
  `D(Mod(O))` attached to a sheaf of `O`-modules `F`.

## Main results

* `DCAG.DerivedTensor.RingedSite.isLE_derivedTensorSingle`: `- ⊗_O^{L} F` preserves
  `D^{≤ m}(Mod(O))`.
* `DCAG.DerivedTensor.RingedSite.isIso_homologyMap_derivedTensorSingle_of_epi` and
  `DCAG.DerivedTensor.RingedSite.epi_homologyMap_derivedTensorSingle`: the two conclusions of
  part (2), with `DCAG.DerivedTensor.RingedSite.approximation_derivedTensorSingle` the single
  statement they are projections of.

## Implementation notes

The source states both parts for a map of `D^-(O)`. **Neither part needs the boundedness**: the
third vertex of the cocone triangle is bounded above by the hypotheses on `α` alone, by the long
exact cohomology sequence, and right t-exactness of the derived tensor product asks nothing of
`K` or `L` beyond that. So the hypothesis `K, L ∈ D^-(O)` is dropped from both parts, which
generalizes the source statement rather than weakening it.

Tensoring with `F` means tensoring with `F` placed in degree zero, i.e. with
`DerivedCategory.singleFunctor (Modules O) 0 |>.obj F`, and `α ⊗_O^{L} 1_F` is the image of `α`
under the partial functor `derivedTensorSingle` the derived tensor bifunctor of Stacks 06YU
restricts to there. That functor is exact, which is the `exact_left` field of
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`, so it carries the cocone triangle of
`α` to a distinguished triangle.

The universes are those of `DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor` and the
narrowing of the site to a small one with all four universes equal is inherited from it; nothing
is narrowed here.

## References

* [Stacks Project, Tag 0DIV](https://stacks.math.columbia.edu/tag/0DIV)
* [Stacks Project, Tag 05TC](https://stacks.math.columbia.edu/tag/05TC)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u d

namespace DCAG.DerivedTensor.RingedSite

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Modules R)]
variable
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

/-- Derived tensoring with a sheaf of `O`-modules `F`, regarded as a complex concentrated in
degree zero: the functor `- ⊗_O^{L} F` on `D(Mod(O))`. It is the partial functor of the derived
tensor bifunctor of Stacks 06YU at `F[0]`. -/
abbrev derivedTensorSingle (F : Modules R) : DerivedModules R ⥤ DerivedModules R :=
  (derivedTensorProductFunctor R).flip.obj
    ((DerivedCategory.singleFunctor (Modules R) 0).obj F)

/-- **`- ⊗_O^{L} F` preserves bounded above objects**, with no shift of the bound: a sheaf of
`O`-modules in degree zero lies in `D^{≤ 0}(Mod(O))`, so right t-exactness of the derived
tensor product adds nothing to the bound. -/
theorem isLE_derivedTensorSingle (F : Modules R) (M : DerivedModules R) (m : ℤ) [M.IsLE m] :
    ((derivedTensorSingle R F).obj M).IsLE m := by
  have h := isLE_derivedTensorProductFunctor R M
    ((DerivedCategory.singleFunctor (Modules R) 0).obj F) m 0
  rw [add_zero] at h
  exact h

/-- **Derived tensoring preserves a cohomological approximation.** If `H^i(α)` is an
isomorphism in every degree `> n` and a surjection in degree `n`, then the same holds of
`H^i(α ⊗_O^{L} 1_F)`.

The third vertex of the cocone triangle of `α` lies in `D^{≤ n - 1}(Mod(O))` precisely because
of the hypotheses, derived tensoring keeps it there, and the image triangle is distinguished
because `- ⊗_O^{L} F` is exact; so the dictionary read backwards gives both conclusions at
once. -/
theorem approximation_derivedTensorSingle {K L : DerivedModules R} (α : K ⟶ L) (F : Modules R)
    (n : ℤ)
    (hiso : ∀ i : ℤ, n < i → IsIso ((DerivedCategory.homologyFunctor (Modules R) i).map α))
    (hepi : Epi ((DerivedCategory.homologyFunctor (Modules R) n).map α)) :
    (∀ i : ℤ, n < i → IsIso ((DerivedCategory.homologyFunctor (Modules R) i).map
        ((derivedTensorSingle R F).map α))) ∧
      Epi ((DerivedCategory.homologyFunctor (Modules R) n).map
        ((derivedTensorSingle R F).map α)) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle α
  have hZLE : Z.IsLE (n - 1) :=
    DerivedCategory.triangle_obj₃_isLE_of_approximation _ hT n hiso hepi
  exact DerivedCategory.approximation_of_triangle_isLE _
    ((derivedTensorSingle R F).map_distinguished _ hT) n (isLE_derivedTensorSingle R F Z (n - 1))

/-- **Stacks 0DIV (2), the surjection.** If `H^i(α)` is an isomorphism in every degree `> n`
and a surjection in degree `n`, then `H^n(α ⊗_O^{L} 1_F)` is a surjection. -/
@[stacks 0DIV "tensoring keeps the surjection in the degree"]
theorem epi_homologyMap_derivedTensorSingle
    {K L : DerivedModules R} (α : K ⟶ L) (F : Modules R) (n : ℤ)
    (hiso : ∀ i : ℤ, n < i → IsIso ((DerivedCategory.homologyFunctor (Modules R) i).map α))
    (hepi : Epi ((DerivedCategory.homologyFunctor (Modules R) n).map α)) :
    Epi ((DerivedCategory.homologyFunctor (Modules R) n).map
      ((derivedTensorSingle R F).map α)) :=
  (approximation_derivedTensorSingle R α F n hiso hepi).2

end DCAG.DerivedTensor.RingedSite

end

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
`O`-modules, placed in degree zero, and let `n` be an integer. If `H^i(α)` is an isomorphism for
every `i > n` and a surjection for `i = n`, then so is `H^i(α ⊗_O^{L} 1_F)`.

The hypothesis says that the third vertex of the triangle of `α` lies in `D^{≤ n - 1}(Mod(O))`. The
functor `- ⊗_O^{L} F` is exact and right t-exact, so it keeps the triangle and this bound.

## Main definitions

* `DCAG.DerivedTensor.RingedSite.derivedTensorSingle`: the functor `- ⊗_O^{L} F` on
  `D(Mod(O))` attached to a sheaf of `O`-modules `F`.

## Main results

* `DCAG.DerivedTensor.RingedSite.isLE_derivedTensorSingle`: `- ⊗_O^{L} F` preserves
  `D^{≤ m}(Mod(O))`.
* `DCAG.DerivedTensor.RingedSite.approximation_derivedTensorSingle`: the statement, and
  `DCAG.DerivedTensor.RingedSite.epi_homologyMap_derivedTensorSingle`: its part in degree `n`.

## Implementation notes

`K` and `L` need not be bounded above.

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
degree zero: the functor `- ⊗_O^{L} F` on `D(Mod(O))`. -/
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

/-- If `H^i(α)` is an isomorphism in every degree `> n` and a surjection in degree `n`, then
`H^n(α ⊗_O^{L} 1_F)` is a surjection ([Stacks, Tag 0DIV], (2)). -/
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

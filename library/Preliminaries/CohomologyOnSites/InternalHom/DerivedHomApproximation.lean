/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackPseudoCoherent
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomBoundedBelow
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation

/-!
# The derived internal Hom out of an approximation

Let `(C, O)` be a ringed site and `P ⟶ M` a morphism of `D(O)` that is an isomorphism on `H^i` for
`i > m` and surjective on `H^m`. Let `L ∈ D(O)` have `H^i(L) = 0` for `i < b`. Then
`RSheafHom(M, L) ⟶ RSheafHom(P, L)` is an isomorphism on `H^n` for `n < b - m`.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_homologyMap_derivedSheafHom_map_of_approximation`: this
  statement.

## References

* [Stacks Project, Tag 08JC](https://stacks.math.columbia.edu/tag/08JC)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `α : P ⟶ M` be an isomorphism on `H^i` for `i > m` and surjective on `H^m`, and let `H^i(L)
= 0` for `i < b`. Then `RSheafHom(M, L) ⟶ RSheafHom(P, L)` is an isomorphism on `H^n` for `n < b -
m`. -/
theorem isIso_homologyMap_derivedSheafHom_map_of_approximation
    {P M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (α : P ⟶ M) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i →
      IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringSheaf X.O)) i).map α))
    (hepi : Epi ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (ringSheaf X.O)) m).map α))
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (b n : ℤ) (hL : L.IsGE b) (hn : n < b - m) :
    IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringSheaf X.O)) n).map
      (((derivedSheafHomBifunctor X).map α.op).app L)) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle α
  have hZ : Z.IsLE (m - 1) :=
    DerivedCategory.triangle_obj₃_isLE_of_approximation _ hT m hiso hepi
  have hHL : (((derivedSheafHomBifunctor X).obj (op Z)).obj L).IsGE (b - (m - 1)) :=
    isGE_derivedSheafHom X Z L (m - 1) b hZ hL
  obtain ⟨δ, hT₂⟩ := exists_distinguished_derivedSheafHom X L (Triangle.mk α g h) hT
  exact DerivedCategory.isIso_homologyMap_mor₂_of_isGE₁ _ hT₂ n (b - (m - 1)) hHL (by lia)

end AlgebraicGeometry.RingedSite

end

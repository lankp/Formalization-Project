/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/TruncGEOfIsLESingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The top truncation of a bounded above object is its top cohomology in a single degree

Let `C` be an abelian category and let `E` be an object of `D(C)` with `E` in `D^{≤n}`.  Then the
truncation `τ^{≥n}E` has its cohomology concentrated in degree `n`, where it is `Hⁿ(E)`, and is
therefore `Hⁿ(E)` placed in degree `n`:
```
τ^{≥n}E ≅ Hⁿ(E)[-n],      τ^{≥0}(E⟦n⟧) ≅ Hⁿ(E)[0].
```
The second form is the one the induction of Stacks 08HE (2) ⇒ (1) consumes: the local lifting step
`AlgebraicGeometry.exists_lift_truncGEπ_zero_cofan_of_isAffineOpen` is stated at truncation degree
`0` — the obstruction it kills is the degree-`1` cohomology of `τ^{<a}`, which vanishes only for
`a ≤ 1` — so the shift is carried by the object and a surjection `𝒪^{⊕t} ⟶ Hⁿ(E)` has to be read
as a morphism into `τ^{≥0}(E⟦n⟧)`.

## Main definitions

* `DerivedCategory.truncGEIsoSingleHomologyOfIsLE`: `τ^{≥n}E ≅ Hⁿ(E)[-n]` for `E` in `D^{≤n}`.

## Implementation notes

Both isomorphisms are read off the natural isomorphism
`DerivedCategory.truncGELTIsoHomologyFunctorCompSingleFunctor`, which identifies the *one-step*
truncation `τ^{≥q}τ^{<q+1}` with `H^q ⋙ single q`.  The hypothesis `E ∈ D^{≤n}` is exactly what
makes `τ^{<n+1}E ⟶ E` invertible, by Mathlib's
`CategoryTheory.Triangulated.TStructure.isLE_iff_isIso_truncLTι_app`, and so removes the inner
truncation.

The shift form is obtained by applying the unshifted one to `E⟦n⟧`, which is in `D^{≤0}` by
`CategoryTheory.Triangulated.TStructure.isLE_shift`, and then moving the degree with the shift
sequence of the homology functor: `(homologyFunctor C 0).shiftIso n 0 n` is the identification
`H⁰(E⟦n⟧) ≅ Hⁿ(E)`.

## References

* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **The top truncation of a bounded above object is its top cohomology placed in that degree**:
for `E` in `D^{≤n}` there is an isomorphism `τ^{≥n}E ≅ Hⁿ(E)[-n]`.

Since `E` is `≤ n`, the map `τ^{<n+1}E ⟶ E` is an isomorphism, so `τ^{≥n}E` is the one-step
truncation `τ^{≥n}τ^{<n+1}E`, which is
`DerivedCategory.truncGELTIsoHomologyFunctorCompSingleFunctor`. -/
@[sga "4 XVIII 2.14.2" "more general"]
public def truncGEIsoSingleHomologyOfIsLE (E : DerivedCategory C) (n : ℤ)
    [TStructure.t.IsLE E n] :
    (TStructure.t.truncGE n).obj E ≅
      (singleFunctor C n).obj ((homologyFunctor C n).obj E) :=
  haveI : IsIso ((TStructure.t.truncLTι (n + 1)).app E) :=
    (TStructure.t.isLE_iff_isIso_truncLTι_app n (n + 1) rfl E).1 inferInstance
  ((TStructure.t.truncGE n).mapIso (asIso ((TStructure.t.truncLTι (n + 1)).app E))).symm ≪≫
    (truncGELTIsoHomologyFunctorCompSingleFunctor n).app E

end DerivedCategory

end

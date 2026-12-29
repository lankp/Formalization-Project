/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/DistinguishedTriangles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
import Preliminaries.Tags.StacksAttribute

/-!
# Tor amplitude along a distinguished triangle

Let `(C, O)` be a ringed site, let `T` be a derived tensor product on `D(O)` and let
`K ⟶ L ⟶ M ⟶ K[1]` be a distinguished triangle in `D(O)`. Tor amplitude of two of the three
vertices forces Tor amplitude of the third, in the three combinations of intervals for which
the long exact cohomology sequence of `- ⊗^L_O F[0]` closes up.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_obj₁`: Tor amplitude of `L` in
  `[a + 1, b + 1]` and of `M` in `[a, b]` give Tor amplitude of `K` in `[a + 1, b + 1]`.

## Implementation notes

The only property of the derived tensor product used is that `- ⊗^L_O F[0]` is an exact functor
of triangulated categories, which is the `commShift_left` and `exact_left` data of
`DCAG.SheafOfModules.DerivedTensorProduct`; the three statements are therefore proved by one
application each of the long exact sequence of a homological functor on the image triangle.

## References

* [Stacks Project, Tag 08G2](https://stacks.math.columbia.edu/tag/08G2)
* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

universe u v w d

namespace DCAG.SheafOfModules.DerivedTensorProduct

variable {X : RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

variable (T : DerivedTensorProduct.{u, v, w, d} X)

/-- **Stacks 08G2 (3).** In a distinguished triangle `K ⟶ L ⟶ M ⟶ K[1]` of `D(O)`, if `L` has
Tor amplitude in `[a + 1, b + 1]` and `M` has Tor amplitude in `[a, b]`, then `K` has Tor
amplitude in `[a + 1, b + 1]`. -/
@[stacks 08G2 "(3)"]
theorem hasTorAmplitude_obj₁
    (tri : Triangle (RingedSite.DerivedModules.{u, v, w, d} X))
    (htri : tri ∈ distinguishedTriangles) (a b : ℤ)
    (hL : HasTorAmplitude T tri.obj₂ (a + 1) (b + 1))
    (hM : HasTorAmplitude T tri.obj₃ a b) :
    HasTorAmplitude T tri.obj₁ (a + 1) (b + 1) := by
  rw [hasTorAmplitude_iff_lt_or_lt] at hL hM ⊢
  intro F i hi
  -- exactness at `H^i(Φ K)` in `H^{i-1}(Φ M) ⟶ H^i(Φ K) ⟶ H^i(Φ L)`
  have hex := (DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X)
    0).homologySequence_exact₁ ((T.tensorModule F).mapTriangle.obj tri)
    ((T.tensorModule F).map_distinguished tri htri) (i - 1) i (by omega)
  refine hex.isZero_X₂ ?_ ((hL F i hi).eq_of_tgt _ _)
  exact (hM F (i - 1) (by omega)).eq_of_src _ _

end DCAG.SheafOfModules.DerivedTensorProduct

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/DerivedAdjunctionOfToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom

/-!
# The derived adjunction of a morphism of ringed topoi

Let `f : (Sh(C), O) ⟶ (Sh(D), O')` be a morphism of ringed topoi. The derived inverse image `Lf^*`
is left adjoint to the derived direct image `Rf_*`, and the counit of this adjunction is induced by
the counit `f^* f_* ⟶ 𝟙`: for a complex `K` of `O`-modules the square

```
Lf^* f_* K  ⟶ f^* f_* K
    ↓              ↓
Lf^* Rf_* K ⟶      K
```

commutes in `D(O)`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.kFlatLeftDerivedPullback`: the K-flat complexes with
  flat terms as resolutions for `f^*`.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction`: the adjunction `Lf^* ⊣ Rf_*`.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction_counit_fac`: the square.

## Implementation notes

A morphism of ringed topoi is here a morphism of the topoi, not a functor of the sites. The results
for functors of the sites are in `DCAG.Cohomology.DerivedPullbackOnRingedTopoi`.

## References

* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)

noncomputable section

universe v u w v' u' w'

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

open AlgebraicGeometry.RingedToposHom

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]
  [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))]

/-- The K-flat complexes with flat terms as resolutions that compute the derived inverse image along
`f`. Source: [Stacks Project, Tag 06YY]. -/
def kFlatLeftDerivedPullback (f : RingedToposHom X Y) : LeftDerivedPullback f :=
  LeftDerivedPullback.ofResolving f (IsKFlat (Y := Y))
    (fun M ↦ hasResolutions_isKFlat (Y := Y) M)
    (fun s hs hK hM ↦ pullbackInvertsQuasiIso_isKFlat f s hs hK hM)

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

/-- The derived inverse image `Lf^*` along a morphism of ringed topoi is left adjoint to the derived
direct image `Rf_*`. Source: [Stacks Project, Tag 07A6]. -/
@[stacks 07A6 "for a morphism of ringed topoi given by a morphism of the topoi"]
def derivedAdjunction (f : RingedToposHom X Y) :
    derivedPullback f ⊣ derivedPushforward (X := X) (Y := Y) f :=
  derivedPullbackPushforwardAdjunction f (kFlatLeftDerivedPullback f)

/-- For a complex `K` of `O`-modules the square of `Lf^* f_* K ⟶ f^* f_* K ⟶ K` and
`Lf^* f_* K ⟶ Lf^* Rf_* K ⟶ K` commutes in `D(O)`. Source: [Stacks Project, Tag 0FPI]. -/
@[stacks 0FPI "for a morphism of ringed topoi given by a morphism of the topoi"]
theorem derivedAdjunction_counit_fac (f : RingedToposHom X Y)
    (K : HomotopyCategory (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ)) :
    (derivedPullback f).map
        (((pushforwardOnHomotopy (X := X) (Y := Y) f).totalRightDerivedUnit DerivedCategory.Qh
          (moduleQuasiIso X)).app K) ≫
        (derivedAdjunction f).counit.app (DerivedCategory.Qh.obj K) =
      (derivedPullbackComparison f).app ((pushforwardMapHomotopy f).obj K) ≫
        DerivedCategory.Qh.map ((pullbackAdjPushforwardMapHomotopy f).counit.app K) :=
  derivedPullbackPushforwardAdjunction_counit_fac f (kFlatLeftDerivedPullback f) K

end DCAG.Cohomology.DerivedPullbackOfToposHom

end

end

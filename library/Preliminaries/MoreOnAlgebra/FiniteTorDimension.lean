/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/FiniteTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
public import Preliminaries.MoreOnAlgebra.MateReduction
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
import all Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified

/-!
# The finite-Tor-dimension case of Stacks 0BZM

Let `R → A` and `R → R'` be Tor-independent ring maps and `A' = A ⊗_R R'`. Stacks 0BZM asserts
that the base-change morphism of Stacks 0E29 is invertible at every bounded-below object of
`D(R)` when `A` is pseudo-coherent over `R` and `R'` has *finite Tor dimension* over `R`. The
reduction of Stacks 0E2A, carried out in
`StacksFrontier.RingTheory.Dualizing.BaseChangeComparison.BridgeA.MateSquare`, brings that assertion
down to one commuting square plus invertibility of the derived-Hom base-change morphism of
Stacks 0E1X at the algebra, and the latter is supplied by Stacks 0A6A. Of the four cases of
Stacks 0A6A, the one Stacks 0BZM needs is case (4): finite Tor dimension of the base change,
pseudo-coherence of the first argument, boundedness below of the second.

This file instantiates case (4), and relates the hypotheses as Stacks 0BZM states them to the
hypotheses as Stacks 0A6A reads them. Stacks 0A6A reads both conditions on the algebra in the
common module universe that the three rings force, with the ring moved into that universe by
`ULift`; Stacks 0BZM states them for `A` and `R'` in their own universes. So:

* pseudo-coherence of `A` as an `R`-module is carried up to pseudo-coherence of the degree-zero
  complex on `ULift A` by `DCAG.PseudoCoherence.ulift_preserves_pseudoCoherent`, after
  the two `R`-module structures on `ULift A` — universe lift of the algebra, and restriction of
  scalars of `ULift A` over `A` — are identified;
* finite Tor dimension of `R'` over `R`, read off an arbitrary
  `DCAG.TorAmplitude.CertifiedDerivedTensoring` as in Stacks 0652, is carried to the
  canonical derived tensor product of the lifted ring, which is the form Stacks 0A6A case (4) is
  stated in.

## Main definitions

* `Dualizing.uliftAlgebraRestrictScalarsIso` — the universe lift of an algebra, as a module over
  the base ring, is the restriction of scalars of the universe lift of the algebra over itself.

## Implementation notes

The derived extension functors and the morphisms exhibiting their universal properties are
arguments, exactly as in `Dualizing.derivedHomBaseChange`, so nothing here depends on a choice of
model for unbounded derived extension of scalars.

Finite Tor dimension is read at the module universe that the three rings force, rather than at
the universe of `R'` alone. The two are different propositions and the second does not imply the
first: Tor amplitude at a larger module universe is tested against more modules, and the only
route from the smaller condition to the larger one is the flat-representative characterisation of
Stacks 0654, whose proof needs enough projectives in the module category — that is, it needs the
module universe to contain the ring's.

## References

* [Stacks Project, Tag 0BZM](https://stacks.math.columbia.edu/tag/0BZM)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0A6A](https://stacks.math.columbia.edu/tag/0A6A)
* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Tag 064Q](https://stacks.math.columbia.edu/tag/064Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open DCAG.PseudoCoherence DCAG.TorAmplitude DCAG.DerivedHom.BaseChangeIso
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

universe uR uA uRp v

namespace Dualizing

attribute [local instance] Algebra.TensorProduct.rightAlgebra

attribute [local instance] extendScalarsAdditiveOfRingHom

/-- The universe lift of an algebra `A`, viewed as a module over the base ring `R`, is the
restriction of scalars along `R → A` of the universe lift of `A` as a module over itself. Both
carriers are `ULift A`, and the identity map is `R`-linear by `Algebra.smul_def`. -/
noncomputable def uliftAlgebraRestrictScalarsIso
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] [Algebra R A] :
    (ModuleCat.uliftFunctor.{max v uR uA, uA} R).obj (ModuleCat.of R A) ≅
      (ModuleCat.restrictScalars (algebraMap R A)).obj
        (ModuleCat.of A (ULift.{max v uR uA, uA} A)) where
  hom := ConcreteCategory.ofHom (C := ModuleCat R)
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => ULift.ext (Algebra.smul_def r x.down) }
  inv := ConcreteCategory.ofHom (C := ModuleCat R)
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => ULift.ext (Algebra.smul_def r x.down).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

end Dualizing

end

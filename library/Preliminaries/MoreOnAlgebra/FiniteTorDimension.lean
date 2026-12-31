/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/FiniteTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.BaseChangeComparison
public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
import all Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified

/-!
# The universe lift of an algebra as a module

For a ring map `R → A`, the lift of `A` to a larger universe as an `R`-module is the restriction of
its lift as an `A`-module.

## Main definitions

* `Dualizing.uliftAlgebraRestrictScalarsIso` — the universe lift of an algebra, as a module over
  the base ring, is the restriction of scalars of the universe lift of the algebra over itself.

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
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ ULift.ext (Algebra.smul_def r x.down) }
  inv := ConcreteCategory.ofHom (C := ModuleCat R)
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ ULift.ext (Algebra.smul_def r x.down).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

end Dualizing

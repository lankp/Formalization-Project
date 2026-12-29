/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pushout/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.MoreOnAlgebra.FibreProduct

/-!
# The affine local model for a pushout along a closed immersion

Let `g : A →+* C` be a surjection of commutative rings and let `f : B →+* C` be any ring map.
The fibre product `D = B ×_C A` is the affine local model for the pushout of
`Spec B ← Spec C → Spec A` along the closed immersion `Spec C → Spec A`: the square of rings

```
D ---> B
|      |
v      v
A ---> C
```

is *cocartesian*, so that applying `Spec` turns it into a cartesian square of affine schemes,
the projection `D → B` is surjective, so that `Spec B → Spec D` is a closed immersion, and the
projection `D → A` is integral as soon as `f` is, so that `Spec A → Spec D` is integral.

This is the algebraic input shared by the two pushout constructions of
[Stacks Project, Tag 07RT] (a thickening and an affine morphism) and
[Stacks Project, Tag 0E25] (a closed immersion and an integral morphism); neither extra
hypothesis on `f` is needed for the cocartesian square itself.

## Main results

* `DCAG.Pushout.isPullback_ofHom_pullback` is the cartesian square of rings, which needs no
  hypothesis on `f` or `g`.
* `DCAG.Pushout.isClosedImmersion_specMap_pullbackFst`: the map `Spec B → Spec D` is a
  closed immersion.
* `DCAG.Pushout.isIntegralHom_specMap_pullbackSnd`: the map `Spec A → Spec D` is integral
  when `f` is integral.

## Implementation notes

The fibre product is Mathlib's `RingHom.pullback`, a subring of `B × A`, with projections
`RingHom.pullbackFst` and `RingHom.pullbackSnd`.  It is the same subring as the point of
`CommRingCat.pullbackCone`, so the statements here can be fed to the results of
`Preliminaries.MoreOnAlgebra.FibreProduct` directly.

The cocartesian square is proved by hand rather than by exhibiting `C` as a tensor product: the
mediating map out of `C` is obtained from `RingHom.liftOfSurjective`, the hypothesis
`RingHom.ker g ≤ RingHom.ker v` being supplied by the elements `(0, a)` of the fibre product,
which exist precisely because `g a = 0`.  Equality with the first leg uses surjectivity of `g`
once more, to lift `f b` to an element of `A` and hence `b` to an element of the fibre product.

What is *not* proved here is the universal property of [Stacks Project, Tag 0ET0]: that
`Spec (B ×_C A)` is the pushout of `Spec B ← Spec C → Spec A` in the category of all schemes,
rather than only in affine schemes, where it is `DCAG.Pushout.isPullback_ofHom_pullback` read
in the opposite category.  The source proves it by exhibiting the underlying topological space
as the pushout of topological spaces, which is
`Preliminaries.MoreOnAlgebra.FibreProduct.Spectrum`, identifying the structure sheaf with the fibre
product of the two direct images, and then constructing the mediating morphism of locally
ringed spaces by hand.  Only the first of those three steps is available.

## References

* [Stacks Project, Tag 07RT](https://stacks.math.columbia.edu/tag/07RT)
* [Stacks Project, Tag 0E1S](https://stacks.math.columbia.edu/tag/0E1S)
* [Stacks Project, Tag 0E25](https://stacks.math.columbia.edu/tag/0E25)
* [Stacks Project, Tag 0ET0](https://stacks.math.columbia.edu/tag/0ET0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Pushout

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- A pair `(b, a)` with `g a = f b` is an element of the fibre product `B ×_C A`. -/
theorem mem_pullback_iff (f : B →+* C) (g : A →+* C) (b : B) (a : A) :
    (b, a) ∈ f.pullback g ↔ f b = g a := by
  simp

/-- The fibre product square of rings is cartesian. -/
theorem isPullback_ofHom_pullback (f : B →+* C) (g : A →+* C) :
    IsPullback (CommRingCat.ofHom (f.pullbackFst g)) (CommRingCat.ofHom (f.pullbackSnd g))
      (CommRingCat.ofHom f) (CommRingCat.ofHom g) :=
  IsPullback.of_isLimit
    (CommRingCat.pullbackConeIsLimit (CommRingCat.ofHom f) (CommRingCat.ofHom g))

/-- **The closed immersion.** The map `Spec B → Spec (B ×_C A)` is a closed immersion, because
the projection `B ×_C A → B` is surjective. -/
theorem isClosedImmersion_specMap_pullbackFst (f : B →+* C) (g : A →+* C)
    (hg : Function.Surjective g) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (f.pullbackFst g))) :=
  IsClosedImmersion.spec_of_surjective _
    (RingHom.surjective_pullbackFst_of_surjective f g hg)

/-- **The integral morphism.** The map `Spec A → Spec (B ×_C A)` is integral, because the
projection `B ×_C A → A` is an integral ring map (Tag 0E1S). -/
theorem isIntegralHom_specMap_pullbackSnd (f : B →+* C) (g : A →+* C)
    (hg : Function.Surjective g) (hf : f.IsIntegral) :
    IsIntegralHom (Spec.map (CommRingCat.ofHom (f.pullbackSnd g))) :=
  IsIntegralHom.SpecMap_iff.mpr
    (RingFibreProduct.pullback_snd_isIntegral_of_surjective f g hg hf)

end DCAG.Pushout

end

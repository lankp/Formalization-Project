/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pushout/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Preliminaries.MoreOnAlgebra.FibreProduct

/-!
# The fibre product of rings and its spectrum

Let `g : A →+* C` be surjective and `f : B →+* C` a ring map, with fibre product `D = B ×_C A`.

## Main results

* `DCAG.Pushout.isPullback_ofHom_pullback`: the square of `D`, `B`, `A`, `C` is cartesian.
* `DCAG.Pushout.isClosedImmersion_specMap_pullbackFst`: `Spec B ⟶ Spec D` is a closed immersion.
* `DCAG.Pushout.isIntegralHom_specMap_pullbackSnd`: `Spec A ⟶ Spec D` is integral if `f` is.

## References

* [Stacks Project, Tag 07RT](https://stacks.math.columbia.edu/tag/07RT)
* [Stacks Project, Tag 0E1S](https://stacks.math.columbia.edu/tag/0E1S)
* [Stacks Project, Tag 0E25](https://stacks.math.columbia.edu/tag/0E25)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Pushout

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- A pair `(b, a)` is in the fibre product `B ×_C A` if and only if `f b = g a`. -/
theorem mem_pullback_iff (f : B →+* C) (g : A →+* C) (b : B) (a : A) :
    (b, a) ∈ f.pullback g ↔ f b = g a := by
  simp

/-- The square of the fibre product of rings is cartesian. -/
theorem isPullback_ofHom_pullback (f : B →+* C) (g : A →+* C) :
    IsPullback (CommRingCat.ofHom (f.pullbackFst g)) (CommRingCat.ofHom (f.pullbackSnd g))
      (CommRingCat.ofHom f) (CommRingCat.ofHom g) :=
  IsPullback.of_isLimit
    (CommRingCat.pullbackConeIsLimit (CommRingCat.ofHom f) (CommRingCat.ofHom g))

/-- For `g` surjective, `Spec B ⟶ Spec (B ×_C A)` is a closed immersion. -/
theorem isClosedImmersion_specMap_pullbackFst (f : B →+* C) (g : A →+* C)
    (hg : Function.Surjective g) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (f.pullbackFst g))) :=
  IsClosedImmersion.spec_of_surjective _
    (RingHom.surjective_pullbackFst_of_surjective f g hg)

/-- For `g` surjective and `f` integral, `Spec A ⟶ Spec (B ×_C A)` is integral.  See also [Stacks,
Tag 0E1S]. -/
theorem isIntegralHom_specMap_pullbackSnd (f : B →+* C) (g : A →+* C)
    (hg : Function.Surjective g) (hf : f.IsIntegral) :
    IsIntegralHom (Spec.map (CommRingCat.ofHom (f.pullbackSnd g))) :=
  IsIntegralHom.SpecMap_iff.mpr
    (RingFibreProduct.pullback_snd_isIntegral_of_surjective f g hg hf)

end DCAG.Pushout

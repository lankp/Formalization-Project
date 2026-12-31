/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/NilpotentCertified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Stacks 0H75 at the three-field certificate of Stacks 0652

Let `R' → R` be a surjective map of commutative rings whose kernel is a nilpotent ideal, let `K` be
an object of `D(R')` and let `L` be derived extension of scalars along `R' → R`. Then `L.obj K` has
Tor amplitude in `[a, b]` if and only if `K` does.

## References

* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
* [Stacks Project, Tag 0H75](https://stacks.math.columbia.edu/tag/0H75)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace DCAG.TorAmplitude

universe u v w q₁ q₂

attribute [local instance] HasDerivedCategory.standard

/-! ### Moving a ring map into the common module universe -/

/-- Extension of scalars along a map of rings in two independent universes is additive: it is a
left adjoint of restriction of scalars, which is additive. The instance is what lets termwise
extension of scalars be read on cochain complexes at the free module universe of the source
statement. -/
instance additive_extendScalars_free {R' : Type u} {R : Type v} [CommRing R'] [CommRing R]
    (f : R' →+* R) : (ModuleCat.extendScalars.{u, v, max u v w} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{max u w, u, v} f).left_adjoint_additive

end DCAG.TorAmplitude

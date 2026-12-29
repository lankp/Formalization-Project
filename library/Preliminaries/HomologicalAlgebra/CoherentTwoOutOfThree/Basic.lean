/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentTwoOutOfThree/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Two out of three along a long exact sequence, and the second step of [Stacks, Tag 02O5]

Let `E` be a cohomological `δ`-functor from an abelian category `𝒜` to an abelian category `ℬ`
([Stacks, Tag 010Q], `CategoryTheory.DeltaFunctor`) and let `P` be a weak Serre subcategory of
`ℬ` ([Stacks, Tag 0754], `CategoryTheory.ObjectProperty.IsWeakSerreClass`). For a short exact
sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of `𝒜`, write `Q(Xᵢ)` for *"`Eⁿ(Xᵢ)` lies in `P` for every
`n`"*. Then `Q` holds for any one of the three terms as soon as it holds for the other two:
each `Eⁿ(Xᵢ)` is the middle term of a five term exact subsequence of

`0 ⟶ E⁰(X₁) ⟶ E⁰(X₂) ⟶ E⁰(X₃) ⟶ E¹(X₁) ⟶ E¹(X₂) ⟶ ⋯`

whose other four terms are among the hypotheses, and `P.prop_obj₂_of_exact` is exactly the
defining property of a weak Serre subcategory in [Stacks, Tag 02MO] (2).

Specialised to `E = R ⁱ f_*` and `P =` coherence (a weak Serre subcategory by
`SheafOfModules.coherentModules_isWeakSerreClass`, [Stacks, Tag 01BY] (5)), this is the second
paragraph of the proof of [Stacks, Tag 02O5].

## Main results

* `DCAG.AlgebraicGeometry.CoherentTwoOutOfThree.isWeakSerreClass_isCoherent`: coherence as a
  weak Serre subcategory of `X.Modules`.

## Implementation notes

This file does not prove [Stacks, Tag 02O5]: every statement assumes coherence of the higher
direct images for two of the three terms of a short exact sequence and concludes it for the
third, so no tag is registered here.

The degree-zero cases are not instances of the five term argument: `E⁰(X₁)` is a kernel of
`E⁰(X₂) ⟶ E⁰(X₃)` by `mono_map_f`, and for `E⁰(X₂)` the sequence is padded on the left by the
zero object, which `P` contains.

`AlgebraicGeometry.Scheme.Modules` is a definition for `SheafOfModules X.ringCatSheaf` with its
own `Category` and `Abelian` instances, and instance search does not find
`SheafOfModules.coherentModules_isWeakSerreClass` at `X.Modules`;
`isWeakSerreClass_isCoherent` is the same term with the `X.Modules` type declared.

The coherence predicate is `_root_.SheafOfModules.IsCoherent` ([Stacks, Tag 01BV]), bridged to
`DCAG.SheafOfModules.IsCoherent` by `SheafOfModules.isCoherent_iff`.

Only the existence of a `δ` making the long sequence exact is used, so the `δ`-functor is built
inside the proofs and the statements mention only `Functor.rightDerived`.

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 01Y0](https://stacks.math.columbia.edu/tag/01Y0)
* [Stacks Project, Tag 01Y1](https://stacks.math.columbia.edu/tag/01Y1)
* [Stacks Project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 0754](https://stacks.math.columbia.edu/tag/0754)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ZeroObject
open AlgebraicGeometry

universe v v' u u'

namespace DCAG.AlgebraicGeometry.CoherentTwoOutOfThree

attribute [local instance] HasDerivedCategory.standard

/-- Coherent modules form a weak Serre subcategory of `X.Modules`. -/
@[sga "6 IV 2.4" "special case"]
instance isWeakSerreClass_isCoherent (X : AlgebraicGeometry.Scheme.{u}) :
    ObjectProperty.IsWeakSerreClass
      (fun M : X.Modules => _root_.SheafOfModules.IsCoherent M) :=
  _root_.SheafOfModules.coherentModules_isWeakSerreClass

end DCAG.AlgebraicGeometry.CoherentTwoOutOfThree

end

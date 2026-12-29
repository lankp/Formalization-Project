/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedBelowCoreflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# `D⁺(ℬ) ≌ D⁺_ℬ(𝒜)` for an exact subcategory with a coreflection

Let `𝒜` be an abelian category and let `ℬ ⊆ 𝒜` be the full subcategory cut out by an object
property `P` closed under kernels, cokernels and finite products, so that `ℬ` is abelian and the
inclusion `i = P.ι` is exact. The inclusion induces the comparison functor

`D⁺(ℬ) ⟶ D⁺_ℬ(𝒜) ⊆ D(𝒜)`

onto the strictly full subcategory `DerivedCategoryB.derivedCategoryBPlus P` of bounded below
objects all of whose cohomology objects lie in `ℬ` ([Stacks, Tag 06UP]). This file proves that
the comparison is an equivalence as soon as `i` admits a right adjoint whose total right derived
functor inverts it *on the heart*: that is, given a right adjoint `Ψ` of the derived functor on
bounded below objects whose unit and counit are invertible on single objects, the comparison is
an equivalence.

This is the formal content of the proof of [Stacks, Tag 06ZV], where `𝒜` is the category of
`𝒪`-modules on the big site of an affine scheme, `ℬ = Adeq(𝒪)`, and `Ψ = RA` for the adequator
`A` of [Stacks, Tag 06ZS]: the source passes from the heart to all of `D⁺` by a spectral
sequence argument (Derived Categories, Lemma [Stacks, Tag 015J]), and the dévissage along the
truncation triangles below is the same passage, carried out on the derived category directly.

## Implementation notes

The dévissage is the bounded below one: an object of `D⁺(C)` has cohomology in a possibly
infinite range of degrees, so the window induction `DerivedCategory.Plus.prop_of_isGE_of_isLE`
has to be followed by a per-degree argument along the truncation triangle at the degree under
inspection. That second step is where the two functors are required to preserve boundedness
below; for the comparison functor this is proved below, and for `Ψ` it is a hypothesis, there
being no class recording it.

The analogous statement for endofunctors of the *unbounded* derived category is
`CategoryTheory.NatTrans.isIso_app_of_isGE` of
`library/Preliminaries/DerivedCategories/DerivedCategory/BoundedBelowNaturalTransformations.lean`.
It does
not apply here: a total right derived functor is defined on `D⁺(𝒜)` only, so the composites
whose unit and counit are at stake are endofunctors of the bounded below derived categories and
of nothing larger.

`CategoryTheory.Functor.mapDerivedCategoryPlus` carries no `Functor.CommShift` or
`Functor.IsTriangulated` instance in the library; both hold because it is a lift of an exact
functor through a triangulated subcategory, and they are recorded here.

The equivalence is produced from the comparison functor by
`CategoryTheory.Functor.asEquivalence`, so that its functor field is the comparison functor
itself rather than something isomorphic to it, and its inverse field is
`CategoryTheory.Functor.inv` of that functor; both are pinned by `rfl`. The quasi-inverse of the
source's proof is `Ψ` restricted to `D⁺_ℬ(𝒜)`, which is isomorphic to
`CategoryTheory.Functor.inv` of the comparison functor because the counit exhibits it as a
right adjoint of an equivalence; that isomorphism is not spelled out, the inverse being
determined up to unique isomorphism by the comparison functor itself.

## References

* [Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
* [Stacks Project, Tag 06UQ](https://stacks.math.columbia.edu/tag/06UQ)
* [Stacks Project, Tag 08J5](https://stacks.math.columbia.edu/tag/08J5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

universe v u v' u'

namespace CategoryTheory.Functor

/-! ### Exact functors and boundedness below -/

section Exact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **An exact functor preserves boundedness below.** Its action on the derived category
commutes with cohomology, so the degrees in which the cohomology vanishes are unchanged. -/
theorem isGE_obj_mapDerivedCategory (X : DerivedCategory C) (n : ℤ) (hX : X.IsGE n) :
    (F.mapDerivedCategory.obj X).IsGE n := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact (F.map_isZero ((DerivedCategory.isGE_iff X n).1 hX i hi)).of_iso
    ((F.mapDerivedCategoryHomologyIso i).app X)

/-- The action of an exact functor on the bounded below derived category commutes with the
shift, being the lift of a shift-compatible functor through a shift-stable subcategory. -/
noncomputable instance commShift_mapDerivedCategoryPlus :
    (F.mapDerivedCategoryPlus).CommShift ℤ := by
  dsimp only [Functor.mapDerivedCategoryPlus]
  infer_instance

/-- The action of an exact functor on the bounded below derived category is triangulated, being
the lift of a triangulated functor through a triangulated subcategory. -/
instance isTriangulated_mapDerivedCategoryPlus :
    (F.mapDerivedCategoryPlus).IsTriangulated := by
  dsimp only [Functor.mapDerivedCategoryPlus]
  infer_instance

end Exact

end CategoryTheory.Functor

end

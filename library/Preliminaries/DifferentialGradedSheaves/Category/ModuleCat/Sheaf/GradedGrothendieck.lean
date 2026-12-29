/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedGrothendieck.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetRightAdjoint

/-!
# The differential graded hull is the shifted cokernel of its unit, and preserves injections

Let `R` be a sheaf of rings on a site and let `A` be a sheaf of differential graded
`R`-algebras.
`Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetRightAdjoint` exhibits
the functor `SheafOfModules.forgetToGradedModule A` which forgets the differential of a right
differential graded `A`-module as a right adjoint (Tag 0FSK), its left adjoint being the
*differential graded hull* `Hull.obj N`, which in degree `n` is `Nⁿ⁻¹ ⊕ Nⁿ` with differential
`(x, y) ↦ (0, x)`; it also proves parts (1) and (3) of
[Stacks, Tag 0FSL](https://stacks.math.columbia.edu/tag/0FSL), that the unit of that adjunction
is a monomorphism and that the hull is acyclic.

This file proves the two remaining assertions of Tag 0FSL:

* part (2), that the differential induces an isomorphism `N ≅ Coker(N ⟶ F(G(N)))[1]`, and
* the last sentence, that the hull of a monomorphism of graded modules is a monomorphism.

## Main definitions

* `SheafOfModules.GradedModule.shiftHom` is the shift `φ[k]` of a homomorphism of graded
  modules, and `SheafOfModules.GradedModule.unshift` the canonical isomorphism
  `N ≅ (N[-1])[1]`.
* `SheafOfModules.GradedModule.ShiftedHom M N k` is a homomorphism `M ⟶ N[k]` presented by its
  homogeneous components, with the graded-linearity law stated as a heterogeneous equality
  because the two target degrees `n + k + i` and `n + i + k` are only propositionally equal;
  `SheafOfModules.GradedModule.ShiftedHom.ofHom` produces one from a homomorphism into `N[k]`.
* `SheafOfModules.Hull.projPiece`, `sectPiece`, `retrPiece` and `dPiece` are the biproduct
  coordinate maps and the differential of the degree-`n` piece of the hull, and
  `SheafOfModules.Hull.proj` the projection onto the first coordinate as a homomorphism of
  graded modules; `SheafOfModules.Hull.hullUnit` is the unit of the hull adjunction.
* `SheafOfModules.hullUniq` is the canonical isomorphism between the hull functor and the left
  adjoint chosen by the `IsRightAdjoint` instance of Tag 0FSK, `SheafOfModules.hullCompIso` its
  image under forgetting differentials, `SheafOfModules.chosenUnit` and
  `SheafOfModules.dChosen` the unit and the differential of that chosen left adjoint, and
  `SheafOfModules.projChosen` the hull's projection transported to it.
* `SheafOfModules.cokerShiftCompare` is the comparison from the cokernel of the unit to the
  shift `N[-1]`.
* `SheafOfModules.cofreeFunctor` is the cofree differential graded module as a functor, with
  `SheafOfModules.cofreeAdjunction` the adjunction of
  `Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits`, and
  `SheafOfModules.hullMap` is its action on the shift of a graded homomorphism, read as a
  morphism of hulls.

## Implementation notes

**The hypotheses.** Part (2) mentions the cokernel of the unit, so it needs graded modules to
have cokernels; those are supplied by
`Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian` under
`HasSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat` at the module
universe, which are the two conditions making `SheafOfModules` abelian and are the standing
convention of the source that a site admits sheafification. The last assertion needs no
hypothesis at all. No universe is specialized: the site, the sheaf of rings, the algebra
components and the module components keep the four independent universes of
`GradedForgetColimits`, and `RingedSite.{u, u, u}` with module universe
`max u v w` is the special case `v = u`, `t = u`, `a = v`, `m = max u v w`.

**The `Mono` reflection.** The last assertion of Tag 0FSL needs the *categorical*
monomorphism `i` to give degreewise monomorphisms. That is
`SheafOfModules.GradedModule.mono_app_of_mono`, which holds with no hypothesis on the site
because each `pieceFunctor` preserves finite limits.

**Two spellings of one object, and why every coordinate map is wrapped.** The degree-`n` piece
of the hull is `Cofree.piece (N[-1]) n = Nⁿ⁻¹ ⊞ Nⁿ` when written through the cofree
construction and `((forgetToGradedModule A).obj (Hull.obj N)).piece n` when written through the
graded-module API. The two are definitionally equal but not syntactically so, and `rw`, `simp`
and `kabstract` all refuse a goal that mixes them — the error is the misleading "target
expression is not type-correct under the `implicit` transparency level". Every statement below
is therefore kept in *one* spelling: the biproduct coordinate maps `biprod.fst`, `biprod.inl`
and `biprod.snd` are wrapped in the definitions `Hull.projPiece`, `Hull.sectPiece` and
`Hull.retrPiece`, whose ascribed types are the graded ones, and the differentials in
`Hull.dPiece` and `dChosen`; the adjunction units, whose types otherwise mention the composite
functor `G ⋙ F`, are wrapped in `Hull.hullUnit` and `chosenUnit`. The leaf identities between
the wrappers are proved by unfolding to the biproduct spelling and never rewritten in.

**The chosen left adjoint.** As in `GradedForgetRightAdjoint`, the `IsRightAdjoint` instance
exposes its left adjoint only through `Exists.choose`, so `Functor.leftAdjoint` is not
`dgHullFunctor`. Both results are therefore proved for `dgHullFunctor` and
`dgHullAdjunction` and then transported along `Adjunction.leftAdjointUniq`, part (2) through
`Adjunction.unit_leftAdjointUniq_hom_app` and the last assertion through
`CategoryTheory.NatIso.naturality_1`.

**Why the hull preserves injections.** Rather than computing the hull functor on morphisms in
biproduct coordinates, it is identified with the cofree functor on the shift by `-1`. The two
agree on objects on the nose, and they agree on a morphism because the hull adjunction's
hom-bijection makes a morphism out of `Hull.obj N` determined by its composite with the unit,
and that composite is computed from the counit of the *cofree* adjunction together with the one
biproduct identity `Hull.hullUnit_app_comp_dPiece_comp_projPiece`. Injections are then
preserved because `cofreeFunctor` is a right adjoint, and because the shift of a monomorphism
is a monomorphism.

## References

* [Stacks Project, Tag 0FSL](https://stacks.math.columbia.edu/tag/0FSL)
* [Stacks Project, Tag 0FSK](https://stacks.math.columbia.edu/tag/0FSK)
* [Stacks Project, Tag 0FQ1](https://stacks.math.columbia.edu/tag/0FQ1)
* [Stacks Project, Tag 0FR0](https://stacks.math.columbia.edu/tag/0FR0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t a m v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Transport along a reflexive equality of degrees is the identity. -/
theorem degCastHom_eq_id (X : ℤ → SheafOfModules.{m} R) {i : ℤ} (h : i = i) :
    degCastHom X h = 𝟙 (X i) := rfl

/-- Transport along an equality of degrees, read on sections. -/
theorem degCastHom_val_app (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    (x : (X i).val.obj U) : (degCastHom X h).val.app U x = castHom X h U x := by
  subst h; rfl

namespace GradedModule

variable {A' : GradedAlgebra.{t, a} R}

/-- Every homogeneous component of the zero morphism is zero. -/
@[simp] theorem Hom.zero_app (M N : GradedModule.{t, a, m} A') (n : ℤ) :
    (0 : M ⟶ N).app n = 0 := rfl

/-- The homogeneous components of a composite are the composites of the components. -/
@[simp] theorem Hom.comp_app' {M N P : GradedModule.{t, a, m} A'} (f : M ⟶ N) (g : N ⟶ P)
    (n : ℤ) : (f ≫ g).app n = f.app n ≫ g.app n := rfl

/-- Every homogeneous component of the identity is the identity. -/
@[simp] theorem Hom.id_app' (M : GradedModule.{t, a, m} A') (n : ℤ) :
    (𝟙 M : M ⟶ M).app n = 𝟙 (M.piece n) := rfl

end GradedModule

end SheafOfModules

end

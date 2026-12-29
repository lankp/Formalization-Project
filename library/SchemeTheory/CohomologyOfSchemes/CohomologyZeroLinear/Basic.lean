/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CohomologyZeroLinear/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Degree-zero cohomology over a field, `k`-linearly, and descent of a span

This file records the two inputs that a *descent along a field extension* of a statement about
`H⁰` needs, and that the library did not have.

`AlgebraicGeometry.cohomologyOverFieldZeroEquivSections` already identifies `H⁰(X, ℱ)` with
`Γ(ℱ, ⊤)`, but only as a bare `Equiv`: its own docstring records that `Γ(ℱ, ⊤)` carries no
`Module k` instance, the `k`-vector space structure being the one restriction of scalars along
the structure morphism puts on it. So the identification transports *surjectivity* of a map —
which is all its consumers so far have asked of it — and nothing linear: not a subspace, not a
span, not a base change. `AlgebraicGeometry.cohomologyOverFieldZeroLinearIso` is the same
identification as an isomorphism in `ModuleCat k`, with `Γ(ℱ, ⊤)` carrying exactly that
restriction of scalars, together with the naturality that pins it down.

`Submodule.eq_top_of_span_image_baseChange` is the algebraic half: a `k`-subspace `V ≤ W` is
everything as soon as, after base change to a faithfully flat `k`-algebra `K`, the ambient
`K ⊗_k W` is spanned by elements of `V.baseChange K`. Faithfully flat descent for submodules is
Mathlib's `Submodule.baseChange_injective`; what is added here is the span form, which is the
shape a surjectivity-of-multiplication statement arrives in.

## Main definitions

* `AlgebraicGeometry.restrictScalarsOverBase`: restriction of scalars from `Γ(X, ⊤)` to `k`
  along the structure morphism `X ⟶ Spec k` — the functor that gives cohomology on a scheme
  over `k` its `k`-vector space structure, named publicly.

## Main results

* `AlgebraicGeometry.cohomologyOverFieldZeroLinearIso`: **`H⁰(X, ℱ) ≅ Γ(ℱ, ⊤)` in
  `ModuleCat k`.** Global sections are left exact, so the zeroth right derived functor is the
  global sections functor itself; restricting scalars is a functor, so the comparison is an
  isomorphism of `k`-modules and not merely a bijection.

## Implementation notes

`AlgebraicGeometry.cohomologyOverFieldMap` is `@[expose]`d but `@[irreducible]`, and the
comparison of this file's isomorphism with it is exactly the "consumer that genuinely has to
unfold it" its own implementation note describes; `with_unfolding_all` is asked for there, as
that note prescribes, and nowhere else.

The naturality cannot be read off
`AlgebraicGeometry.cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap` instead, because
that would need the two identifications to be the same function, and the existing one is built
from a `private` isomorphism whose body no other module can unfold. The two *are* the same
function; this file simply reconstructs it at the `SheafOfModules.evaluation` spelling, which is
public.

## References

* [Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

/-! ### Descent of a span along a faithfully flat extension -/

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### Degree-zero cohomology is global sections, `k`-linearly -/

/-- **Restriction of scalars from `Γ(X, ⊤)` to `k` along the structure morphism.** This is the
functor that gives cohomology on a scheme over `k` its `k`-vector space structure in
`AlgebraicGeometry.cohomologyOverField`; it is `private` there, and is named here so that the
`k`-module `Γ(ℱ, ⊤)` can be spoken of outside that file. -/
public abbrev restrictScalarsOverBase : ModuleCat.{u} Γ(X, ⊤) ⥤ ModuleCat.{u} k :=
  ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom

/-- **`H⁰(X, ℱ)` is the module of global sections of `ℱ`, as an isomorphism of `k`-modules.**
Global sections are left exact, so the zeroth right derived functor computing `H⁰` is the global
sections functor itself; restriction of scalars along the structure morphism then turns that
isomorphism of `Γ(X, ⊤)`-modules into one of `k`-modules.

This is `AlgebraicGeometry.cohomologyOverFieldZeroEquivSections` with its linearity: the
underlying function is the same, but the target here is `Γ(ℱ, ⊤)` with the `k`-action it gets
from `AlgebraicGeometry.restrictScalarsOverBase`, so subspaces, spans and base changes transport
across it. -/
public def cohomologyOverFieldZeroLinearIso (F : X.Modules) :
    cohomologyOverField k f F 0 ≅
      (restrictScalarsOverBase k f).obj
        ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).obj F) :=
  (restrictScalarsOverBase k f).mapIso
    ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerivedZeroIsoSelf.app F)

end AlgebraicGeometry

end

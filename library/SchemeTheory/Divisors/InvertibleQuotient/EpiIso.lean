/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleQuotient/EpiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.InvertibleQuotient.KernelBaseChange

/-!
# A surjection between invertible sheaves of modules is an isomorphism

Let `X` be a ringed space and `q : E ⟶ L` a surjection of sheaves of `𝒪_X`-modules with `E` and
`L` both invertible. Then `q` is an isomorphism, with no further hypothesis.

The argument is the stalkwise one of
`library/Preliminaries/SheavesOfModules/InvertibleQuotient/KernelBaseChange.lean`, taken one step
further. Monomorphisms of sheaves of modules are detected on stalks; the stalk of an invertible
sheaf of modules is an invertible module over the local ring
(`DCAG.SheafOfModules.module_invertible_grpStalk_of_isInvertible`); and Mathlib's
`Module.Invertible.bijective_of_surjective` says a surjection between two invertible modules over
a commutative ring is bijective. So `q` is a monomorphism, and sheaves of modules form a balanced
category, so a morphism that is both a monomorphism and an epimorphism is invertible.

No local triviality of either module, no cover and no gluing is used; only the stalk pairing.

## Main results

* `DCAG.SheafOfModules.isIso_of_epi_of_isInvertible`: the statement above, on a ringed space.

## Implementation notes

**The two invertibility predicates, crossed once in each direction and no further.**
`DCAG.Divisors.InvertibleQuotient.invertible` records
`AlgebraicGeometry.SheafOfModules.IsInvertible`, while the stalk API consumes
`DCAG.SheafOfModules.IsInvertible`; the crossing is
`DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry`, used twice in one proof and
restating nothing. Inside `namespace DCAG.SheafOfModules` the bare name `IsInvertible` resolves
silently to the enclosing namespace's constant, so both binders below are written out in full
(as `set_option pp.fullNames true` confirms).

**Why the scheme-level statement applies the ringed-space one with `@`.**
`AlgebraicGeometry.Scheme.Modules` is a plain `def` carrying its own `Category` instance, so
`Epi Q.q` and the two invertibility hypotheses are not found by synthesis at the
`SheafOfModules (structureSheafRing X.toRingedSpace)` spelling even with proofs
of them in context; supplied explicitly they are accepted, the two spellings being definitionally
equal. This is the pattern `DCAG.Divisors.mono_pullback_map_kernel_ι` already uses.

**No tag is attached.** Tag 0B3V states a bijection between sections of `𝐏(E) ⟶ X` and invertible
quotients of `E`; this is a lemma about invertible quotients used in measuring that bijection at
rank one, and it is not a clause of any tag.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace DCAG.SheafOfModules

/-- **A surjection between two invertible sheaves of modules on a ringed space is an
isomorphism.** At every stalk it is a surjection between invertible modules over the local ring,
hence bijective by `Module.Invertible.bijective_of_surjective`; monomorphisms are detected on
stalks, and the category of sheaves of modules is balanced. -/
theorem isIso_of_epi_of_isInvertible (X : AlgebraicGeometry.RingedSpace.{u, u})
    {E L : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (q : E ⟶ L) [Epi q]
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X).property E]
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X).property L] :
    IsIso q := by
  have hmono : Mono q := by
    apply AlgebraicGeometry.SheafOfModules.mono_of_stalk_mono
    intro x
    let := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X E.val x
    let := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X L.val x
    have hE := module_invertible_grpStalk_of_isInvertible X E x
    have hL := module_invertible_grpStalk_of_isInvertible X L x
    have hepi : Epi ((AlgebraicGeometry.SheafOfModules.stalkFunctor
        (structureSheafRing X) x).map q) :=
      (AlgebraicGeometry.SheafOfModules.stalkFunctor
        (structureSheafRing X) x).map_epi q
    have hsurj : Function.Surjective (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL X E.val
      L.val q.val x) :=
      (ModuleCat.epi_iff_surjective _).mp hepi
    have hbij := Module.Invertible.bijective_of_surjective hsurj
    exact (ModuleCat.mono_iff_injective _).mpr hbij.injective
  exact isIso_of_mono_of_epi q

end DCAG.SheafOfModules

end

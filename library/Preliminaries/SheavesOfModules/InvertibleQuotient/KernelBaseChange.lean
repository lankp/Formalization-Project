/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleQuotient/KernelBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Divisors.InvertibleQuotient.Basic
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import Preliminaries.SheavesOfModules.PullbackTensor.Basic
public import Preliminaries.SheavesOfModules.PullbackInvertible.RingedSpace
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import Mathlib.RingTheory.PicardGroup

/-!
# Base change of the kernel of an invertible quotient, unconditionally

`library/SchemeTheory/Divisors/InvertibleQuotient/Basic.lean` builds Tag 0B3V's comparison
`g^*(\ker q) ≅ \ker q'` for an invertible quotient `q : E ⟶ Q.L`, and reduces it — with no
hypothesis — to the single statement

`Mono ((Scheme.Modules.pullback g).map (kernel.ι Q.q))`

(`DCAG.Divisors.mono_quotientKernelBaseChangeMap_iff`), the canonical comparison being an
epimorphism always (`DCAG.Divisors.epi_quotientKernelBaseChangeMap`). This file proves that
statement, so the comparison and the left exactness of pullback on the kernel sequence of an
invertible quotient are available with no hypothesis.

The route is stalkwise and uses no local triviality of `Q.L`. Monomorphisms of sheaves of
modules are detected on stalks, on stalks `g^*` is base change along the germ map (Tag 0098),
and the stalk of an invertible sheaf of modules is an *invertible module* — hence projective —
so the stalk of the quotient is a split epimorphism, whose kernel an additive functor
preserves.

## Main results

* `DCAG.SheafOfModules.module_invertible_grpStalk_of_isInvertible`: **the stalk of an
  invertible sheaf of modules is an invertible module.** The stalk pairing of
  `DCAG.SheafOfModules.stalkPairing` is the witness; no locality of the stalk and no
  finiteness is used. Mathlib's `Module.Invertible` carries `Module.Projective` as an instance,
  which is all that is wanted below.

## Implementation notes

**Why no local triviality is needed.** The implementation notes of
`library/SchemeTheory/Divisors/InvertibleQuotient/Basic.lean` propose proving the kernel
clause by trivializing `Q.L` on a cover, splitting there, and glueing, and record that the
glueing has no foothold. That route is not taken: an invertible module over *any* commutative
ring is projective (`Mathlib/RingTheory/PicardGroup.lean`), so the splitting is available at
each stalk directly from the stalk pairing, and no cover, no restriction of a pullback and no
glueing enters. `DCAG.Divisors.preservesLimit_parallelPair_zero_pullback_of_isSplitEpi` of
that file is the special case where the splitting is global.

**Two spellings of the stalk of the structure sheaf.** `AlgebraicGeometry.SheafOfModules.stalkObj`
puts the `RingCat`-valued stalk of `structureSheafRing` on the abelian-group stalk, while the whole
Tag 01CB stalk API — `DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL`,
`DCAG.SheafOfModules.stalkPairing` — is stated over the `CommRingCat`-valued
`DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk`. The abelian-group carriers coincide by
`rfl` and the rings are identified by `DCAG.RingedSpace.ringStalkCommIso`, so `smul_stalkObj_eq`
is the only crossing and everything else is read through it. Its statement needs the scalar
`let`-bound at the Tag 01CB spelling: a type *ascription* is a no-op here, and instance search for
the Tag 01CB action then fails on the `stalkObj` spelling of the carrier.

For the same reason the applications of `isSplitEpi_stalkFunctor_map_of_isInvertible` in
`mono_pullback_map_kernel_ι` pass their `Epi` and `IsInvertible` arguments explicitly:
`AlgebraicGeometry.Scheme.Modules` is a plain `def`, so its `Category` instance is a syntactically
different term and `Epi Q.q` is not found by synthesis at the
`SheafOfModules (structureSheafRing X.toRingedSpace)` spelling even with a proof of it in context.
The arguments are accepted when supplied, the two spellings being definitionally equal.

**Where the two `IsInvertible` classes meet.** `DCAG.Divisors.InvertibleQuotient.invertible`
is `AlgebraicGeometry.SheafOfModules.IsInvertible`, whereas the trivialization API of
`StacksDraft/AlgebraicGeometry/F3b/InvertibleTrivialization/` consumes
`DCAG.SheafOfModules.IsInvertible`. The crossing is
`DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry`, used once, restating nothing.

**No tag is attached.** Tag 0B3V's base-change clause, the compatibility of the
conormal sheaf isomorphism with base change, also needs the bijection between sections and
invertible quotients and the conormal identification; this file supplies one of its inputs.
`DCAG.Divisors.quotientKernelBaseChange` is an untagged auxiliary `def` of that statement.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction
universe u

namespace DCAG.SheafOfModules

/-- **The stalk of an invertible sheaf of modules is an invertible module.** A trivialization
`L ⊗_{𝒪_X} N ≅ 𝒪_X` (Tag 0B8K) gives the stalk pairing
`L_x ⊗_{𝒪_{X,x}} N_x ≃ₗ 𝒪_{X,x}` of `DCAG.SheafOfModules.stalkPairing`, which is exactly a
witness of `Module.Invertible`. No locality of the stalk and no finiteness is used. -/
theorem module_invertible_grpStalk_of_isInvertible
    (X : AlgebraicGeometry.RingedSpace.{u, u})
    (L : SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing
      X).property L]
    (x : X.carrier) :
    letI := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X L.val x
    Module.Invertible (ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x))
      (ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X L.val x)) := by
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing
      X).property) L).mp ‹_›
  exact .left (stalkPairing ψ x)

end DCAG.SheafOfModules

end

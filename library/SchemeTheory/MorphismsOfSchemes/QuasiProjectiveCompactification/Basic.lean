/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.MorphismsOfSchemes.HProjective.QuasiProjective

/-!
# Stacks Tag 07RM: a quasi-projective morphism is an open subscheme of a projective one

Stacks Tag 07RM (Morphisms, Lemma 29.43.12) says that a quasi-projective morphism `f : X ⟶ S`
with `S` quasi-compact and quasi-separated factors as `X ⟶ X' ⟶ S` with `X ⟶ X'` an open
immersion and `X' ⟶ S` projective. The source argument has two halves:

1. **Produce an immersion over `S` into something projective over `S`.** Twist the relatively
   ample module until it is relatively very ample ([Stacks, Tag 01VU], (1) ⟹ (2)), push it
   forward to a quasi-coherent module on `S` ([Stacks, Tag 01LC]), write that as a directed
   colimit of finite-type quasi-coherent modules ([Stacks, Tag 01PK]), and choose a stage of the
   colimit large enough that the resulting map to `𝐏(E)` restricts, over each member of a finite
   affine cover of `S`, to the immersion into `𝐏ⁿ` given by generating sections
   ([Stacks, Tag 02NP]).
2. **Turn that immersion into an open immersion onto a closed subscheme.** The immersion is
   quasi-compact because `f` is and `𝐏(E) ⟶ S` is separated ([Stacks, Tag 03GI]), so
   [Stacks, Tag 01RG] factors it as an open immersion into a closed subscheme `X' ⊆ 𝐏(E)`, and
   `X' ⟶ S` is projective by definition.

**Half 2 is proved here in full, with no hypothesis**, for any projectivity predicate with the
two properties the argument uses. Half 1 is the condition
`DCAG.QuasiProjectiveCompactification.ImmersionIntoProjective`, which is a theorem at
Definition 01W8's `AlgebraicGeometry.IsProjective`:
`DCAG.QuasiProjectiveCompactification.immersionIntoProjective_isProjective` in
`StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/Projective.lean`, where the tag is
registered on `DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective_of_qcqs`.

## Where the source's inputs are

* **Tag 01RG** is Mathlib's `AlgebraicGeometry.IsImmersion.isImmersion_iff_exists_of_quasiCompact`.
* **Tag 07RK**, used in the source only to conclude that the first factor of an immersion is an
  immersion, is Mathlib's `AlgebraicGeometry.IsImmersion.of_comp`.
* **Tag 03GI**, used only to cancel the separated structure morphism out of a quasi-compact
  composite, is Mathlib's `AlgebraicGeometry.QuasiCompact.of_comp` together with
  `AlgebraicGeometry.IsSeparated.instQuasiSeparated`; it is recorded below as
  `DCAG.QuasiProjectiveCompactification.quasiCompact_of_comp_isSeparated`.
* The inputs of half 1 — a relatively ample module has a power with generating sections defining
  immersions into projective spaces over a finite affine covering ([Stacks, Tag 01VU]), finitely
  many sections of `f_*L` factor through a quasi-coherent module of finite type
  ([Stacks, Tag 01PK]), and the morphism to `𝐏(ℰ)` of the resulting surjection — are assembled in
  `Projective.lean`; see its module documentation.

## Why projectivity is a parameter here

Half 2 is stated for a `CategoryTheory.MorphismProperty` parameter `P` together with the only two
properties of it the source argument uses: a `P`-morphism is separated, and precomposing a
`P`-morphism with a closed immersion gives a `P`-morphism. Both hold for Tag 01W8's
`AlgebraicGeometry.IsProjective` (`AlgebraicGeometry.IsProjective.isSeparated` and
`DCAG.QuasiProjectiveCompactification.isProjective_comp_of_isClosedImmersion`) and for the
H-projectivity `DCAG.HProjective.IsHProjective`, so the same statement serves both.

## Main results

* `DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isClosedImmersion`: Tag 01RG in
  the shape used here.
* `DCAG.QuasiProjectiveCompactification.quasiCompact_of_comp_isSeparated`: the use made of Tag
  03GI.

## References

* [Stacks Project, Tag 07RM](https://stacks.math.columbia.edu/tag/07RM)
* [Stacks Project, Tag 01RG](https://stacks.math.columbia.edu/tag/01RG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.QuasiProjectiveCompactification

/-! ### Tag 01RG: factoring a quasi-compact immersion -/

/-- **Stacks Tag 01RG**: a quasi-compact immersion factors as an open immersion followed by a
closed immersion.

This is Mathlib's `AlgebraicGeometry.IsImmersion.isImmersion_iff_exists_of_quasiCompact`, with
its two instance arguments taken as explicit hypotheses, which is the shape the argument below
needs them in: the immersion comes out of an existential and so cannot be an instance. -/
theorem exists_isOpenImmersion_isClosedImmersion {X Y : Scheme.{u}} (g : X ⟶ Y)
    (hg : IsImmersion g) (hgc : QuasiCompact g) :
    ∃ (X' : Scheme.{u}) (j : X ⟶ X') (c : X' ⟶ Y),
      IsOpenImmersion j ∧ IsClosedImmersion c ∧ j ≫ c = g := by
  have := hg
  have := hgc
  exact (IsImmersion.isImmersion_iff_exists_of_quasiCompact (f := g)).mp hg

/-! ### Tag 03GI: quasi-compactness of the immersion -/

/-- **The use the proof of Tag 07RM makes of Stacks Tag 03GI**: an immersion into a scheme that
is separated over the base is quasi-compact as soon as the composite is. Separatedness enters
only through `AlgebraicGeometry.IsSeparated.instQuasiSeparated`. -/
theorem quasiCompact_of_comp_isSeparated {X Y S : Scheme.{u}} (g : X ⟶ Y) (q : Y ⟶ S)
    (hq : IsSeparated q) (hgq : QuasiCompact (g ≫ q)) : QuasiCompact g := by
  have := hq
  have := hgq
  exact QuasiCompact.of_comp g q

end DCAG.QuasiProjectiveCompactification

end

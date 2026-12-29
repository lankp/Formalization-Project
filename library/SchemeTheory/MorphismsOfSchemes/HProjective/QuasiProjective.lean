/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HProjective/QuasiProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic

/-!
# Stacks Tag 087S part (2): quasi-projective implies H-quasi-projective

Part (2) of Stacks Tag 087S is discharged in the source by a single sentence — "Hence Lemma
29.44.12 applies and we see that (1) implies (2)" — standing on Morphisms Lemma 29.44.12
([Stacks, Tag 07RM]), which factors a quasi-projective morphism with quasi-compact
quasi-separated base as an open immersion followed by a projective morphism. This file states
quasi-projectivity over the repository's objects, names that one sentence as a hypothesis,
and proves part (2) from it.

## What is named, and what it contains

`DCAG.HProjective.ProjectiveCompactification` is the hypothesis. **It is not Tag 07RM alone**: it
asks for the second factor to be *H*-projective, which is Tag 07RM followed by part (1) of this
very tag, and it asks for it over every base, with neither the quasi-compactness and
quasi-separatedness of Tag 07RM nor the ample module of part (1). Tag 07RM itself is proved, at
Definition 01W8's projectivity, as
`DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective_of_qcqs`, and part (1)
over a base carrying an ample module as `AlgebraicGeometry.isProjectiveMorphism_of_isProjective`;
neither discharges this hypothesis, whose quantifier is wider. The docstring of the definition
records exactly which of the source's two ingredients each half is.

Everything else in part (2) is proved here with no hypothesis:

* the composite of the open immersion with the closed immersion into `ℙⁿ_S` is an immersion;
* it is quasi-compact, by cancelling the structure morphism of `ℙⁿ_S` against the
  quasi-compactness of `f`, which is available because
  `DCAG.HProjective.isSeparated_over` makes `ℙⁿ_S ⟶ S` separated and hence quasi-separated.

## Main definitions

* `DCAG.HProjective.IsQuasiProjective`: **Stacks Tag 01VW**, quasi-projectivity — finite type
  together with a relatively ample invertible module. This is Tag 01VW's quasi-projectivity with
  Tag 01VH's relative ampleness spelled as `DCAG.RelativeAmple.IsRelativelyAmple`, the Tag
  01VH declaration of the library, and the invertibility class taken to be the one that
  declaration binds; see the implementation notes on which of the repository's two Tag 01CS
  classes that is.

## Implementation notes

**Ampleness of a sheaf on `S` is nowhere used.** The source states both parts under a chosen ample
invertible sheaf on the base, and the theorem below does not carry that hypothesis: the
argument's use of ampleness is entirely inside Properties Proposition 28.27.13
([Stacks, Tag 01Q3], clause (7)) and Properties Lemma 28.27.11 ([Stacks, Tag 01Q1]), both of
which sit on the far side of the named hypothesis. Dropping an unused hypothesis strengthens the
statement; the source's form follows from this one by discarding it.

**Which Tag 01CS class the invertibility binder is.** The repository carries two classes with
the Tag 01CS attribute, `DCAG.SheafOfModules.IsInvertible`
(`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/TensorInvertible.lean`) and
`AlgebraicGeometry.SheafOfModules.IsInvertible`
(`library/Preliminaries/SheavesOfModules/Invertible.lean`), with textually identical definitions
in different namespaces. `DCAG.Ample.IsInvertibleModule X L` abbreviates the *second* of them,
because `library/SchemeTheory/PropertiesOfSchemes/AmpleWire/Basic.lean` opens
`AlgebraicGeometry.SheafOfModules` before stating it, and that is the class
`DCAG.RelativeAmple.IsRelativelyAmple` binds — so it is the one used here.

The two are **not** definitionally equal: a term of
`DCAG.Ample.IsInvertibleModule X L` is rejected where
`DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L` is expected. They are
equivalent, by `DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible`,
so a consumer holding the other flavour converts rather than being stuck; but the conversion is
a rewrite and not an identity, and a statement that mixes the two will not elaborate.

**The relative ampleness datum of `DCAG.HProjective.IsQuasiProjective` is never destructured.**
The only consequence of quasi-projectivity the argument consumes is quasi-compactness of `f`, which
is the second half of the finite-type conjunct. This is worth saying because it means part (2)
needs nothing from the ample module on `X` either; the whole of its geometric content is in Tag
07RM.

## References

* [Stacks Project, Tag 087S](https://stacks.math.columbia.edu/tag/087S)
* [Stacks Project, Tag 07RM](https://stacks.math.columbia.edu/tag/07RM)
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
* [Stacks Project, Tag 0B3H](https://stacks.math.columbia.edu/tag/0B3H)
* [Stacks Project, Tag 0891](https://stacks.math.columbia.edu/tag/0891)
* [EGA II, Proposition 5.3.4 (i)]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.HProjective

/-! ### Quasi-projectivity -/

/-- **Stacks Tag 01VW, quasi-projectivity**: a morphism of finite type admitting a relatively
ample invertible module. Finite type is the conjunction of local finite type and
quasi-compactness, as in Tag 01T1. This is Tag 01VW's quasi-projectivity with its folded
definitions spelled by their library names. -/
def IsQuasiProjective {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  (LocallyOfFiniteType f ∧ QuasiCompact f) ∧
    ∃ L : X.Modules, ∃ hL : DCAG.Ample.IsInvertibleModule X L,
      letI : DCAG.Ample.IsInvertibleModule X L := hL
      DCAG.RelativeAmple.IsRelativelyAmple f L

end DCAG.HProjective

end

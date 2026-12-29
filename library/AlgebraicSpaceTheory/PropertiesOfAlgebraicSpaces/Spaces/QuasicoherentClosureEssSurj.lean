/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentClosureEssSurj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentImpliesCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDirectSums

/-!
# The kernel and direct sum clauses of Stacks 03M1, and Stacks 077V(1), on one module-free input

Let `F` be an algebraic space over a scheme `S` contained in a big fppf site `B`.  Stacks 03M1
asserts six closure properties of the quasi-coherent `𝒪_F`-modules.  Four of them are proved in
this tree conditionally, and until now they did not rest on the same hypotheses:

* clause (2) and clause (4), and the cokernel half of clause (3), rest on two propositions of
  Descent, Chapter 35 in which no module and no morphism of `F` occurs — `hEss`, the
  essential-surjectivity clause of Descent, Proposition 03DX(2), and `h03DW`, the uniform form of
  Descent, Proposition 03DW.  See
  `StacksFrontier.AlgebraicGeometry.Spaces.CokernelShortExactEssSurj` and
  `StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentColimitsEssSurj`;
* clause (1) and the kernel half of clause (3) rest instead on `h03DX`, Descent,
  Proposition 03DX(2) itself, carried in its equivalence spelling at a free module universe.  See
  `AlgebraicGeometry.Space.isQuasicoherentOnSite_sigma_of_iff_isCartesianOnAffineCharts` and
  `AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_of_isCartesian`.

**This file puts the second pair on `hEss` as well**, so that after it the four clauses this tree
has reached are conditional on `hEss` alone where no cohomological input is needed — clause (1),
the kernel half of clause (3), and the left term of clause (4) — and on `hEss` together with
`h03DW` otherwise.  No further content of the Stacks project is owed by any of them; what some of
them do carry beyond those two is an instance hypothesis about the ambient category, namely the
existence of the coproduct or of the colimit whose quasi-coherence is asserted, and each of those
is recorded where it occurs.

It then discharges two of the three hypotheses that Stacks 077V, part (1) carries beyond the
closure properties of Stacks 03M1.  `CategoryTheory.LocallySmall.{u}` of the `𝒪_F`-modules at
module universe `u` is proved **outright**, from essential smallness of the small étale site of
`F` (Stacks 03G0); the implementation notes of
`AlgebraicGeometry.Space.quasicoherentSheaves_isGrothendieckAbelian_of_closure` record it as "the
one hypothesis here that is a universe condition rather than mathematics", and it is now not a
hypothesis at all.  The closure under colimits of every shape is supplied from `hEss` and
`h03DW`.  What remains of Stacks 077V(1) beyond those two propositions is a separator on the
quasi-coherent modules, Stacks 03M3 and 077U.

## Main results

* `AlgebraicGeometry.Space.locallySmall_modules_smallEtale`: **the `𝒪_F`-modules at module
  universe `u` are locally small at `u`, unconditionally.**

## Implementation notes

**No definition, structure, class or instance is introduced.**  Every result but the first is a
composition of existing theorems; the first is Mathlib's transport of Grothendieck abelianness along
the equivalence with the small model, through
`SheafOfModules.isGrothendieckAbelian_of_essentiallySmall`.

**These statements are formally weaker than the ones they compose, and that is not hidden.**  Axis
by axis, against `AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_of_isCartesian` and
`AlgebraicGeometry.Space.isQuasicoherentOnSite_sigma_of_iff_isCartesianOnAffineCharts`: `hEss`
implies their `h03DX`, by
`SmallEtale.isQuasicoherentOnSite_iff_isCartesianOnAffineCharts_of_essSurj`, so the antecedent here
is harder to satisfy and the implication therefore weaker; and the module universe drops from free
to `u`, which restricts the conclusion and so weakens it again. No gain in strength is claimed in
either place. What is gained is that a single cited proposition of Descent serves four clauses of
Stacks 03M1 rather than two, with no adapter at any of them. This is the convention of
`AlgebraicGeometry.Space.isQuasicoherent_colimit_of_essSurj_of_h03DW`, which records the same
relation to its own predecessor.

**Local smallness is a theorem and not an instance, and the reason is a unification hazard.**  An
`CategoryTheory.EssentiallySmall.{u}` instance stated at the projection
`(AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).C` hijacks the implicit category
argument of `CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall` away
from the reduced spelling `AlgebraicGeometry.Space.SmallEtale`, and breaks
`AlgebraicGeometry.Space.wEqualsLocallyBijective_smallEtaleRingedSite_addCommGrpCat`.  So the
essential smallness is introduced inside the proof below by `change` onto the reduced spelling
followed by instance search — which is what
`AlgebraicGeometry.Space.nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone` already does —
and local smallness is left for consumers to supply with `have`.

**Why the two closure classes remain instance binders of the last result although `hEss` and
`h03DW` imply them.**  `CategoryTheory.IsGrothendieckAbelian.{u}` of the quasi-coherent modules
mentions `CategoryTheory.Abelian` of them in its own type, and that instance is synthesized from
the closure classes; they therefore have to be in scope before the statement elaborates, and a
`have` inside the proof is too late.  With them supplied by `have` the statement does
not elaborate, failing to synthesize
`CategoryTheory.Abelian (AlgebraicGeometry.Space.QuasicoherentSheaves B S hS F hF)`.  Both are
available from the two hypotheses, by
`AlgebraicGeometry.Space.isClosedUnderKernels_quasicoherentSheaves_of_essSurj` below and
`AlgebraicGeometry.Space.isClosedUnderCokernels_quasicoherentSheaves_of_essSurj_of_h03DW`, so a
consumer holding `hEss` and `h03DW` owes nothing further for them.

**Neither hypothesis is introduced here, and what is known about the inhabitation of each is
stated exactly.**  Both are copied verbatim from the statements that already carry them, so no
second spelling of a tag of Descent is created.  For `h03DW` the conclusion is attained
unconditionally by the split epimorphisms,
`AlgebraicGeometry.Space.surjective_val_app_of_isSplitEpi`, and the affine charts it quantifies
over do carry covering families, by
`AlgebraicGeometry.Space.SmallEtale.exists_finite_affine_covering`.  For `hEss` the position is
weaker and should not be overstated: its body is satisfiable at an affine chart *granted the sheaf
condition of Tag 03DT there*, by
`AlgebraicGeometry.Space.SmallEtale.exists_quasicoherent_sliceAssociatedModule_iso`, whose own
hypothesis `hsh` is that sheaf condition and is not proved in this tree; and its conclusion is
attainable with no hypothesis at all for a module already of the form `Mᵃ`, by
`AlgebraicGeometry.Space.SmallEtale.exists_sliceAssociatedModule_iso_self`.  So neither witness is
an unconditional inhabitation of `hEss` itself.

The side condition on the kernel inside `h03DW` may not be dropped: quantified over all
epimorphisms the statement is false, as the implementation notes of
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite` record.

**No `@[stacks]` attribute is claimed.**  Every statement below but the first is conditional on at
least one proposition of Descent, Chapter 35 which has no declaration in either library tree under
any of the attribute forms, so the covering set of Stacks 03M1 is still empty and the tag stands
at none of its six clauses; and the first is a set-theoretic fact about a module category, not a
clause of any of the tags cited here.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
* [Stacks Project, Tag 077U](https://stacks.math.columbia.edu/tag/077U)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u

namespace AlgebraicGeometry.Space

open _root_.AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Local smallness of the modules at the universe of the schemes -/

/-- **The `𝒪_F`-modules at module universe `u` are locally small at `u`.**  This is
unconditional.

The small étale site of an algebraic space over `Scheme.{u}` has its objects in `Type (u + 1)`,
so a hom type of modules on it is not a priori a type of `Type u`; but the site is essentially
small at `u` by Stacks 03G0, and `SheafOfModules.isGrothendieckAbelian_of_essentiallySmall`
transports Grothendieck abelianness, hence local smallness, from the small model.

This discharges the hypothesis `[CategoryTheory.LocallySmall.{m} _]` of
`AlgebraicGeometry.Space.quasicoherentSheaves_isGrothendieckAbelian_of_closure` at `m := u`, the
one module universe at which that file records it as not automatic.  It is deliberately not
registered as an instance; see the implementation notes. -/
theorem locallySmall_modules_smallEtale : LocallySmall.{u} (Modules.{u, u} B S hS F hF) :=
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS F)
    infer_instance
  (SheafOfModules.isGrothendieckAbelian_of_essentiallySmall
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).locallySmall

end AlgebraicGeometry.Space

end

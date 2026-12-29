/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePredicateBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.AffineSectionBasis
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# The two ampleness predicates of Stacks Tag 01PS agree

This repository carries **two** predicates for ampleness of an invertible `𝒪_X`-module, both
attributed to Stacks Tag 01PS:

* `DCAG.Ample.IsAmple`, which the `DCAG.Ample` cluster is written over. It is
  `DCAG.Ample.IsAmpleForPowers` at `DCAG.Ample.tensorPowModule`, so its nonvanishing loci are
  `DCAG.Ample.nonvanishingLocus`, produced existentially as an affine open of the scheme.
* `AlgebraicGeometry.Scheme.Modules.IsAmple`, which the `AmpleAndExtension` cluster is written
  over. Its tensor powers are `DCAG.SheafOfModules.Invertible.tensorPower` and its nonvanishing
  loci are `DCAG.SheafOfModules.nonvanishingOpen`, bundled by the openness theorem of Tag 01CY
  on the underlying ringed space.

Both are faithful readings of Tag 01PS, and they are the same condition:
`DCAG.AmpleBridge.isAmple_iff_isAmple`. A statement proved over either predicate may be used
against the other with no restatement.

## Main results

* `DCAG.AmplePredicateBridge.coe_nonvanishingOpen_sectionsOfTop` and
  `coe_nonvanishingOpen_eval`: the underlying set of the bundled nonvanishing open of Tag 01CY is
  the scheme-level nonvanishing locus, for a global section read either way round.

## Implementation notes

**No `@[stacks 01PS]` attribute is attached here.** The label is already on both predicates,
each of which states Tag 01PS in full; an equivalence between two statements of one tag is not a
third statement of it.

**The two tensor-power families are the same term.**
`DCAG.SheafOfModules.Invertible.tensorPower` and
`DCAG.SheafOfModules.TensorPower.tensorPower` are built from `tensorRightFunctor`s with
identical definitions, and differ only in how the equivalence hypothesis is presented — as
`AlgebraicGeometry.SheafOfModules.IsInvertible` for the former and as
`Functor.IsEquivalence` of the right-tensor functor for the latter. Both are `Prop`-valued, so
the two powers are definitionally equal, and `DCAG.AmpleProjectiveImmersion.tensorPowerModule`
is the second of them on a scheme. That is why the only comparison this file has to spend is
`DCAG.PowerFamilyBridge.isAmpleForPowers_tensorPowerModule_iff`, which relates
`DCAG.AmpleProjectiveImmersion.tensorPowerModule` to `DCAG.Ample.tensorPowModule`; the step
across to `DCAG.SheafOfModules.Invertible.tensorPower` costs nothing.

**The invertibility instance has to be transported by hand.**
`DCAG.PowerFamilyBridge.instIsInvertible` converts
`AlgebraicGeometry.SheafOfModules.IsInvertible` to `DCAG.SheafOfModules.IsInvertible` on an
arbitrary site, but it does not fire on the site of opens of a scheme, whose sheafification
instances are supplied locally where they are needed. `stacksIsInvertible` below is that
conversion at the scheme spelling, declared as an instance so that
`DCAG.SheafOfModules.nonvanishingOpen` can be named under the ampleness theory's hypothesis
alone.

**The section types differ and the translation is lossless in both directions.**
`DCAG.Ample.IsAmpleForPowers` quantifies over `Γ(M, ⊤)` and
`AlgebraicGeometry.Scheme.Modules.IsAmple` over `M.sections`;
`DCAG.SheafOfModules.sectionsOfTop` and evaluation at `⊤` move between them, and
`DCAG.SheafOfModules.nonvanishingLocus_sectionsOfTop_eval` says the nonvanishing locus only
sees the value over `⊤`, so neither direction loses a witness.

## References

* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace DCAG.AmplePredicateBridge

universe u

/-- **The two classes realising Stacks Tag 01CS agree on a scheme.** An `𝒪_X`-module invertible
in the sense the ampleness theory uses is invertible in the sense
`DCAG.SheafOfModules.nonvanishingOpen` asks for. This is
`DCAG.PowerFamilyBridge.instIsInvertible` at the scheme spelling, where it has to be given by
hand: the general instance carries sheafification hypotheses for the ambient site that are
supplied locally on the site of opens of a scheme, so instance search does not cross the gap on
its own. -/
instance stacksIsInvertible (X : Scheme.{u}) (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] :
    DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M :=
  (DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
    X.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) M).mpr inferInstance

/-- **The bundled nonvanishing open of Tag 01CY is the ample theory's nonvanishing locus.** The
left-hand side is the open subset the statement of `AlgebraicGeometry.Scheme.Modules.IsAmple`
applies `IsAffineOpen` to, for the global section `m` read as a restriction-compatible family;
the right-hand side is the set `DCAG.Ample.IsAmpleForPowers` produces existentially. -/
theorem coe_nonvanishingOpen_sectionsOfTop (X : Scheme.{u}) (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] (m : Γ(M, ⊤)) :
    (DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) M
        (DCAG.SheafOfModules.sectionsOfTop M m) : Set X)
      = DCAG.Ample.nonvanishingLocus M m := by
  ext y
  exact (DCAG.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_sectionsOfTop_iff'
    M m y).symm

/-- `DCAG.AmplePredicateBridge.coe_nonvanishingOpen_sectionsOfTop` read starting from a
restriction-compatible family rather than from a global element: the nonvanishing locus depends
on the family only through its value over `⊤`. -/
theorem coe_nonvanishingOpen_eval (X : Scheme.{u}) (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] (s : M.sections) :
    (DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) M s : Set X)
      = DCAG.Ample.nonvanishingLocus M (s.eval (op ⊤)) := by
  rw [← coe_nonvanishingOpen_sectionsOfTop X M (s.eval (op ⊤))]
  change DCAG.SheafOfModules.nonvanishingLocus M s
      = DCAG.SheafOfModules.nonvanishingLocus M
          (DCAG.SheafOfModules.sectionsOfTop M (s.eval (op ⊤)))
  exact (DCAG.SheafOfModules.nonvanishingLocus_sectionsOfTop_eval M s).symm

end DCAG.AmplePredicateBridge

end

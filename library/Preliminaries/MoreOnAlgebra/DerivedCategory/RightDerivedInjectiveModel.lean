/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/RightDerivedInjectiveModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# An explicit complex computing a right derived functor on `D⁺`

Let `G : C ⥤ D` be an additive functor between abelian categories, with `C` having enough
injectives, and let `X` be an object of `DerivedCategory.Plus C` lying in degrees `≥ n`. Then `X`
is the image of a cochain complex `J` of injective objects of `C` concentrated in degrees `≥ n`,
and the value `G.rightDerivedFunctorPlus.obj X` is the image in the derived category of the
complex obtained by applying `G` to `J` termwise.

This is the statement that a right derived functor is computed on an injective resolution, in the
form that produces an explicit cochain complex representing the value: that complex is what a
model-dependent argument — a vanishing checked after tensoring with an explicit complex, say —
consumes.

## Implementation notes

Mathlib's `CategoryTheory.Functor.rightDerivedFunctorPlusUnith` is a natural transformation out of
`G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh`, so its source at a complex `K` is the
image of `K` under the localization functor factored through the homotopy category. The two
localization functors `DerivedCategory.Plus.Q` and
`HomotopyCategory.Plus.quotient ⋙ DerivedCategory.Plus.Qh` are compared by
`DCAG.InjectiveModel.plusQhIsoPlusQ`, which is Mathlib's
`DerivedCategory.quotientCompQhIso` read through the fully faithful inclusion of
`DerivedCategory.Plus C` into `DerivedCategory C`.

The invertibility of the unit at a complex of injective objects is available to typeclass
inference, through the derivability structure of
`Mathlib/Algebra/Homology/DerivedCategory/DerivabilityStructureInjectives.lean`;
`DCAG.InjectiveModel.rightDerivedFunctorPlusUnitIso` packages it as an isomorphism.

`DCAG.InjectiveModel.acyclic_mapHomologicalComplex_of_acyclic` needs no derived category: a
bounded below complex of injective objects is K-injective
(`CochainComplex.isKInjective_of_injective`), so if it is moreover acyclic its identity is
null-homotopic (`CochainComplex.IsKInjective.homotopyZero`), which says it is a zero object of the
homotopy category — and that is preserved by the functor an additive functor induces on homotopy
categories.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u v' u'

namespace DCAG.InjectiveModel

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]

/-- **The two localizations of bounded below complexes agree.** The image of a bounded below
cochain complex in `D⁺(C)`, formed directly or through the bounded below homotopy category. -/
def plusQhIsoPlusQ (M : CochainComplex.Plus C) :
    DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj M) ≅
      DerivedCategory.Plus.Q.obj M :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.quotientCompQhIso C).app ((CochainComplex.Plus.ι C).obj M))

end DCAG.InjectiveModel

end

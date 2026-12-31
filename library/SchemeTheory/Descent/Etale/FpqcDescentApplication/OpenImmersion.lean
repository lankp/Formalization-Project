/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/FpqcDescentApplication/OpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Universally injective étale morphisms are open immersions

## Main results

* `AlgebraicGeometry.isOpenImmersion_of_etale_universallyInjective`: the statement above.

## References

* [Stacks Project, Tag 02LC](https://stacks.math.columbia.edu/tag/02LC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A universally injective étale morphism of schemes is an open immersion. -/
@[stacks 02LC,
  ega "IV 17.9.1" "c) => a)",
  sga "1 IX 1.4" "étale+radicial ⇒ open",
  sga "1 I 5.1" "sufficiency", stacks 025G "(2) implies (1)"]
instance isOpenImmersion_of_etale_universallyInjective
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [UniversallyInjective f] :
    IsOpenImmersion f :=
  @IsOpenImmersion.of_flat_of_mono.{u} X Y f inferInstance inferInstance
    ((pullback.isIso_diagonal_iff f).mp ((isIso_iff_isOpenImmersion_and_surjective _).2
      ⟨inferInstance, (UniversallyInjective.iff_diagonal f).mp inferInstance⟩))

end AlgebraicGeometry

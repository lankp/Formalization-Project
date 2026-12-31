/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Germ.Etale

/-!
# Étale local properties of germs of schemes

## Main definitions

* `AlgebraicGeometry.GermOfScheme.IsEtaleLocal`: a property of germs that holds for the source of an
  étale morphism if and only if it holds for the target.
* `AlgebraicGeometry.MorphismOfGerms.IsEtaleLocalOnSourceAndTarget`: a property of morphisms of
  germs that holds for one horizontal morphism of a square with étale vertical ones if and only if
  it holds for the other.

## References

* [Stacks Project, Tag 04N1](https://stacks.math.columbia.edu/tag/04N1)
* [Stacks Project, Tag 04NB](https://stacks.math.columbia.edu/tag/04NB)
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

/-- A property of germs is étale local if for every étale morphism of germs it holds for the source
if and only if it holds for the target. -/
@[stacks 04N1 "etale"]
abbrev GermOfScheme.IsEtaleLocal (P : GermOfScheme.{u} → Prop) : Prop :=
  ∀ {X S : GermOfScheme.{u}} (f : MorphismOfGerms X S),
    MorphismOfGerms.IsEtale f → (P S ↔ P X)

/-- A property of morphisms of germs is étale local on the source and the target if in a commutative
square with étale vertical morphisms it holds for one horizontal morphism if and only if it holds
for the other. -/
@[stacks 04NB]
structure MorphismOfGerms.IsEtaleLocalOnSourceAndTarget
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop) : Prop where
  /-- The condition for a square with étale morphisms `a` and `b`. -/
  iff_of_etale_square :
    ∀ {U' U V' V : GermOfScheme.{u}}
      (a : MorphismOfGerms U' U) (b : MorphismOfGerms V' V)
      (h' : MorphismOfGerms U' V') (h : MorphismOfGerms U V),
      MorphismOfGerms.IsEtale a → MorphismOfGerms.IsEtale b →
        MorphismOfGerms.comp h' b = MorphismOfGerms.comp a h → (Q h ↔ Q h')

end AlgebraicGeometry

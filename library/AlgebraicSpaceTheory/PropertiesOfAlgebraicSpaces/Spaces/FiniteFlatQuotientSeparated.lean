/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatQuotientSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotient
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.Proper.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Separatedness and quasi-separatedness of a finite flat quotient

For a finite flat quotient `DCAG.Groupoids.FiniteFlatQuotient G` of a groupoid scheme over `S` —
a quotient scheme `M` over `S` together with a surjective finite locally free quotient map `U ⟶ M`
whose kernel pair is the given relation — the quotient `M` inherits quasi-separatedness and
separatedness from `U`, both over `S` and absolutely.

## Main results

* `DCAG.Groupoids.FiniteFlatQuotient.isFinite_quotientMap` and
  `DCAG.Groupoids.FiniteFlatQuotient.universallyClosed_quotientMap`: the quotient map of a finite
  flat quotient is finite, hence universally closed.
* `DCAG.Groupoids.FiniteFlatQuotient.isSeparated_space`: if `U` is separated, then so is `M`.

## References

* [Stacks Project, Tag 0BBM](https://stacks.math.columbia.edu/tag/0BBM)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
* [Stacks Project, Tag 09MQ](https://stacks.math.columbia.edu/tag/09MQ)
* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- The target of a surjective universally closed morphism from a separated scheme is a separated
scheme. -/
@[sga "1 V 1.6" "more general", sga "3 V 7.4" "special case"]
private theorem isSeparatedScheme_of_surjective_universallyClosed {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Surjective f] [UniversallyClosed f] (hX : X.IsSeparated) : Y.IsSeparated := by
  let g : (Over.mk (terminal.from X) : Over (⊤_ Scheme.{u})) ⟶ Over.mk (terminal.from Y) :=
    Over.homMk f (by subsingleton)
  have : Surjective g.left := ‹Surjective f›
  have : UniversallyClosed g.left := ‹UniversallyClosed f›
  have : IsSeparated (Over.mk (terminal.from X) : Over (⊤_ Scheme.{u})).hom :=
    hX.isSeparated_terminal_from
  exact ⟨isSeparated_of_surjective_universallyClosed g⟩

end AlgebraicGeometry

namespace DCAG.Groupoids.FiniteFlatQuotient

variable {S : Scheme.{u}} {G : GroupoidScheme S}

/-- The quotient map of a finite flat quotient is finite. -/
theorem isFinite_quotientMap (Q : FiniteFlatQuotient G) : IsFinite Q.quotientMap.left :=
  ((_root_.DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    Q.quotientMap.left).mp Q.finiteLocallyFree).1

/-- The quotient map of a finite flat quotient is universally closed, being finite. -/
theorem universallyClosed_quotientMap (Q : FiniteFlatQuotient G) :
    UniversallyClosed Q.quotientMap.left :=
  have := isFinite_quotientMap Q
  inferInstance

private instance (Q : FiniteFlatQuotient G) : Surjective Q.quotientMap.left := Q.surjective

private instance (Q : FiniteFlatQuotient G) : UniversallyClosed Q.quotientMap.left :=
  universallyClosed_quotientMap Q

/-- If the object scheme of the groupoid is separated, then so is the quotient scheme. -/
@[stacks 0BBM "part (4), separated", sga "1 V 1.6" "partial"]
theorem isSeparated_space (Q : FiniteFlatQuotient G)
    (hU : Scheme.IsSeparated G.objects.left) : Scheme.IsSeparated Q.space.left :=
  isSeparatedScheme_of_surjective_universallyClosed Q.quotientMap.left hU

end DCAG.Groupoids.FiniteFlatQuotient

end

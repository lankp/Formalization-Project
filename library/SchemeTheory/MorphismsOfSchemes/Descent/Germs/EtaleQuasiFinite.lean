/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/EtaleQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties

/-!
# Étale morphisms are locally quasi-finite

An étale morphism of schemes is locally of finite type and has discrete fibres, which together
are the Stacks Project's local quasi-finiteness. It is moreover flat, so generalizations lift
along it, and when it is in addition quasi-compact its fibres are finite.

## Main results

* `AlgebraicGeometry.locallyQuasiFinite_of_etale` states that an étale morphism of schemes is
  locally quasi-finite.

## Implementation notes

Étaleness is the morphism property `AlgebraicGeometry.Etale`. Local quasi-finiteness is the
conjunction of `AlgebraicGeometry.LocallyOfFiniteType` and
`AlgebraicGeometry.LocallyQuasiFinite`, the latter being the fibre-isolation condition. The
discreteness half is obtained by observing that an étale morphism is unramified, which follows
pointwise from the characterisation of étaleness at a point as smoothness together with
unramifiedness.

There is no morphism property for quasi-finiteness in Mathlib: a quasi-finite morphism is a
locally quasi-finite one that is in addition quasi-compact, so quasi-finiteness of a
quasi-compact étale morphism is `AlgebraicGeometry.locallyQuasiFinite_of_etale` together with
the hypothesis, and the finiteness of the fibres is what is recorded separately below.

## References

* [Stacks Project, Tag 03II](https://stacks.math.columbia.edu/tag/03II)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- An étale morphism of schemes is locally quasi-finite. -/
@[stacks 03WS, stacks 03II "etale_locally_quasi_finite"]
theorem locallyQuasiFinite_of_etale {X S : Scheme.{u}} (f : X ⟶ S) [Etale f] :
    LocallyOfFiniteType f ∧ LocallyQuasiFinite f := by
  have hu : Unramified f :=
    ⟨fun x ↦ ((etaleAt_iff_smoothAt_and_unramifiedAt f x).mp
      ((etale_iff_forall_etaleAt f).mp ‹Etale f› x)).2⟩
  exact ⟨inferInstance, @locallyQuasiFinite_of_unramified _ _ f hu⟩

end AlgebraicGeometry

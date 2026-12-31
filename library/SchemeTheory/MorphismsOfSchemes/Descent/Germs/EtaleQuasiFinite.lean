/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/EtaleQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties

/-!
# Étale morphisms are locally quasi-finite

* `AlgebraicGeometry.locallyQuasiFinite_of_etale`: an étale morphism is locally of finite type with
  discrete fibres.

## References

* [Stacks Project, Tag 03WS](https://stacks.math.columbia.edu/tag/03WS)
* [Stacks Project, Tag 03II](https://stacks.math.columbia.edu/tag/03II)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks 03WS.** An étale morphism is locally of finite type and locally quasi-finite. -/
@[stacks 03WS, stacks 03II "etale_locally_quasi_finite"]
theorem locallyQuasiFinite_of_etale {X S : Scheme.{u}} (f : X ⟶ S) [Etale f] :
    LocallyOfFiniteType f ∧ LocallyQuasiFinite f := by
  have hu : Unramified f :=
    ⟨fun x ↦ ((etaleAt_iff_smoothAt_and_unramifiedAt f x).mp
      ((etale_iff_forall_etaleAt f).mp ‹Etale f› x)).2⟩
  exact ⟨inferInstance, @locallyQuasiFinite_of_unramified _ _ f hu⟩

end AlgebraicGeometry

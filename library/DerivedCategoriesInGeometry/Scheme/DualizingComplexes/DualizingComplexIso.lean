/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/QuotientExtConcentration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.Complex

/-!
# Dualizing complexes and isomorphisms

## Main results

* `Dualizing.IsDualizingComplex.of_iso`: a complex isomorphic to a dualizing complex is one.

## References

* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Dualizing

/-- A complex isomorphic in the derived category to a dualizing complex is a dualizing complex. -/
theorem IsDualizingComplex.of_iso {A : Type u} [CommRing A] [IsNoetherianRing A]
    [HasDerivedCategory.{w} (ModuleCat.{v} A)] {K L : DerivedCategory (ModuleCat.{v} A)}
    (hK : IsDualizingComplex K) (e : K ≅ L) : IsDualizingComplex L where
  finiteInjectiveDimension := by
    obtain ⟨a, b, I, hge, hle, hinj, ⟨eI⟩⟩ := hK.finiteInjectiveDimension
    exact ⟨a, b, I, hge, hle, hinj, ⟨e.symm ≪≫ eI⟩⟩
  finiteCohomology i :=
    have := hK.finiteCohomology i
    .equiv ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).mapIso e).toLinearEquiv
  homothetyQuasiIso := by
    rintro I ⟨eI⟩ hinj hbound
    exact hK.homothetyQuasiIso I ⟨eI ≪≫ e.symm⟩ hinj hbound

end Dualizing

end

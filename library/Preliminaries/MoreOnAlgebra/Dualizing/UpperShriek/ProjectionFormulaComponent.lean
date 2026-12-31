/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/ProjectionFormulaComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.TensorBifunctorIso

/-!
# Natural isomorphisms from a class of resolutions, on the class

Let `F` and `G` be functors on the derived category and let `P` be a class of complexes that
resolves all complexes. On a complex in `P` the isomorphism `F ≅ G` made from isomorphisms on the
complexes in `P` is the given one.

## Main results

* `ModuleSystemRlimTensor.natIsoOfResolutions_hom_app_of_prop`: the statement above.

## References

* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
-/

@[expose] public section

open CategoryTheory

namespace ModuleSystemRlimTensor

/-- On a complex in the class `P` the isomorphism `natIsoOfResolutions` is the given one. -/
theorem natIsoOfResolutions_hom_app_of_prop {B D : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] [Category* D]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (F G : DerivedCategory B ⥤ D)
    (e : ∀ K, P K → (F.obj (DerivedCategory.Q.obj K) ≅ G.obj (DerivedCategory.Q.obj K)))
    (he : ∀ K L (hK : P K) (hL : P L) (f : K ⟶ L),
      F.map (DerivedCategory.Q.map f) ≫ (e L hL).hom =
        (e K hK).hom ≫ G.map (DerivedCategory.Q.map f))
    (K : CochainComplex B ℤ) (hK : P K) :
    (natIsoOfResolutions P hP F G e he).hom.app (DerivedCategory.Q.obj K) = (e K hK).hom :=
  Dualizing.natTransOfResolutions_app_of_prop P hP F G (fun K hK ↦ (e K hK).hom) he K hK

end ModuleSystemRlimTensor

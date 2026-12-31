/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Homology/QuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-isomorphisms of complexes

## Main results

* `quasiIso_iff_isIso_homologyMap`: a morphism of complexes is a quasi-isomorphism if and only if
  it induces isomorphisms on homology.

## References

* [Stacks Project, Tag 010Z](https://stacks.math.columbia.edu/tag/010Z)
* [Stacks Project, Tag 0110](https://stacks.math.columbia.edu/tag/0110)
* [Stacks Project, Tag 0115](https://stacks.math.columbia.edu/tag/0115)
* [Stacks Project, Tag 0116](https://stacks.math.columbia.edu/tag/0116)
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

add_to_stacks 010Z "(1), the definition" QuasiIso

add_to_stacks 0115 "(1), the definition" QuasiIso

/-- A morphism `f : K ⟶ L` of complexes is a quasi-isomorphism if and only if the morphisms
`Hᵢ(K) ⟶ Hᵢ(L)` are isomorphisms. -/
@[stacks 010Z "(1)",
  stacks 0115 "(1)", sga "4½ Etat_0 3.1.7"]
lemma quasiIso_iff_isIso_homologyMap (f : K ⟶ L)
    [∀ i, K.HasHomology i] [∀ i, L.HasHomology i] :
    QuasiIso f ↔ ∀ i, IsIso (homologyMap f i) :=
  (quasiIso_iff f).trans (forall_congr' fun i ↦ quasiIsoAt_iff_isIso_homologyMap f i)

add_to_stacks 0110 "part 2" HomotopyEquiv.quasiIso_hom

add_to_stacks 0116 "part 2" HomotopyEquiv.quasiIso_hom

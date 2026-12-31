/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.HomologicalAlgebra.Filtration.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Filtered complexes

## Main definitions

* `CochainComplex.Filtered`: cochain complexes with a decreasing filtration by subcomplexes.
* `CochainComplex.Filtered.inducedFiltrationStep`: the step `F^pH^n` of the filtration induced on
  cohomology.

## References

* [Stacks Project, Tag 012L](https://stacks.math.columbia.edu/tag/012L)
* [Stacks Project, Tag 012P](https://stacks.math.columbia.edu/tag/012P)
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace CochainComplex

/-- A cochain complex of `C` with a decreasing filtration by subcomplexes indexed by `ℤ`.
Reducible, so that the lemmas on filtered objects apply. -/
@[stacks 012L "as a complex filtered by subcomplexes, the same datum as a complex of `Fil(𝒜)`",
  ega "0 11.2.2"]
abbrev Filtered (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : Type _ :=
  FilteredObject (CochainComplex C ℤ) ℤᵒᵖ

namespace Filtered

variable {C : Type u} [Category.{v} C] [Abelian C] (K : Filtered C) (n : ℤ)

/-- The step `F^pH^n(K)` of the induced filtration: the image of `H^n(F^pK) ⟶ H^n(K)`. Reducible,
so that the lemmas on images apply. -/
noncomputable abbrev inducedFiltrationStep (p : ℤ) : Subobject (K.X.homology n) :=
  imageSubobject (HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n)

/-- The filtration induced on cohomology is decreasing. -/
lemma inducedFiltrationStep_antitone : Antitone (K.inducedFiltrationStep n) := fun p q h ↦ by
  have e : HomologicalComplex.homologyMap (K.filtration.ι.app (op q)) n =
      HomologicalComplex.homologyMap (K.filtration.diagram.map (opHomOfLE h)) n ≫
        HomologicalComplex.homologyMap (K.filtration.ι.app (op p)) n := by
    rw [← HomologicalComplex.homologyMap_comp, K.filtration.diagram_map_comp_ι_app]
  simp only [inducedFiltrationStep, e]
  exact imageSubobject_comp_le _ _

end Filtered

end CochainComplex

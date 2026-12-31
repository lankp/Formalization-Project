/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/HomologicalFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Preliminaries.HomologicalAlgebra.Abelian.Basic

/-!
# The submodule of an image subobject

## Main results

* `CochainComplex.Tor.subobjectModule_imageSubobject`: the submodule given by the image of a
  morphism of modules is the range of the morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.Tor

universe u v w

/-- The submodule given by the image of a morphism of modules is the range of the morphism. -/
theorem subobjectModule_imageSubobject
    {R : Type u} [Ring R] {X Y : ModuleCat.{v} R} (f : X ⟶ Y) :
    ModuleCat.subobjectModule Y (imageSubobject f) = LinearMap.range f.hom := by
  change LinearMap.range (imageSubobject f).arrow.hom = _
  conv_rhs => rw [← imageSubobject_arrow_comp f]
  rw [ModuleCat.hom_comp,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr
        ((ModuleCat.epi_iff_surjective (factorThruImageSubobject f)).mp inferInstance))]

end CochainComplex.Tor

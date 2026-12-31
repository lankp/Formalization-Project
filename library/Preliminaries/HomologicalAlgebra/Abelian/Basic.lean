/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Abelian/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.RegularCategory.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Epimorphisms in abelian categories

## Main definitions

* `CategoryTheory.Abelian.isoCokernelKernel`: the target of an epimorphism is the cokernel of its
  kernel.

## Main results

* `CategoryTheory.Abelian.abelianRegular`: an abelian category is regular.

## References

* [Stacks Project, Tag 0109](https://stacks.math.columbia.edu/tag/0109)
* [Stacks Project, Tag 010D](https://stacks.math.columbia.edu/tag/010D)
* [Stacks Project, Tag 05PJ](https://stacks.math.columbia.edu/tag/05PJ)
* [Stacks Project, Tag 05PK](https://stacks.math.columbia.edu/tag/05PK)
-/

@[expose] public section

add_to_stacks 0109 CategoryTheory.Abelian
add_to_stacks 010D CategoryTheory.Abelian.hasFiniteLimits
add_to_stacks 010D CategoryTheory.Abelian.hasFiniteColimits
add_to_stacks 05PJ CategoryTheory.Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct
add_to_stacks 05PJ CategoryTheory.Abelian.BiproductToPushoutIsCokernel.isColimitBiproductToPushout
add_to_stacks 05PK CategoryTheory.Abelian.epi_pullback_of_epi_f
add_to_stacks 05PK CategoryTheory.Abelian.mono_pushout_of_mono_g

namespace CategoryTheory.Abelian

open Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- The composition of an epimorphism `f` with the inverse of `coimage f ⟶ Y` is the projection to
the cokernel of the kernel of `f`. -/
@[simp]
lemma comp_inv_factorThruCoimage {X Y : C} (f : X ⟶ Y) [Epi f] :
    f ≫ inv (Abelian.factorThruCoimage f) = cokernel.π (kernel.ι f) := by
  rw [← cancel_mono (Abelian.factorThruCoimage f)]
  simp

/-- The target of an epimorphism `f` is the cokernel of the kernel of `f`. -/
noncomputable def isoCokernelKernel {X Y : C} (f : X ⟶ Y) [Epi f] :
    Y ≅ cokernel (kernel.ι f) :=
  IsColimit.coconePointUniqueUpToIso
    (t := CokernelCofork.ofπ (cokernel.π (kernel.ι f)) (cokernel.condition (kernel.ι f)))
    (epiIsCokernelOfKernel
      (KernelFork.ofι (kernel.ι f) (kernel.condition f)) (kernelIsKernel f))
    (cokernelIsCokernel (kernel.ι f))

/-- An abelian category is regular. -/
instance (priority := 100) abelianRegular : Regular C where
  hasCoequalizer_of_isKernelPair := inferInstance
  regularEpiIsStableUnderBaseChange := .mk' fun _ _ _ f g _ hg ↦
    have := (MorphismProperty.regularEpi_iff g).1 hg
    (MorphismProperty.regularEpi_iff _).2 (IsRegularEpiCategory.regularEpiOfEpi (pullback.fst f g))

end CategoryTheory.Abelian

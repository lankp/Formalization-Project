/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraEpiDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison

/-!
# Locally surjective morphisms of presheaves of modules

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe v u w t

namespace DCAG.SheafOfModules

section Presheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ RingCat.{t}}

/-- The composition of locally surjective morphisms of presheaves of modules is locally surjective.
-/
theorem isLocallySurjective_comp {M N P : PresheafOfModules.{w} R} {f : M ⟶ N} {g : N ⟶ P}
    (hf : PresheafOfModules.IsLocallySurjective J f)
    (hg : PresheafOfModules.IsLocallySurjective J g) :
    PresheafOfModules.IsLocallySurjective J (f ≫ g) := by
  change Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R).map (f ≫ g))
  rw [Functor.map_comp]
  infer_instance

/-- An isomorphism of presheaves of modules is locally surjective. -/
theorem isLocallySurjective_of_isIso {M N : PresheafOfModules.{w} R} (f : M ⟶ N)
    (hf : IsIso f) : PresheafOfModules.IsLocallySurjective J f := by
  have : IsIso ((PresheafOfModules.toPresheaf R).map f) := inferInstance
  infer_instance

end Presheaf

end DCAG.SheafOfModules

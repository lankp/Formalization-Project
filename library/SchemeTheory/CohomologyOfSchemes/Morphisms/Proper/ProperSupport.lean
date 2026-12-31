/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Proper/ProperSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoretic

/-!
# Modules with proper support

Let `f : X ⟶ S` be a morphism locally of finite type and `F` a quasi-coherent module of finite type.
The support of `F` is proper over `S` if and only if the scheme-theoretic support is.

## Main results

* `isProperOver_supp_iff_isProper_schemeTheoreticSupport`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0CYS
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
  (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]

/-- The support of a quasi-coherent module of finite type is proper over `S` if and only if its
scheme-theoretic support is. -/
@[stacks 0CYS "conditions (1) and (2)"]
theorem isProperOver_supp_iff_isProper_schemeTheoreticSupport :
    IsProperOver f ⟨SheafOfModules.supp F, SheafOfModules.isClosed_supp F⟩ ↔
      IsProper ((schemeTheoreticSupport F).subschemeι ≫ f) := by
  have hsupp : (schemeTheoreticSupport F).support =
      (⟨SheafOfModules.supp F, SheafOfModules.isClosed_supp F⟩ : Closeds X) :=
    Closeds.ext (supp_eq_support_schemeTheoreticSupport F).symm
  exact ⟨fun h ↦ (exists_isProper_iff_forall_isProper f _).1
      ((isProperOver_iff_exists_isProper f _).1 h) _ hsupp,
    fun h ↦ (isProperOver_iff_exists_isProper f _).2 ⟨_, hsupp, h⟩⟩

end AlgebraicGeometry.Scheme.Modules

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentModules
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.TransitionTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosureEssSurj
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCoherator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDirectSums
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# The inverse image of modules is a left adjoint

The inverse image of modules along a morphism of algebraic spaces is a left adjoint, so it preserves
colimits.  The isomorphism of the inverse images along equal morphisms is natural in the module.

## Main results

* `AlgebraicGeometry.Space.modulePullback_isLeftAdjoint`: the inverse image of modules along a
  morphism of algebraic spaces is a left adjoint.
* `AlgebraicGeometry.Space.pullbackTransport_naturality₂`: the isomorphism `f^*M ≅ g^*M` for `f = g`
  is natural in `M`.

## Implementation notes

`CategoryTheory.comp₂` names the composite of two morphisms.  Stated with it, naturality is applied
without reducing the composition of modules, which the kernel does not finish.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 077X, 0441, 043W, 03LU, 03M1
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ u

namespace CategoryTheory

/-- The composite of two morphisms, by name. -/
def comp₂ {C : Type u₁} [Category.{v₁} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  f ≫ g

/-- `comp₂ f g` is `f ≫ g`. -/
theorem comp₂_eq {C : Type u₁} [Category.{v₁} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    comp₂ f g = f ≫ g :=
  rfl

end CategoryTheory

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A : AlgebraicSpaces B S hS}

/-- The inverse image of modules along a morphism of algebraic spaces is a left adjoint of the
direct image. -/
instance modulePullback_isLeftAdjoint {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (modulePullback B S hS f).IsLeftAdjoint :=
  (modulePullbackAdjunction B S hS f).isLeftAdjoint

/-- The isomorphism `f^*M ≅ g^*M` for `f = g` is natural in the module `M`. -/
theorem pullbackTransport_naturality₂ {T X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N) {f g : T ⟶ X} (h : f = g) :
    comp₂ (pullbackTransport M h) ((modulePullback B S hS g).map φ) =
      comp₂ ((modulePullback B S hS f).map φ) (pullbackTransport N h) := by
  rw [comp₂_eq, comp₂_eq]
  exact (pullbackTransport_naturality φ h).symm

end AlgebraicGeometry.Space

end

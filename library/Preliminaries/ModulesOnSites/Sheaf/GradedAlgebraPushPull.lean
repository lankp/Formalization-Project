/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPushPull.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraMonoidalAdjunction
public import Preliminaries.Tags.StacksAttribute

/-!
# Direct and inverse images of sheaves of graded algebras on ringed spaces

## References

* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
-/

@[expose] public section

open CategoryTheory MonoidalCategory CategoryTheory.Sheaf PresheafOfModules AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace DCAG.PullbackMonoidalSheaf
open DCAG.PullbackGradedAlgebra SheafOfModules.GradedAlgebra

open scoped TensorProduct

universe u

namespace DCAG.PushforwardGradedAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
  DCAG.PullbackGradedAlgebra.pullbackStrictMonoidal

/-- The direct image of sheaves of modules along a morphism of ringed spaces is a lax monoidal
functor. -/
@[instance_reducible]
noncomputable def pushforwardFunctorLaxMonoidal : (pushforwardFunctor f).LaxMonoidal :=
  (pullbackAdjunction f).rightAdjointLaxMonoidal

attribute [local instance] pushforwardFunctorLaxMonoidal

/-- The direct image `f_* A` of a sheaf of graded algebras, with `(f_* A)ₙ = f_*(Aₙ)`. -/
noncomputable def pushforwardGradedAlgebra
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)) :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y) :=
  transport (Osharp := X.sheaf) (Psharp := Y.sheaf) (pushforwardFunctor f) A
    (structureSheafRing X).property (structureSheafRing Y).property

/-- The inverse image of sheaves of graded algebras is left adjoint to the direct image. -/
noncomputable def pullbackPushforwardGradedAlgebraAdjunction :
    transportFunctor (Osharp := Y.sheaf) (Psharp := X.sheaf) (pullbackFunctor f)
        (structureSheafRing Y).property (structureSheafRing X).property ⊣
      transportFunctor (Osharp := X.sheaf) (Psharp := Y.sheaf) (pushforwardFunctor f)
        (structureSheafRing X).property (structureSheafRing Y).property :=
  transportAdjunction (Osharp := X.sheaf) (Psharp := Y.sheaf) (pullbackAdjunction f)
    (structureSheafRing X).property (structureSheafRing Y).property

end DCAG.PushforwardGradedAlgebra

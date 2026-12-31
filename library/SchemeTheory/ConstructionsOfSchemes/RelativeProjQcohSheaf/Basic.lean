/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LaurentAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The graded map of a quadruple

Let `f : T ⟶ S` be a morphism of schemes, `𝒜` a graded `𝒪_S`-algebra, `d` an integer and `L` an
invertible module on `T`. A *quadruple* `(d, f, L, ψ)` ([Stacks, Tag 01NS]) contains a homomorphism
of graded algebras `ψ : f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}`, where `𝒜^{(d)}` has the pieces `𝒜_{nd}`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.laurent`: the Laurent algebra of `L`, the sum of its
  integral tensor powers.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting`: the homomorphisms `ψ`.

## Implementation notes

The surjectivity of `ψ` in degree one is not part of `Twisting`.  It is a field of
`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple`.

## References

* [Stacks Project, Tag 01O6](https://stacks.math.columbia.edu/tag/01O6)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory PresheafOfModules

open scoped TensorProduct

universe v u w

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-- Sheaves of modules on the ringed space of a scheme form an abelian category. -/
@[instance_reducible]
def modulesAbelian (X : Scheme.{u}) :
    Abelian (SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :=
  inferInstanceAs (Abelian X.Modules)

/-- Sheaves of modules on the ringed space of a scheme have coproducts. -/
theorem modulesHasCoproducts (X : Scheme.{u}) :
    HasCoproducts.{0} (SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :=
  inferInstanceAs (HasCoproducts.{0} X.Modules)

attribute [local instance] modulesAbelian modulesHasCoproducts

variable {T S : Scheme.{u}}

/-- The morphism of ringed spaces of a morphism of schemes. -/
abbrev ringedSpaceHom (f : T ⟶ S) : T.toRingedSpace ⟶ S.toRingedSpace := f.toLRSHom.toShHom

/-- The structure presheaf of the ringed space of a scheme is a sheaf. -/
abbrev isSheafStruct (X : Scheme.{u}) :=
  (structureSheafRing X.toRingedSpace).property

variable (f : T ⟶ S)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
  (M : SheafOfModules.GradedModule.{u, u, u} A) (d : ℤ)
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The Laurent algebra of an invertible module `L`: the graded algebra with the pieces `L^{⊗ n}`
for all integers `n`. -/
abbrev laurent : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf T.toRingedSpace) :=
  laurentAlgebra T.toRingedSpace.presheaf (isSheafStruct T) L

/-- A homomorphism of graded algebras `ψ : f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}`.  The piece of degree `i` of
`𝒜^{(d)}` is `𝒜_{id}`. -/
structure Twisting where
  /-- The homogeneous components `f^*𝒜_{id} ⟶ L^{⊗ i}` of `ψ`. -/
  app (i : ℤ) : (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i
  /-- The map `ψ` is multiplicative. -/
  app_mul (i j : ℤ) :
    MonoidalCategoryStruct.tensorHom (app i) (app j) ≫ (laurent L).mulSheaf i j =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
        app (i + j)
  /-- The map `ψ` preserves the unit. -/
  app_one :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
        app 0 =
      SheafOfModules.GradedAlgebra.oneHom (laurent L)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

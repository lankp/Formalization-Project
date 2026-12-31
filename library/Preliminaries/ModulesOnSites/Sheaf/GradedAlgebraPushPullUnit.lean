/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPushPullUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushPull
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupport
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators

/-!
# The unit of pullback and direct image of sheaves of graded algebras
-/

@[expose] public section

open CategoryTheory MonoidalCategory CategoryTheory.Sheaf PresheafOfModules AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace DCAG.PullbackMonoidalSheaf
open DCAG.PullbackGradedAlgebra

universe v₁ v₂ u₁ u₂ u w

namespace SheafOfModules.GradedAlgebra

section Adjunction

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Psharp : Sheaf K CommRingCat.{w}}
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]

attribute [local instance] DCAG.TensorSheafWorld.monoidalCategory

variable {L : SheafOfModules.{w} (toRingCat K Psharp) ⥤ SheafOfModules.{w} (toRingCat J Osharp)}
  {G : SheafOfModules.{w} (toRingCat J Osharp) ⥤ SheafOfModules.{w} (toRingCat K Psharp)}
  (adj : L ⊣ G) [L.Monoidal] [G.LaxMonoidal] [adj.IsMonoidal]
  (hO : Presheaf.IsSheaf J
    (DCAG.ringPresheaf Osharp.obj))
  (hP : Presheaf.IsSheaf K
    (DCAG.ringPresheaf Psharp.obj))

include hO hP

/-- The unit of an adjunction of graded algebras is that of modules in each degree. -/
theorem transportAdjunction_unit_app_app (B : GradedAlgebra.{w, w} (toRingCat K Psharp)) (n : ℤ) :
    ((transportAdjunction adj hO hP).unit.app B).app n = adj.unit.app (B.piece n) := by
  rw [← (transportAdjunction adj hO hP).homEquiv_id B]
  simp only [transportAdjunction_homEquiv]
  exact adj.homEquiv_id (B.piece n)

end Adjunction

end SheafOfModules.GradedAlgebra

namespace DCAG.PushforwardGradedAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
  DCAG.PullbackGradedAlgebra.pullbackStrictMonoidal pushforwardFunctorLaxMonoidal

/-- The homomorphism `A ⟶ f_* f^* A` of sheaves of graded algebras. -/
noncomputable def gradedUnit (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)) :
    A ⟶ (SheafOfModules.GradedAlgebra.transportFunctor (pushforwardFunctor f)
        (structureSheafRing X).property (structureSheafRing Y).property).obj
      ((SheafOfModules.GradedAlgebra.transportFunctor (pullbackFunctor f)
        (structureSheafRing Y).property (structureSheafRing X).property).obj A) :=
  (pullbackPushforwardGradedAlgebraAdjunction f).unit.app A

/-- The homomorphism `A ⟶ f_* f^* A` in degree `n` is the unit of `f^* ⊣ f_*` at `A_n`. -/
theorem pullbackPushforwardGradedAlgebraAdjunction_unit_app_app
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)) (n : ℤ) :
    (gradedUnit f A).app n =
      (modulePullbackPushforwardAdjunction f).unit.app (A.piece n) :=
  SheafOfModules.GradedAlgebra.transportAdjunction_unit_app_app (pullbackAdjunction f)
    (structureSheafRing X).property (structureSheafRing Y).property A n

end DCAG.PushforwardGradedAlgebra

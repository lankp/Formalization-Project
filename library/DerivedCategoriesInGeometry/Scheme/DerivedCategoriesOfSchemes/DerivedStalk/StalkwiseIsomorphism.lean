/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/StalkwiseIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero

/-!
# The derived stalk functor

The stalk functor on sheaves of modules over a sheaf of rings `𝒪` on a topological space is exact,
so it induces a functor `D(𝒪) ⥤ D(𝒪_x)` for every point `x`.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.derivedStalkFunctor`: the functor `D(𝒪) ⥤ D(𝒪_x)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.SheafOfModules ExtensionByZeroModules

namespace AlgebraicGeometry.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  (x : X)

/-- The derived stalk functor `D(𝒪) ⥤ D(𝒪_x)`, induced by the exact stalk functor. -/
def derivedStalkFunctor :
    DerivedCategory (_root_.SheafOfModules.{u} O) ⥤
      DerivedCategory (ModuleCat.{u}
        (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)) :=
  (stalkFunctor O x).mapDerivedCategory

/-- The derived stalk of the `n`-th cohomology sheaf: taking the derived stalk and then homology
in degree `n` is taking homology in degree `n` and then the stalk. -/
def derivedStalkHomologyIso (n : ℤ) :
    derivedStalkFunctor O x ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u}
        (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)) n ≅
      DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) n ⋙ stalkFunctor O x :=
  (stalkFunctor O x).mapDerivedCategoryHomologyIso n

end AlgebraicGeometry.SheafOfModules

namespace DCAG.Cohomology.StalkwiseIso

universe u d

variable {X : TopCat.{u}} (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasDerivedCategory.{d} (_root_.SheafOfModules.{u} O)]

/-- A morphism of the unbounded derived category of sheaves of `𝒪`-modules is an isomorphism
if, in every degree, the induced map of cohomology sheaves is an isomorphism on the stalk of
the underlying presheaf of abelian groups at every point. -/
theorem isIso_of_forall_stalkAddCommGroup_isIso
    {E F : DerivedCategory (_root_.SheafOfModules.{u} O)} (φ : E ⟶ F)
    (h : ∀ (i : ℤ) (x : X), IsIso ((stalkAddCommGroupFunctor O x).map
      ((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).map φ))) :
    IsIso φ := by
  rw [DerivedCategory.isIso_iff]
  intro i
  exact isIso_of_stalk_isIso O _ (h i)

/-- The stalkwise criterion with the stalks taken over the stalk ring: a morphism of the
derived category is an isomorphism if each induced map of cohomology sheaves is an isomorphism
of `𝒪_x`-modules on every stalk. -/
theorem isIso_of_forall_stalk_isIso
    {E F : DerivedCategory (_root_.SheafOfModules.{u} O)} (φ : E ⟶ F)
    (h : ∀ (i : ℤ) (x : X), IsIso ((stalkFunctor O x).map
      ((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).map φ))) :
    IsIso φ := by
  refine isIso_of_forall_stalkAddCommGroup_isIso O φ fun i x => ?_
  have := h i x
  exact Functor.map_isIso
    (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))
      AddCommGrpCat.{u})
    ((stalkFunctor O x).map
      ((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).map φ))

/-- **The stalkwise criterion over the stalk ring.** A morphism of the unbounded derived
category of sheaves of `𝒪`-modules is an isomorphism exactly when, in every degree, the
induced map of cohomology sheaves is an isomorphism of `𝒪_x`-modules on every stalk.

This is the form a statement about the local rings can be fed into, the stalk of the `i`-th
cohomology sheaf being an honest module over the stalk of `𝒪`. -/
theorem isIso_iff_forall_stalk_isIso
    {E F : DerivedCategory (_root_.SheafOfModules.{u} O)} (φ : E ⟶ F) :
    IsIso φ ↔ ∀ (i : ℤ) (x : X), IsIso ((stalkFunctor O x).map
      ((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).map φ)) := by
  refine ⟨fun hφ i x => ?_, isIso_of_forall_stalk_isIso O φ⟩
  have := hφ
  exact Functor.map_isIso _ _

end DCAG.Cohomology.StalkwiseIso

namespace DCAG.Cohomology.StalkwiseIso

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- **Invertibility in the derived category is detected by the derived stalks.** A morphism of
the unbounded derived category of sheaves of `𝒪`-modules is an isomorphism exactly when its
derived stalk is an isomorphism at every point.

This is `isIso_iff_forall_stalk_isIso` with its two quantifiers contracted to one, by
`CategoryTheory.Functor.isIso_mapDerivedCategory_map_iff`. -/
theorem isIso_iff_forall_derivedStalk_isIso
    {E F : DerivedCategory (_root_.SheafOfModules.{u} O)} (φ : E ⟶ F) :
    IsIso φ ↔ ∀ x : X,
      IsIso ((AlgebraicGeometry.SheafOfModules.derivedStalkFunctor O x).map φ) := by
  rw [isIso_iff_forall_stalk_isIso O φ, forall_comm]
  exact forall_congr' fun x =>
    ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).isIso_mapDerivedCategory_map_iff φ).symm

end DCAG.Cohomology.StalkwiseIso

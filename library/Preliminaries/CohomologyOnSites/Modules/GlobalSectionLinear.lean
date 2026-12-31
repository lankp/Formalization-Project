/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/GlobalSectionLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.DerivedLinear

/-!
# The linear structure on sheaves of modules over the global sections

Let `O` be a sheaf of commutative rings on a site `C`. Multiplication by a global section of `O` is
an endomorphism of every sheaf of `O`-modules, natural in the sheaf. So sheaves of `O`-modules form
a `Γ(C, O)`-linear category, and the global sections and the cohomology are `Γ(C, O)`-linear
functors.

The rings have type `RingCat`, and commutativity is the hypothesis
`∀ X, IsMulCommutative (O.obj.obj X)`.

## Main definitions

* `DCAG.Cohomology.SiteModules.globalSmul`: the multiplication by a global section of `O`.
* `DCAG.Cohomology.SiteModules.homModule`: the `Γ(C, O)`-module of morphisms between two sheaves of
  `O`-modules.
* `DCAG.Cohomology.SiteModules.linearSheafOfModules`: the linear structure on the category.
* `DCAG.Cohomology.SiteModules.cohomologyDeltaFunctor`: the cohomology, as a `δ`-functor.

## Main results

* `DCAG.Cohomology.SiteModules.globalSectionsFunctor_linear`,
  `DCAG.Cohomology.SiteModules.globalModuleCohomology_linear`: the global sections and the
  cohomology are `Γ(C, O)`-linear.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped IsMulCommutative

attribute [local instance] HasDerivedCategory.standard

universe u v r w

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{r}) [∀ X : Cᵒᵖ, IsMulCommutative (O.obj.obj X)]

/-- The ring of global sections of a sheaf of commutative rings is commutative. -/
instance globalIsMulComm : IsMulCommutative ↥(GlobalSectionRing O) where
  is_comm := ⟨fun a b ↦ Subtype.ext (funext fun X ↦ mul_comm (a.1 X) (b.1 X))⟩

/-- The multiplication by a global section of `O` on a sheaf of `O`-modules. -/
def globalSmul (a : GlobalSectionRing O) (M : SheafOfModules.{w} O) : M ⟶ M :=
  (DCAG.SheafOfModules.globalSectionToEnd O ⟨a.1, a.2⟩).asHom.app M

/-- Over `X`, the morphism `globalSmul O a M` is the multiplication by the value of `a` at `X`. -/
theorem globalSmul_app (a : GlobalSectionRing O) (M : SheafOfModules.{w} O) (X : Cᵒᵖ)
    (x : M.val.obj X) : (globalSmul O a M).val.app X x = a.1 X • x := rfl

/-- The multiplication by a global section is natural in the sheaf of modules. -/
theorem comp_globalSmul (a : GlobalSectionRing O) {M N : SheafOfModules.{w} O} (f : M ⟶ N) :
    f ≫ globalSmul O a N = globalSmul O a M ≫ f :=
  (DCAG.SheafOfModules.globalSectionToEnd O ⟨a.1, a.2⟩).asHom.naturality f

/-- The multiplication by `1` is the identity. -/
theorem globalSmul_one (M : SheafOfModules.{w} O) : globalSmul O 1 M = 𝟙 M := by
  ext X x
  exact one_smul (O.obj.obj X) x

/-- The multiplication by `a * b` is the composition of those by `a` and by `b`. -/
theorem globalSmul_mul (a b : GlobalSectionRing O) (M : SheafOfModules.{w} O) :
    globalSmul O (a * b) M = globalSmul O a M ≫ globalSmul O b M := by
  ext X x
  exact (congrArg (· • x) (mul_comm (a.1 X) (b.1 X))).trans (mul_smul (b.1 X) (a.1 X) x)

/-- The multiplication by `a + b` is the sum of those by `a` and by `b`. -/
theorem globalSmul_add (a b : GlobalSectionRing O) (M : SheafOfModules.{w} O) :
    globalSmul O (a + b) M = globalSmul O a M + globalSmul O b M := by
  ext X x
  exact add_smul (a.1 X) (b.1 X) x

/-- The multiplication by `0` is zero. -/
theorem globalSmul_zero (M : SheafOfModules.{w} O) :
    globalSmul O (0 : GlobalSectionRing O) M = 0 := by
  ext X x
  exact zero_smul (O.obj.obj X) x

/-- The morphisms between two sheaves of `O`-modules form a module over `Γ(C, O)`. -/
instance homModule (M N : SheafOfModules.{w} O) :
    Module ↥(GlobalSectionRing O) (M ⟶ N) where
  smul a f := globalSmul O a M ≫ f
  one_smul f := by
    change globalSmul O 1 M ≫ f = f
    rw [globalSmul_one, Category.id_comp]
  mul_smul a b f := by
    change globalSmul O (a * b) M ≫ f = globalSmul O a M ≫ globalSmul O b M ≫ f
    rw [globalSmul_mul, Category.assoc]
  smul_zero a := by
    change globalSmul O a M ≫ (0 : M ⟶ N) = 0
    simp
  smul_add a f g := by
    change globalSmul O a M ≫ (f + g) = globalSmul O a M ≫ f + globalSmul O a M ≫ g
    simp
  add_smul a b f := by
    change globalSmul O (a + b) M ≫ f = globalSmul O a M ≫ f + globalSmul O b M ≫ f
    rw [globalSmul_add, Preadditive.add_comp]
  zero_smul f := by
    change globalSmul O (0 : GlobalSectionRing O) M ≫ f = 0
    rw [globalSmul_zero, Limits.zero_comp]

/-- The multiple `a • f` is the composition of `globalSmul O a M` with `f`. -/
theorem smul_def (a : GlobalSectionRing O) {M N : SheafOfModules.{w} O} (f : M ⟶ N) :
    a • f = globalSmul O a M ≫ f := rfl

/-- Sheaves of `O`-modules form a `Γ(C, O)`-linear category. -/
instance linearSheafOfModules : Linear ↥(GlobalSectionRing O) (SheafOfModules.{w} O) where
  smul_comp M N P a f g := by
    change (globalSmul O a M ≫ f) ≫ g = globalSmul O a M ≫ f ≫ g
    rw [Category.assoc]
  comp_smul M N P f a g := by
    change f ≫ globalSmul O a N ≫ g = globalSmul O a M ≫ f ≫ g
    rw [← Category.assoc, comp_globalSmul, Category.assoc]

/-- The multiplication by `a` is the multiple `a • 𝟙 M`. -/
theorem globalSmul_eq_smul_id (a : GlobalSectionRing O) (M : SheafOfModules.{w} O) :
    globalSmul O a M = a • 𝟙 M := by
  rw [smul_def, Category.comp_id]

/-- The functor of global sections is `Γ(C, O)`-linear. -/
instance globalSectionsFunctor_linear :
    Functor.Linear ↥(GlobalSectionRing O) (globalSectionsFunctor.{u, v, r, w} O) where
  map_smul {M N} f a := by
    change (globalSectionsFunctor O).map (globalSmul O a M ≫ f) = _
    rw [Functor.map_comp]
    have h : (globalSectionsFunctor O).map (globalSmul O a M) = a • 𝟙 _ := by
      ext s
      exact Subtype.ext rfl
    rw [h, Linear.smul_comp, Category.id_comp]

/-- The cohomology of sheaves of `O`-modules is `Γ(C, O)`-linear. -/
instance globalModuleCohomology_linear (p : ℕ) :
    Functor.Linear ↥(GlobalSectionRing O) (globalModuleCohomology.{u, v, r, w} O p) :=
  DCAG.DerivedLinear.rightDerived_linear _ p

/-! ### The long exact cohomology sequence -/

/-- The cohomology of sheaves of `O`-modules, as a `δ`-functor. -/
def cohomologyDeltaFunctor :
    DeltaFunctor (SheafOfModules.{max u v r w} O)
      (ModuleCat.{max u v r w} ↥(GlobalSectionRing O)) :=
  DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (globalSectionsFunctor.{u, v, r, max u v r w} O)

/-- The cohomology of sheaves of `O`-modules is additive. -/
instance globalModuleCohomology_additive (p : ℕ) :
    (globalModuleCohomology.{u, v, r, w} O p).Additive :=
  (cohomologyDeltaFunctor.{u, v, r, w} O).additive p

end DCAG.Cohomology.SiteModules

end

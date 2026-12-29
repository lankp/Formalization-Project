/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/GlobalSectionLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.DerivedLinear

/-!
# Global sections as scalars: the linear structure on sheaves of modules, and the subsheaf `I F`

Let `(C, J)` be a site and `O` a sheaf of rings on it whose rings of sections are commutative.
Multiplying by a compatible family of local sections of `O` is an endomorphism of every sheaf of
`O`-modules, natural in the module
(`DCAG.SheafOfModules.globalSectionToEnd`); writing `a • f` for `globalSmul O a M ≫ f` therefore
makes every `Hom`-group a module over the ring `Γ(C, O)` of global sections and the whole
category `Γ(C, O)`-linear.  Global sections and, by `DCAG.DerivedLinear.rightDerived_linear`,
their right derived functors are then `Γ(C, O)`-linear functors: a scalar acts on
`Hᵖ(C, M)` by the cohomology of multiplication by that scalar on `M`.

For an ideal `I ⊆ Γ(C, O)` and a sheaf of modules `F`, the subsheaf `I F` is the image of the
single morphism `∐_{a ∈ I} F → F` assembled from multiplication by the elements of `I`.  Its
basic properties are those of an image: a morphism out of `I F` vanishes exactly when it kills
every `I`-multiple of `F`, and a morphism into `F` whose composite with the cokernel projection
of the generating morphism vanishes descends to `I F`.  The two induced maps are the
functoriality `I F → I G` in `F` and the degree-raising map `I F → L F` given by multiplication by
a scalar `a` with `I · a ⊆ L`.

Finally the long exact cohomology sequence of a short exact sequence of sheaves of `O`-modules is
recorded as a cohomological `δ`-functor, by transporting
`DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives` to the global-sections
functor.

## Main definitions

* `DCAG.Cohomology.SiteModules.globalSmul`: multiplication by a global section of `O` on a
  sheaf of `O`-modules.
* `DCAG.Cohomology.SiteModules.homModule` and `linearSheafOfModules`: the resulting
  `Γ(C, O)`-module structure on the `Hom`-groups, and the linear structure on the category.
* `DCAG.Cohomology.SiteModules.cohomologyDeltaFunctor`: the cohomology of sheaves of
  `O`-modules on the site, as a cohomological `δ`-functor.

## Main results

* `DCAG.Cohomology.SiteModules.globalSectionsFunctor_linear` and
  `globalModuleCohomology_linear`: global sections and their right derived functors are
  `Γ(C, O)`-linear.

## Implementation notes

Commutativity of the structure sheaf is assumed in the unbundled form
`∀ X, IsMulCommutative (O.obj.obj X)`, as in
`library/Preliminaries/ModulesOnSites/Sheaf/GlobalSectionSmul.lean`; the bundled
`CommRing Γ(C, O)` is then obtained from the scoped instance of the `IsMulCommutative`
namespace, which is what the `ModuleCat` linear structure over the coefficient ring needs.

The coproduct defining `I F` is indexed by `ULift ↥I` rather than by `↥I`: the ideal lives in the
universe `max u r` of the global sections, while the coproducts available in the module category
are those of the ambient module universe `max u v r w`.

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
  is_comm := ⟨fun a b => Subtype.ext (funext fun X => mul_comm (a.1 X) (b.1 X))⟩

/-- Multiplication by a global section of the structure sheaf. -/
def globalSmul (a : GlobalSectionRing O) (M : SheafOfModules.{w} O) : M ⟶ M :=
  (DCAG.SheafOfModules.globalSectionToEnd O ⟨a.1, a.2⟩).asHom.app M

/-- On sections over `X`, `globalSmul O a M` is multiplication by the section `a` over `X`. -/
theorem globalSmul_app (a : GlobalSectionRing O) (M : SheafOfModules.{w} O) (X : Cᵒᵖ)
    (x : M.val.obj X) : (globalSmul O a M).val.app X x = a.1 X • x := rfl

/-- Multiplication by a global section commutes with every morphism of sheaves of modules. -/
theorem comp_globalSmul (a : GlobalSectionRing O) {M N : SheafOfModules.{w} O} (f : M ⟶ N) :
    f ≫ globalSmul O a N = globalSmul O a M ≫ f :=
  (DCAG.SheafOfModules.globalSectionToEnd O ⟨a.1, a.2⟩).asHom.naturality f

/-- Multiplication by `1` is the identity. -/
theorem globalSmul_one (M : SheafOfModules.{w} O) : globalSmul O 1 M = 𝟙 M := by
  ext X x
  change (1 : O.obj.obj X) • x = x
  simp

/-- Multiplication by `a * b` is multiplication by `a` followed by multiplication by `b`. -/
theorem globalSmul_mul (a b : GlobalSectionRing O) (M : SheafOfModules.{w} O) :
    globalSmul O (a * b) M = globalSmul O a M ≫ globalSmul O b M := by
  ext X x
  change (a.1 X * b.1 X) • x = b.1 X • a.1 X • x
  rw [← mul_smul]
  exact congrArg (fun c => c • x) (mul_comm (a.1 X) (b.1 X))

/-- Multiplication by `a + b` is the sum of the multiplications by `a` and by `b`. -/
theorem globalSmul_add (a b : GlobalSectionRing O) (M : SheafOfModules.{w} O) :
    globalSmul O (a + b) M = globalSmul O a M + globalSmul O b M := by
  ext X x
  change (a.1 X + b.1 X) • x = _
  rw [add_smul]
  rfl

/-- Multiplication by `0` is the zero morphism. -/
theorem globalSmul_zero (M : SheafOfModules.{w} O) :
    globalSmul O (0 : GlobalSectionRing O) M = 0 := by
  ext X x
  change (0 : O.obj.obj X) • x = _
  rw [zero_smul]
  rfl

/-- Morphisms of sheaves of modules are a module over the ring of global sections. -/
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

/-- The scalar action of a global section `a` on a morphism `f` is `globalSmul O a M ≫ f`. -/
theorem smul_def (a : GlobalSectionRing O) {M N : SheafOfModules.{w} O} (f : M ⟶ N) :
    a • f = globalSmul O a M ≫ f := rfl

/-- Sheaves of modules form a linear category over the ring of global sections. -/
instance linearSheafOfModules : Linear ↥(GlobalSectionRing O) (SheafOfModules.{w} O) where
  smul_comp M N P a f g := by
    change (globalSmul O a M ≫ f) ≫ g = globalSmul O a M ≫ f ≫ g
    rw [Category.assoc]
  comp_smul M N P f a g := by
    change f ≫ globalSmul O a N ≫ g = globalSmul O a M ≫ f ≫ g
    rw [← Category.assoc, comp_globalSmul, Category.assoc]

/-- Multiplication by `a` is the scalar `a` acting on the identity morphism. -/
theorem globalSmul_eq_smul_id (a : GlobalSectionRing O) (M : SheafOfModules.{w} O) :
    globalSmul O a M = a • 𝟙 M := by
  rw [smul_def, Category.comp_id]

/-- Global sections of a sheaf of modules, as a linear functor. -/
instance globalSectionsFunctor_linear :
    Functor.Linear ↥(GlobalSectionRing O) (globalSectionsFunctor.{u, v, r, w} O) where
  map_smul {M N} f a := by
    change (globalSectionsFunctor O).map (globalSmul O a M ≫ f) = _
    rw [Functor.map_comp]
    have h : (globalSectionsFunctor O).map (globalSmul O a M) = a • 𝟙 _ := by
      ext s
      exact Subtype.ext rfl
    rw [h, Linear.smul_comp, Category.id_comp]

/-- The cohomology of sheaves of modules is a linear functor over the ring of global sections. -/
instance globalModuleCohomology_linear (p : ℕ) :
    Functor.Linear ↥(GlobalSectionRing O) (globalModuleCohomology.{u, v, r, w} O p) :=
  DCAG.DerivedLinear.rightDerived_linear _ p

/-! ### The long exact cohomology sequence -/

/-- The cohomology of sheaves of `O`-modules on the site, as a cohomological `δ`-functor. -/
def cohomologyDeltaFunctor :
    DeltaFunctor (SheafOfModules.{max u v r w} O)
      (ModuleCat.{max u v r w} ↥(GlobalSectionRing O)) :=
  DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (globalSectionsFunctor.{u, v, r, max u v r w} O)

/-- The cohomology functors of sheaves of modules are additive. -/
instance globalModuleCohomology_additive (p : ℕ) :
    (globalModuleCohomology.{u, v, r, w} O p).Additive :=
  (cohomologyDeltaFunctor.{u, v, r, w} O).additive p

end DCAG.Cohomology.SiteModules

end

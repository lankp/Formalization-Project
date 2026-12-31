/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/AssociatedShiftFunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Normalized
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# The dimension function of a dualizing complex on a scheme

A dualizing complex `K` on a locally Noetherian scheme `X` determines an integer at each point `x`:
the shift for which the stalk of `K` at `x` is a normalized dualizing complex over `𝒪_{X,x}`.  This
is the function of [Stacks, Tag 0AWF].

## Main definitions

* `DCAG.Duality.schemeStalkModuleFunctor`: the stalk of a module at `x`, a module over `𝒪_{X,x}`.
* `DCAG.Duality.derivedStalkOfComplex`: the stalk of a complex, in the derived category.
* `DCAG.Duality.associatedShiftFunction`: the function.

## References

* [Stacks Project, Tag 0AWF](https://stacks.math.columbia.edu/tag/0AWF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.Duality

/-- The stalk at `x` of a sheaf of modules on a scheme, as a module over the local ring `𝒪_{X,x}`.
-/
def schemeStalkModuleFunctor {X : Scheme.{u}} (x : X) :
    SheafOfModules.{u} X.ringCatSheaf ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x ⋙
    ModuleCat.restrictScalars.{u, u}
      (SemilinearStalk.commStalkIso X.presheaf x).inv.hom

/-- The stalk functor is additive. -/
instance schemeStalkModuleFunctor_additive {X : Scheme.{u}} (x : X) :
    (schemeStalkModuleFunctor x).Additive := by
  let F := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x
  let H := ModuleCat.restrictScalars.{u, u}
    (SemilinearStalk.commStalkIso X.presheaf x).inv.hom
  constructor
  intro A B f g
  change H.map (F.map (f + g)) = H.map (F.map f) + H.map (F.map g)
  rw [F.map_add]
  exact H.map_add

/-- The stalk at `x` of a complex of sheaves of modules, as an object of the derived category of
`𝒪_{X,x}`-modules. -/
def derivedStalkOfComplex {X : Scheme.{u}} (x : X)
    [HasDerivedCategory (ModuleCat.{u} (X.presheaf.stalk x))]
    (E : CochainComplex X.Modules ℤ) :
    DerivedCategory (ModuleCat.{u} (X.presheaf.stalk x)) :=
  DerivedCategory.Q.obj
    (((schemeStalkModuleFunctor x).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)

/-- **Stacks Project, Tag 0AWF.** The dimension function of a dualizing complex `K` on a locally
Noetherian scheme: its value at `x` is the least `n` for which a complex `E` that represents `K`
has the stalk `E_x⟦-n⟧` a normalized dualizing complex. -/
def associatedShiftFunction {X : Scheme.{u}}
    [IsLocallyNoetherian X] [HasDerivedCategory X.Modules]
    (K : DerivedCategory X.Modules) : X → ℤ := fun x ↦
  sInf {n : ℤ | ∃ E : CochainComplex X.Modules ℤ,
    Nonempty (DerivedCategory.Q.obj E ≅ K) ∧
      Dualizing.IsNormalizedDualizingComplex
        (A := X.presheaf.stalk x) ((derivedStalkOfComplex x E)⟦-n⟧)}

end DCAG.Duality

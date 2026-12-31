/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/GradedSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.PropertiesOfSchemes.SubmoduleKernel
import SchemeTheory.AlgebraicAndFormalGeometry.PuncturedSpectrumPicard.PrincipalPowerSubscheme
import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice

/-!
# Sections of the ideal sheaf of an ideal of the base
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.Cohomology.FormalFunctions
open scoped AlgebraicGeometry
open AlgebraicGeometry.SheafOfModules.Submodule (asModules)

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Coherent

/-- The homomorphism `A ⟶ Γ(X, U)` of a morphism `X ⟶ Spec A`. -/
def baseSectionHom (A : Type u) [CommRing A] {X : Scheme.{u}}
    (fX : X ⟶ Spec (.of A)) (U : X.Opens) : A →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top (a := U))).op).hom.comp
    ((Scheme.ΓSpecIso (.of A)).inv ≫ fX.appTop).hom

/-- The sections of `J · 𝒪_X` on an affine open `U` are the ideal that `J` generates in `Γ(X, U)`.
-/
lemma baseIdealSheaf_ideal_eq_map (A : Type u) [CommRing A] (J : Ideal A)
    {X : Scheme.{u}} (fX : X ⟶ Spec (.of A)) (V : X.affineOpens) :
    (baseIdealSheaf A J fX).ideal V = Ideal.map (baseSectionHom A fX V.1) J := by
  rw [baseIdealSheaf_ideal, baseIdeal]
  exact Ideal.map_map _ _

end DCAG.Coherent

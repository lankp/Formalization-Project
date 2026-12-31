/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/HullExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Divisors.TorsionSubsheaf.Basic
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.MoreOnMorphisms.LocalRing

/-!
# The generic stalk of a module on an integral scheme

Let `X` be an integral scheme with generic point `η`. The stalk at `η` of an `𝒪_X`-module is a
vector space over the function field of `X`. A module has at most one section over an open that does
not contain `η`.

## Main definitions

* `AlgebraicGeometry.genericStalkModule`: the generic stalk of an `𝒪_X`-module on an integral
  scheme, as a module over the function field of `X`
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Gluing a section-level extension -/

/-- On an integral scheme a module has at most one section over an open set that misses the
generic point. -/
theorem subsingleton_sections_of_not_generic_mem {X : Scheme.{u}} [IsIntegral X]
    (F : X.Modules) (U : X.Opens) (hη : genericPoint X ∉ U) : Subsingleton Γ(F, U) := by
  have hU : U = ⊥ := bot_unique fun x hx => False.elim (hη
    (((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open U.isOpen hx))
  let hterm : Limits.IsTerminal (F.presheaf.obj (op U)) :=
    TopCat.Sheaf.isTerminalOfEqEmpty ⟨F.presheaf, F.isSheaf⟩ hU
  have := Limits.Concrete.uniqueOfTerminalOfPreserves _ hterm
  infer_instance

/-! ### The extension criterion -/

/-- The generic stalk of an `𝒪_X`-module on an integral scheme, as a module over the function
field of `X`. -/
public noncomputable instance genericStalkModule (X : Scheme.{u}) [IsIntegral X]
    (F : X.Modules) : Module X.functionField (F.presheaf.stalk (genericPoint X)) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F.val (genericPoint X)

end AlgebraicGeometry

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/ModuleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkLinearEquiv
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Support
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.ModuleFamily
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction

/-!
# Restriction of the family of cycles associated to a module

Let `f : X ⟶ S` be locally of finite type, let `F` be a quasi-coherent `𝒪_X`-module of finite
type whose support on every fibre of `f` has dimension at most `r`, and let `U ⊆ X` and `V ⊆ S`
be open subschemes with `f(U) ⊆ V`. Restricting `F` to `U` leaves the hypothesis intact — the
fibre `U_t` is an open subscheme of `X_{i t}` and the support of `F|_U` on it is the inverse
image of the support of `F` on `X_{i t}` — and the family of cycles associated to `F|_U` is the
restriction to `U/V` of the family associated to `F`.

Coefficientwise this says that the multiplicity of `F` is unchanged by restriction to an open
subscheme and that the relative dimension of a point of `U_t` over `κ(t)` equals the relative
dimension of its image in `X_{i t}` over `κ(i t)`.

## Main results

* `DCAG.Chow.sheafMultiplicity_eq_of_iso` — multiplicity is an isomorphism invariant.

## Implementation notes

The two fibres `U_t` and `X_{i t}` are compared by `AlgebraicGeometry.restrictedFiberMap`, the open
immersion of fibres attached to the commutative square, and the two modules on `U_t` obtained by
pulling `F` back in the two possible orders are compared by the pullback-composition isomorphism;
multiplicity is then transported along that isomorphism rather than recomputed. The structure
morphisms of the two fibres lie over the isomorphism `Spec κ(t) ≅ Spec κ(i t)` induced by `i`, so
the comparison of relative dimensions is
`DCAG.Chow.relativeDimension_eq_of_openImmersion_over_iso` and no transcendence degree is
computed here.

The stalk of a module of finite type pulled back along an open immersion is the base change of
the original stalk along the induced isomorphism of local rings (Tag 0098), and extension of
scalars along a surjection does not change length; that is the whole content of the invariance
of multiplicity.

## References

* [Stacks Project, Tag 0H4R](https://stacks.math.columbia.edu/tag/0H4R)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### Multiplicity under isomorphisms and open pullbacks -/

/-- Isomorphic modules have the same multiplicity at every point: their stalks are isomorphic as
modules over the stalk of the structure sheaf, and length is an isomorphism invariant. -/
theorem sheafMultiplicity_eq_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (x : X) :
    sheafMultiplicity M x = sheafMultiplicity N x :=
  let := SheafOfModules.FlatShortExact.stalkModule (X := X.toRingedSpace) M x
  let := SheafOfModules.FlatShortExact.stalkModule (X := X.toRingedSpace) N x
  congrArg (fun n : ℕ∞ => (n.toNat : ℤ))
    (SheafOfModules.FlatShortExact.stalkLinearEquivOfIso e x).length_eq

/-! ### The fibrewise support and multiplicity of a restricted module -/

/-- The fibre map of a square of open immersions is an open immersion, as an instance. -/
private instance isOpenImmersion_restrictedFiberMap {X S U V : Scheme.{u}} (f : X ⟶ S)
    (fU : U ⟶ V) (j : U ⟶ X) [IsOpenImmersion j] (i : V ⟶ S) [IsOpenImmersion i]
    (h : j ≫ f = fU ≫ i) (t : V) : IsOpenImmersion (restrictedFiberMap f fU j i h t) :=
  restrictedFiberMap_isOpenImmersion f fU j i h t

end DCAG.Chow

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FreenessOverDVR/TrivialityExample.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Module.PID
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Filtration
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.RingBase
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# The triviality criterion over a local domain is not vacuous

A finite locally free module is only locally trivial, but on a scheme carrying a point whose
only open neighbourhood is the whole space — for instance the closed point of the spectrum of a
local ring, which lies in every nonempty open — the local trivialization at that point is
already global. For a module which is free of rank `r` the global sections are then computed by
additivity: the free module is a biproduct of `r` copies of `𝒪_X`, and global sections, being an
additive functor, turn that biproduct into the product `Γ(X, ⊤)^r`.

Over a local domain `A` this makes the identity of `Spec A` a concrete morphism satisfying every
field of `TrivialityInput`: every finite locally free module on `Spec A` is free, the zeroth
cohomology is the module of global sections and so is `A^r`, and the higher cohomology vanishes
because `Spec A` is affine, which kills the torsion terms in the comparison.

## Main results

The elided prefix is `DCAG.AlgebraicGeometry.FreenessOverDVR`.

* `moduleGlobalSectionsFreeIso`: the global sections of the free module of rank `r` on a scheme
  `X` are `Γ(X, ⊤)^r`.

## Implementation notes

The local trivialization is transported from the open subscheme `⊤` to `X` along the inverse of
`AlgebraicGeometry.Scheme.topIso`, using that restriction along an open immersion is a left
adjoint and so carries free modules to free modules.

The `A`-module structure on the cohomology of the identity of `Spec A` is restriction of scalars
along `A ≅ Γ(Spec A, ⊤)`, so the comparison with `A^r` is the inverse of that isomorphism applied
coordinatewise.

## References

* [Stacks Project, Tag 0EXF](https://stacks.math.columbia.edu/tag/0EXF)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.FreenessOverDVR

attribute [local instance] HasDerivedCategory.standard

/-! ### Freeness from a point with no proper open neighbourhood -/

/-- The global sections of the free module of rank `r` on a scheme `X` are `Γ(X, ⊤)^r`: the
free module is a finite biproduct of copies of `𝒪_X`, and global sections, being additive,
turn that biproduct into a product. -/
def moduleGlobalSectionsFreeIso (X : Scheme.{u}) (r : ℕ) :
    (moduleGlobalSections X).obj (SheafOfModules.free.{u} (ULift.{u} (Fin r))) ≅
      ModuleCat.of Γ(X, ⊤) (Fin r → Γ(X, ⊤)) := by
  have h0 : HasFiniteBiproducts (SheafOfModules.{u} X.ringCatSheaf) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have h1 : HasBiproduct (fun _ : ULift.{u} (Fin r) => SheafOfModules.unit X.ringCatSheaf) :=
    inferInstance
  have h2 : HasBiproduct (fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf) := inferInstance
  have e1 : SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r)) ≅
      ⨁ (fun _ : ULift.{u} (Fin r) => SheafOfModules.unit X.ringCatSheaf) :=
    (biproduct.isoCoproduct _).symm
  have e2 : ⨁ (fun _ : ULift.{u} (Fin r) => SheafOfModules.unit X.ringCatSheaf) ≅
      ⨁ (fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf) :=
    biproduct.whiskerEquiv (f := fun _ : ULift.{u} (Fin r) => SheafOfModules.unit X.ringCatSheaf)
      (g := fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf) Equiv.ulift
      (fun _ => Iso.refl _)
  exact (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso (e1 ≪≫ e2) ≪≫
    (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapBiproduct
      (fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf) ≪≫
    ModuleCat.biproductIsoPi (fun _ : Fin r =>
      (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        (SheafOfModules.unit X.ringCatSheaf))

end DCAG.AlgebraicGeometry.FreenessOverDVR

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedProperCohomology/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.CoherentAdicSystem.Equivalence
public import SchemeTheory.CohomologyOfSchemes.RelativeAmpleTwistVanishing.Basic
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen

/-!
# Cohomology of graded modules

The cohomology `Hᵖ(X, N)` of a module on a scheme `X` is a module over `Γ(X, 𝒪_X)`, and over `R` if
`X` is a scheme over `Spec R`.  For a graded module `F` with pieces `Fₙ` let `Hᵖ(X, F)` be the
direct sum of the `Hᵖ(X, Fₙ)`.

## Main definitions

* `DCAG.AlgebraicGeometry.GradedProperCohomology.cohomologyOf`: the module `Hᵖ(X, N)`.
* `DCAG.AlgebraicGeometry.GradedProperCohomology.specAlgebraRingHom`: the homomorphism
  `R ⟶ Γ(Y, 𝒪_Y)`.
* `DCAG.AlgebraicGeometry.GradedProperCohomology.pieceModule`: the module `Fₙ`.
* `DCAG.AlgebraicGeometry.GradedProperCohomology.gradedCohomologySum`: the sum of the `Hᵖ(X, Fₙ)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0897
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample DCAG.RelativeVeryAmple
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.GradedProperCohomology

attribute [local instance] HasDerivedCategory.standard

/-! ### Cohomology as a module -/

/-- The cohomology `Hᵖ(X, N)` as a module over `Γ(X, 𝒪_X)`. -/
abbrev cohomologyOf (X : Scheme.{u}) (p : ℕ) (N : X.Modules) : ModuleCat.{u} Γ(X, ⊤) :=
  ((moduleGlobalSections X).rightDerived p).obj N

/-- The homomorphism `R ⟶ Γ(Y, 𝒪_Y)` of a morphism `Y ⟶ Spec R`. -/
abbrev specAlgebraRingHom (R : Type u) [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) : R →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom

/-! ### Graded modules -/

variable {X : Scheme.{u}}
  {𝓑 : _root_.SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf}

/-- The piece `Fₙ` of a graded module, as a module on `X`. -/
abbrev pieceModule (F : _root_.SheafOfModules.GradedModule 𝓑) (n : ℤ) : X.Modules :=
  F.piece n

/-- The direct sum of the `Hᵖ(X, Fₙ)`, for a graded module `F`. -/
abbrev gradedCohomologySum (F : _root_.SheafOfModules.GradedModule 𝓑) (p : ℕ) : Type u :=
  DirectSum ℤ fun n : ℤ ↦ ↥(cohomologyOf X p (pieceModule F n))

end DCAG.AlgebraicGeometry.GradedProperCohomology

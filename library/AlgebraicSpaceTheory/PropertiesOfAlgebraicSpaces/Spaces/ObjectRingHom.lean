/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperExtFiniteOverAffineObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Functions pulled back along a morphism to a scheme, as a ring homomorphism

## Main definitions

* `AlgebraicGeometry.Space.objectRingHom`: for a morphism `f : X ⟶ V` from an algebraic space to an
  object `V` of the big fppf site, the homomorphism from `Γ(V, 𝒪_V)` to the global sections of the
  structure sheaf of the small étale site of `X`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.Cohomology.SiteModules

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (V : BigFppfOver B S hS)

/-- The pullback of functions along a morphism `f : X ⟶ V` to an object of the site, as a ring
homomorphism into the global sections of the structure sheaf of the small étale ringed site of
`X`. -/
abbrev objectRingHom {X : AlgebraicSpaces B S hS}
    (f : X ⟶ (⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ : AlgebraicSpaces B S hS)) :
    Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+* GlobalSectionRing
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) :=
  pullbackToGlobalFunctions B S hS X V f

end AlgebraicGeometry.Space

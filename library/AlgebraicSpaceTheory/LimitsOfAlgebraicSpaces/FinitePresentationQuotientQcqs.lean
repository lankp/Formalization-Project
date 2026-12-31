/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationQuotientQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.Main
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Finite type quasi-coherent modules are quotients of finitely presented modules

Let `X` be a quasi-compact and quasi-separated algebraic space over `S` and `M` a quasi-coherent
`𝒪_X`-module of finite type. Then there is an epimorphism `G ⟶ M` with `G` an `𝒪_X`-module of finite
presentation.

## Main results

* `AlgebraicGeometry.Space.exists_epi_of_isFinitePresentationOnSite_of_isFiniteType`: let `X` be a
  quasi-compact and quasi-separated algebraic space and `M` a quasi-coherent `𝒪_X`-module of finite
  type. Then there are an `𝒪_X`-module `G` of finite presentation and an epimorphism `G ⟶ M`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `X` be a quasi-compact and quasi-separated algebraic space and `M` a quasi-coherent
`𝒪_X`-module of finite type. Then there are an `𝒪_X`-module `G` of finite presentation and an
epimorphism `G ⟶ M`. -/
theorem exists_epi_of_isFinitePresentationOnSite_of_isFiniteType
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hqc : IsQuasiCompactSpace B S hS X) (hqs : IsAbsolutelyQuasiSeparated B S hS X)
    (M : Modules.{u, u} B S hS X hX) (hM : M.IsQuasicoherentOnSite) [M.IsFiniteTypeOnSite] :
    ∃ (G : Modules.{u, u} B S hS X hX) (_ : G.IsFinitePresentationOnSite) (p : G ⟶ M), Epi p := by
  obtain ⟨G, hG, p, hp⟩ := exists_isFinitePresentation_epi_of_isFiniteTypeOnSite B S hS hX hqc M
    (isLocallyFpGenerated_of_isQuasiCompactSpace B S hS hX hqc hqs M hM)
  exact ⟨G, FpAssembly.isFinitePresentationOnSite_of_isFinitePresentation G, p, hp⟩

end AlgebraicGeometry.Space

end

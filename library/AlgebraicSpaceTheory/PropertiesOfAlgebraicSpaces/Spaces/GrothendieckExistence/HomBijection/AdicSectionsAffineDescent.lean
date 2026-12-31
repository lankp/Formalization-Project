/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GrothendieckExistence/HomBijection/AdicSectionsAffineDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# Sections are determined on affine charts

Two sections of a sheaf of types on the small étale site of an algebraic space `F` over a chart are
equal if they agree on every affine chart over it.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.C1573.eq_of_forall_isAffine`: separation along affine charts.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe w m u

namespace AlgebraicGeometry.Space.SmallEtale.C1573

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

include hF in
/-- Separation along affine charts. Two sections of a sheaf of types on the small étale site over a
chart `U` which agree on every affine chart over `U` are equal. -/
theorem eq_of_forall_isAffine {P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (topology B S hS F) P) {U : SmallEtale B S hS F}
    {x y : P.obj (op U)}
    (h : ∀ (V : SmallEtale B S hS F) (g : V ⟶ U), IsAffine (chartScheme V) →
      P.map g.op x = P.map g.op y) : x = y := by
  refine (hP _ ((isCoverDense_affineEtaleInclusion B S hS F hF).is_cover U)).isSeparatedFor.ext
    fun W f hf ↦ ?_
  obtain ⟨⟨A, lift, map, fac⟩⟩ := hf
  rw [← fac, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
    h _ map A.property]

end AlgebraicGeometry.Space.SmallEtale.C1573

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GrothendieckExistence/HomBijection/AdicSectionsAffineDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentAdicSystem
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentCompletionFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison

/-!
# Inverse limits of sections over the affine charts determine those over every chart

Let `F` be an algebraic space and let `P` be a sheaf of types on the small étale site of `F`.
The étale charts of `F` with affine source cover every chart
(`AlgebraicGeometry.Space.SmallEtale.isCoverDense_affineEtaleInclusion`), so a section of `P` is
determined by its restrictions to the affine charts over it, and a family of sections over the
affine charts over a chart `U` which agrees on every affine chart mapping to two of them glues to a
section over `U`.

Applied to the terms of two inverse systems of `𝒪_F`-modules, this shows that a morphism of
inverse systems which is bijective on the inverse limits of the sections over every affine chart is
bijective on the inverse limits of the sections over every chart: the hypothesis `h0882` of
`AlgebraicGeometry.Space.smallEtaleInternalHomAdicEquiv` need only be checked on affine charts.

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
/-- **Separation along affine charts.**  Two sections of a sheaf of types on the small étale site
over a chart `U` which agree on every affine chart over `U` are equal. -/
theorem eq_of_forall_isAffine {P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (topology B S hS F) P) {U : SmallEtale B S hS F}
    {x y : P.obj (op U)}
    (h : ∀ (V : SmallEtale B S hS F) (g : V ⟶ U), IsAffine (chartScheme V) →
      P.map g.op x = P.map g.op y) : x = y := by
  refine (hP _ ((isCoverDense_affineEtaleInclusion B S hS F hF).is_cover U)).isSeparatedFor.ext
    fun W f hf => ?_
  obtain ⟨⟨A, lift, map, fac⟩⟩ := hf
  rw [← fac, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
    h _ map A.property]

end AlgebraicGeometry.Space.SmallEtale.C1573

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/InjectiveQcoh/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.ProductIdealSheaf
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Topology.Sheaves.Flasque
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import Preliminaries.SheavesOfModules.StalkExactness
public import SchemeTheory.LocalCohomology.LowDegree
public import Mathlib.Order.KrullDimension
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjects

/-!
# Extending sections of an injective quasi-coherent module

Let `X` be a scheme and `𝒥` an injective object of the category of quasi-coherent
`𝒪_X`-modules. This file reduces the flasqueness of `𝒥` to a single statement about ideal
sheaves: if every section of `𝒥` over an open `U` is the image, under some morphism from a
quasi-coherent sheaf of ideals `𝒦 ⊆ 𝒪_X`, of a section of `𝒦` over `U` whose image in
`𝒪_X` is `1`, then `𝒥` is flasque.

The reduction is the use made of injectivity: such a `𝒦` comes with the monomorphism
`𝒦 ⟶ 𝒪_X`, injectivity extends the morphism `𝒦 ⟶ 𝒥` along it to `𝒪_X ⟶ 𝒥`, and the image
of the global unit section is a global section of `𝒥` restricting to the given one. Flasqueness
follows because a presheaf on a space whose restriction maps out of the whole space are
surjective has all its restriction maps surjective.

Also collected here is the vocabulary of the complement of the closed subscheme attached to a
quasi-coherent sheaf of ideals: over an affine open disjoint from the support the ideal is the
unit ideal, and consequently every power `I ^ n • 𝒪_X` has the section `1` over the whole
complement. That section is the `e` of the reduction above.

## Main definitions

The sheaf of ideals of the reduced induced closed subscheme structure on the complement of an
open is `AlgebraicGeometry.Scheme.IdealSheafData.complementIdeal`, which this file consumes
rather than defines.

## Main results

* `AlgebraicGeometry.ideal_eq_top_of_le_compl_support`: an affine open disjoint from the support
  of a sheaf of ideals carries the unit ideal.

## Implementation notes

The morphism out of the sheaf of ideals is extended inside the full subcategory of
quasi-coherent modules, where injectivity is a hypothesis; the inclusion of that subcategory is
faithful, so the monomorphism `𝒦 ⟶ 𝒪_X` of sheaves of modules is still a monomorphism there.
This is why the quasi-coherence of `𝒦` appears as an explicit argument rather than as an
instance.

## References

* [Stacks Project, Tag 01EA](https://stacks.math.columbia.edu/tag/01EA) is the same reduction
  for sheaves of modules on a ringed space, where the extension by zero plays the part the
  sheaf of ideals plays here.
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB) is the statement that
  supplies the hypothesis of the reduction on a Noetherian scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.IdealPower
universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### The complement of the closed subscheme attached to a sheaf of ideals -/

/-- An affine open disjoint from the support of a quasi-coherent sheaf of ideals carries the
unit ideal: the zero locus of its ideal of sections there is empty. -/
public lemma ideal_eq_top_of_le_compl_support (I : X.IdealSheafData) (V : X.affineOpens)
    (hV : (V : Set X) ⊆ ((I.support : Set X))ᶜ) : I.ideal V = ⊤ := by
  refine PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp (Set.eq_empty_of_forall_notMem fun p hp => ?_)
  have himg : V.2.fromSpec p ∈
      X.zeroLocus ((I.ideal V : Ideal Γ(X, V)) : Set Γ(X, V)) ∩ (V : Set X) :=
    (V.2.fromSpec_image_zeroLocus _) ▸ ⟨p, hp, rfl⟩
  have hsupp : V.2.fromSpec p ∈ (I.support : Set X) ∩ (V : Set X) :=
    (I.coe_support_inter V) ▸ himg
  exact hV hsupp.2 hsupp.1

/-- The support of `Scheme.IdealSheafData.complementIdeal U` is the closed complement of `U`. -/
@[simp]
public lemma coe_support_openComplementIdeal (U : X.Opens) :
    (((Scheme.IdealSheafData.complementIdeal U).support : Closeds X) : Set X) = ((U : Set X))ᶜ :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal _

end AlgebraicGeometry

end

end

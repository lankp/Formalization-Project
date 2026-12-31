/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentFrom/AffineLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# Pseudo-coherence of complexes on an affine scheme

A complex of `𝒪_X`-modules is `m`-pseudo-coherent if and only if its image in the derived category
is, for any choice of the derived category. So a complex of `A`-modules is `m`-pseudo-coherent if
and only if the associated complex on `Spec A` is, without reference to a derived category of
sheaves.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_Q_obj_iff`
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_tilde_iff`

## References

* [Stacks Project, Tag 08CC](https://stacks.math.columbia.edu/tag/08CC)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
-/

-- The locally small derived categories of sheaves of modules.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe u d

/-! ### Pseudo-coherence of an object presented by a complex -/

/-- A complex is `m`-pseudo-coherent if its image in the derived category is. -/
public theorem isPseudoCoherentComplexFrom_of_Q_obj {X : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (OXMod.{u, u} X)] {K : CochainComplex (OXMod.{u, u} X) ℤ} {m : ℤ}
    (h : IsPseudoCoherentFrom (DerivedCategory.Q.obj K) m) : IsPseudoCoherentComplexFrom K m :=
  isPseudoCoherentComplexFrom_of_iso _ m h K (Iso.refl _)

/-- The image of a complex in the derived category is `m`-pseudo-coherent if and only if the complex
is. -/
public theorem isPseudoCoherentFrom_Q_obj_iff {X : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (OXMod.{u, u} X)] (K : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj K) m ↔ IsPseudoCoherentComplexFrom K m :=
  ⟨isPseudoCoherentComplexFrom_of_Q_obj, fun h ↦ ⟨K, h, ⟨Iso.refl _⟩⟩⟩

/-! ### Complexes on an affine scheme -/

section Complexes

attribute [local instance 2000] _root_.HasDerivedCategory.standard

/-- A complex of `A`-modules is `m`-pseudo-coherent if and only if the associated complex on
`Spec A` is an `m`-pseudo-coherent complex. -/
public theorem isPseudoCoherentComplexFrom_tilde_iff {A : Type u} [CommRing A]
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (m : ℤ) :
    IsPseudoCoherentComplexFrom (X := (Spec (CommRingCat.of A)).toRingedSpace)
        (((tilde.functor (CommRingCat.of A) :
          ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace
          ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj M) m :=
  (isPseudoCoherentFrom_Q_obj_iff (X := (Spec (CommRingCat.of A)).toRingedSpace) _
    m).symm.trans (isPseudoCoherentFrom_tilde_iff M m)

end Complexes

end AlgebraicGeometry.RingedSpace

end

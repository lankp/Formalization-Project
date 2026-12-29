/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageAlgebraChartIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import Preliminaries.SetTheory.Affine
public import Preliminaries.SetTheory.OpenCover
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Sites.Limits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# Identifying a direct-image algebra with an algebra sheaf, one chart at a time

Let `X` be an algebraic space, `𝒜` a sheaf of `𝒪_X`-algebras and `Y` an algebraic space over `X`
with representable structure morphism. A morphism `φ : Y.hom_* 𝒪_Y ⟶ 𝒜` of algebra sheaves is an
isomorphism as soon as it is invertible on the sections over every étale scheme chart of `X`. For
a quasi-coherent `𝒜` and an étale scheme chart `V` of `X`, the global functions on the relative
spectrum of `𝒜|_V` are `𝒜(V)`.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.isIso_of_isIso_right`,
  `AlgebraicGeometry.Space.AlgebraSheaf.isIso_of_bijective_right_app` and
  `AlgebraicGeometry.Space.AlgebraSheaf.isIso_of_isIso_right_app`: a morphism of algebra sheaves
  is an isomorphism as soon as its underlying morphism of sheaves of rings is, and so as soon as
  it is invertible on the sections over every étale chart.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Recognising an isomorphism of algebra sheaves -/

namespace AlgebraSheaf

section Recognition

variable {B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- **A morphism of algebra sheaves is an isomorphism as soon as its underlying morphism of
sheaves of rings is one**: the forgetful functor `AlgebraicGeometry.Space.AlgebraSheaf.forget` to
the sheaves of rings reflects isomorphisms. -/
theorem isIso_of_isIso_right {A C : AlgebraSheaf.{u, m} B S hS F hF} (φ : A ⟶ C)
    (h : IsIso φ.right) : IsIso φ := by
  refine ⟨⟨⟨inv φ.right, fun U r => ?_⟩, ?_, ?_⟩⟩
  · have hid := congrArg (fun ψ : A.right ⟶ A.right => ψ.hom.app U)
      (IsIso.hom_inv_id φ.right)
    rw [← φ.comm U r]
    exact ConcreteCategory.congr_hom hid (A.algebraMap U r)
  · exact Hom.ext (IsIso.hom_inv_id φ.right)
  · exact Hom.ext (IsIso.inv_hom_id φ.right)

/-- **A morphism of algebra sheaves which is bijective on the sections over every chart is an
isomorphism.** The converse is `AlgebraicGeometry.Space.AlgebraSheaf.bijective_iso_right_app`. -/
theorem isIso_of_bijective_right_app {A C : AlgebraSheaf.{u, m} B S hS F hF} (φ : A ⟶ C)
    (h : ∀ U : (SmallEtale B S hS F)ᵒᵖ, Function.Bijective (φ.right.hom.app U).hom) :
    IsIso φ := by
  refine isIso_of_isIso_right φ ?_
  have : IsIso ((sheafToPresheaf (SmallEtale.topology B S hS F) CommRingCat.{m}).map φ.right) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun U => (ConcreteCategory.isIso_iff_bijective _).2 (h U)
  exact isIso_of_reflects_iso _ (sheafToPresheaf (SmallEtale.topology B S hS F) CommRingCat.{m})

end Recognition

end AlgebraSheaf

end AlgebraicGeometry.Space

end

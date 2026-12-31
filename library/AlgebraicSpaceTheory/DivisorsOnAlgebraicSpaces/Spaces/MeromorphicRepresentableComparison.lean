/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MeromorphicRepresentableComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.ExtendScalarsComp
public import SchemeTheory.Divisors.NoEmbeddedPoints

/-!
# An isomorphism from a scheme to a presheaf is an étale chart

## Main results

* `AlgebraicGeometry.Space.isEtaleChart_of_isIso`: an isomorphism from the presheaf of a scheme over
  `S` to a presheaf is an étale chart of the presheaf.

## References

* [Stacks Project, Tag 0EN7](https://stacks.math.columbia.edu/tag/0EN7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS)

/-- An isomorphism from the presheaf of a scheme over `S` to a presheaf is an étale chart of it. -/
theorem isEtaleChart_of_isIso {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : yoneda.obj T ⟶ F)
    [IsIso f] : IsEtaleChart B S hS F (CostructuredArrow.mk f) := by
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda f, ?_⟩
  intro a b g fst snd h
  have h' : IsPullback (g ≫ CategoryTheory.inv f) (𝟙 (yoneda.obj a)) f g :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  have _ : IsIso (yoneda.map snd) := by
    have h2 : IsIso ((h.isoIsPullback _ _ h').hom ≫ 𝟙 (yoneda.obj a)) := inferInstance
    rwa [h.isoIsPullback_hom_snd _ _ h'] at h2
  have _ : IsIso snd := isIso_of_reflects_iso snd yoneda
  have _ : IsIso ((BigFppfOver.toScheme B S hS).map snd) := inferInstance
  change Etale ((BigFppfOver.toScheme B S hS).map snd)
  infer_instance

end AlgebraicGeometry.Space

end

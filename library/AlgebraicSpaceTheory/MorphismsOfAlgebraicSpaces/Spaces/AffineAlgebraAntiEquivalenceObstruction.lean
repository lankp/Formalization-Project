/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineAlgebraAntiEquivalenceObstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SetTheory.FlatSurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianRelations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraChartSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineDirectImageAlgebraQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageChartProjectionExt
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageChartProjectionRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDirectImageChartEqualizer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction

/-!
# A size obstruction to the affine-algebra anti-equivalence

`AlgebraicGeometry.Space.AffineAlgebraAntiEquivalence` is, for a big fppf site `B` and a base
scheme `S` contained in it, an anti-equivalence between the algebraic spaces affine over `X` and
the quasi-coherent sheaves of commutative `𝒪_X`-algebras, for every algebraic space `X` of the
site at once (Stacks 081V). The two sides are bounded differently. For any `Y` over `X` the
sections of `f_* 𝒪_Y` over an étale chart of `X` are fewer than `B.cutoff`, while
`AlgebraicGeometry.Space.AlgebraSheaf.IsQuasicoherent` imposes no cardinality bound. So a single
quasi-coherent algebra with at least `B.cutoff` sections over an étale chart rules out every such
anti-equivalence.

## Main results

* `AlgebraicGeometry.Space.mk_sections_lt_cutoff`: the regular functions on an open of a scheme
  contained in `B` are fewer than `B.cutoff`.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_free` and
  `AlgebraicGeometry.Space.le_mk_sections_free`: the free module of any rank is quasi-coherent,
  and over an affine chart carrying a nonzero ring of functions its sections number at least
  its rank.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The regular functions on any open of a scheme contained in a big fppf site are fewer than
the cutoff. -/
theorem mk_sections_lt_cutoff {T : Scheme.{u}} (hT : B.Contains T) (U : T.Opens) :
    #Γ(T, U) < B.cutoff :=
  (Scheme.mk_sections_le_two_pow_size T U).trans_lt (B.cutoff_isStrongPrelimit hT)

/-! ### The target side is unbounded already at the level of modules -/

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- A free module on the small étale site of an algebraic space is quasi-coherent. -/
theorem isQuasicoherentOnSite_free (I : Type u) :
    (SheafOfModules.free
      (R :=
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)
        ) I).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (isCartesianOnAffineCharts_free (B := B) (S := S) (hS := hS) (F := F) (hF := hF) I)

end AlgebraicGeometry.Space

end

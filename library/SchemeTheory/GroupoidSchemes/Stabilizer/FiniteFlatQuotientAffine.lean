/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/FiniteFlatQuotientAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Groupoids.Stabilizer.AffineQuotient.FppfSheafPoints
public import SchemeTheory.GroupoidSchemes.Stabilizer.AffineQuotient.LocalInvariants
public import SchemeTheory.GroupoidSchemes.Stabilizer.AffineQuotient.FppfQuotient
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpenRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionEquivalenceRelation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientRepresents
public import Preliminaries.SetTheory.Affine
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The finite flat quotient of an affine groupoid, and of a restriction to an invariant affine

Let `(U, R, s, t, c)` be a groupoid scheme over `S` with `U` and `R` affine, with `s` and `t`
finite locally free, and with `(t, s)` an equivalence relation. The invariant spectrum, with its
canonical projection, is a finite flat quotient in the sense of
`DCAG.Groupoids.FiniteFlatQuotient`. The same holds for the restriction of such a groupoid to
an invariant open with affine source, and the quotient can be chosen of size at most that of the
open.

## Main definitions

* `AlgebraicGeometry.affineFiniteFlatQuotient` is the finite flat quotient of a groupoid
  scheme with affine object and arrow schemes, built from the invariant spectrum.

## Main results

* `AlgebraicGeometry.size_quotientOver_le` and `AlgebraicGeometry.contains_quotientOver`: the
  affine quotient has size at most that of the object scheme, so it belongs to a big fppf site
  whenever the object scheme does.

## References

* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 000P](https://stacks.math.columbia.edu/tag/000P)
* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
* [Stacks Project, Tag 02WU](https://stacks.math.columbia.edu/tag/02WU)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids DCAG.Morphisms AlgebraicGeometry.GroupoidScheme

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The finite flat quotient of an affine groupoid scheme: for a groupoid scheme over `S` with
affine object and arrow schemes, finite locally free source and target maps and an equivalence
relation for its pre-relation, the invariant spectrum, with its canonical projection, as a
finite flat quotient in the sense of `DCAG.Groupoids.FiniteFlatQuotient`. -/
@[sga "3 V 4.1" "special case"]
def affineFiniteFlatQuotient {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] : FiniteFlatQuotient G where
  space := quotientOver G
  quotientMap := quotientProjection G
  finiteLocallyFree := objectsToInvariantSpectrum_isFiniteLocallyFree G
  surjective := by
    change Surjective (objectsToInvariantSpectrum G)
    exact (surjective_iff _).2 (surjective_objectsToInvariantSpectrum G)
  kernelPair :=
    (isPullback_objectsToInvariantSpectrum G).of_map (Over.forget S)
      (Over.OverMorphism.ext (isPullback_objectsToInvariantSpectrum G).w)
  represents := by
    intro B hS _hU _hR _hM
    have _ : HasSheafify (BigFppfOver.topology B S hS) (Type u) :=
      BigFppfOver.hasSheafify_type B S hS
    obtain ⟨hM, q, hq, hfac⟩ := quotientSheaf_isRepresented G B hS
    exact exists_iso_sheafifyUlift_quotientPresheaf _ _ _ _ hM q hq hfac

/-- The size of the affine quotient `AlgebraicGeometry.quotientOver G` is at most the size of
the object scheme. -/
theorem size_quotientOver_le {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] :
    (quotientOver G).left.size ≤ G.objects.left.size := by
  rw [show (quotientOver G).left = Spec (.of (invariantRing G)) from rfl,
    Scheme.size_of_isAffine, Scheme.size_of_isAffine G.objects.left]
  refine max_le_max le_rfl ?_
  calc Cardinal.mk Γ(Spec (.of (invariantRing G)), ⊤) = Cardinal.mk (invariantRing G) :=
        Cardinal.mk_congr
          ((Scheme.ΓSpecIso (.of (invariantRing G))).commRingCatIsoToRingEquiv).toEquiv
    _ ≤ Cardinal.mk Γ(G.objects.left, ⊤) := Cardinal.mk_le_of_injective Subtype.val_injective

/-- If the object scheme belongs to a big fppf site, so does the affine quotient. -/
theorem contains_quotientOver {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] (B : BigFppfSite.{u})
    (hU : B.Contains G.objects.left) : B.Contains (quotientOver G).left :=
  lt_of_le_of_lt (size_quotientOver_le G) hU

end AlgebraicGeometry

end

end

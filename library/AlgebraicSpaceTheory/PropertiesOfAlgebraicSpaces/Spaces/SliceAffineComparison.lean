/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SliceAffineComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import Preliminaries.ModulesOnSites.LocallyBijective
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# A comparison morphism bijective over affine charts suffices for essential surjectivity

Let `F` be an algebraic space over a scheme `S` contained in a big fppf site `B` and let `X` be
an étale chart of `F`.  Two kinds of sheaves of modules live on the slice of the small étale
site of `F` at `X`: the restriction `G|_X` of an `𝒪_F`-module
(`AlgebraicGeometry.Space.SmallEtale.sliceModule`) and the module `Mᵃ` of Tag 03DU of a
quasi-coherent module `M` on the scheme underlying `X`
(`AlgebraicGeometry.Space.SmallEtale.sliceAssociatedModule`).  The essential-surjectivity
hypothesis `hEss` of
`AlgebraicGeometry.Space.SmallEtale.isCartesianOnAffineCharts_of_essSurj` asks for an
*isomorphism* `G|_Y ≅ Mᵃ` on the slice at every affine chart `Y`.

This file replaces that demand by a strictly more tractable one: **a morphism `Mᵃ ⟶ G|_Y` whose
map on sections is bijective over the affine charts over `Y` only.**  Nothing has to be checked
over a non-affine chart, and no inverse has to be produced.  The two demands are *equivalent*
— `AlgebraicGeometry.Space.SmallEtale.exists_bijective_comparison_of_exists_iso` derives the
second from the first — so this is a change of the work owed and not a weakening of the
hypothesis.

The mechanism is that the affine étale charts are a dense subsite of the small étale site
(Stacks 04JS, `AlgebraicGeometry.Space.AffineEtale.inclusion_isSpecialCocontinuous`): every
chart is covered by affine charts, so bijectivity over affine charts is local bijectivity, and a
locally bijective morphism of sheaves of modules is an isomorphism
(`DCAG.SheafOfModules.isIso_of_isLocallyBijective`).

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isCoverDense_affineEtaleInclusion` and
  `AlgebraicGeometry.Space.SmallEtale.coverByImage_affineEtale_mem_over`: the sieve of chart
  morphisms factoring through an affine chart is a covering sieve, also after localizing at a
  chart.

## Implementation notes

The covering sieve used throughout is `CategoryTheory.Sieve.coverByImage` of the inclusion of
the affine étale charts, transported to the slice by
`CategoryTheory.GrothendieckTopology.overEquiv_symm_mem_over`; membership in the transported
sieve is membership of the underlying chart morphism by `CategoryTheory.Sieve.overEquiv_symm_iff`,
which holds by `rfl`.  Given a chart morphism `g` in that sieve, with factorisation
`lift ≫ map = g` through an affine chart `A`, the object `CategoryTheory.Over.mk (map ≫ Z.hom)`
of the slice has `A` as its underlying chart — so the hypothesis applies to it — and `g` factors
through it *in the slice*.  Since `CategoryTheory.Presheaf.imageSieve` and
`CategoryTheory.Presheaf.equalizerSieve` are sieves, it is enough to treat that one factor.

Two spellings of the same map have to be kept apart.  The hypotheses are stated with
`CategoryTheory.ModuleCat.Hom.hom` of `φ.val.app`, which is the spelling a consumer computing
with sections has, whereas `CategoryTheory.Presheaf.IsLocallySurjective` is about the morphism of
presheaves of abelian groups underlying `φ.val`.  The two are definitionally equal but not
syntactically equal, so the naturality step in
`AlgebraicGeometry.Space.SmallEtale.isLocallyInjective_of_injective_app_of_isAffine` is taken in
term mode: a `rw` with `CategoryTheory.NatTrans.naturality_apply` fails there with "the target
expression is not type-correct under the `implicit` transparency level" on a goal that displays
the pattern.

The module universe of the first five results is free; only the last three mention
`AlgebraicGeometry.Space.SmallEtale.sliceAssociatedModule`, whose sections are global sections of
a pullback of a module on a scheme and therefore lie in `Type u` by construction.

No `@[stacks]` attribute is claimed.  Descent, Proposition 03DX(2) is an equivalence of
categories and neither half of it is proved here: the comparison morphism is a hypothesis, and
Stacks constructs it from Tags 03DV and 0GN7, which this tree has for a **scheme** and not for
an algebraic space: 03DV is
`StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.BaseOpenCoverQuasicoherence` together
with the two small-site modules next to it, and 0GN7 is tagged at the big and small étale sites,
all of them over `S : Scheme`.  The object here is a slice of the small étale site of an
algebraic space, so neither applies.  Stacks 04JS
is already tagged at its own statement.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

@[expose] public section

open CategoryTheory Opposite

universe m u

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (X : SmallEtale B S hS F)

/-! ### Affine charts cover, also in the slice -/

include hF in
/-- **The affine étale charts are cover dense in the small étale site.**  This is the dense
subsite half of Stacks 04JS, `AlgebraicGeometry.Space.AffineEtale.inclusion_isSpecialCocontinuous`,
extracted in the form `CategoryTheory.Functor.IsCoverDense` consumed below. -/
theorem isCoverDense_affineEtaleInclusion :
    (AffineEtale.inclusion B S hS F).IsCoverDense (topology B S hS F) :=
  (AffineEtale.inclusion_isSpecialCocontinuous B S hS F hF).2.isCoverDense'

end AlgebraicGeometry.Space.SmallEtale

end

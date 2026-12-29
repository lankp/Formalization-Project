/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/RelativeLocalCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.MonomorphicFieldRepresentative
public import SchemeTheory.Schemes.Immersion.Monomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleFieldAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresComposition
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresOpenCover
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RepresentablePermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableConditions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoproductClopenSubspaces
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae

/-!
# Zariski-local criteria for the relative conditions of Stacks 03KZ

Stacks 03L3 says that each of the conditions property `(β)`, decent, reasonable and very
reasonable on a *morphism* `f : X ⟶ Y` of algebraic spaces over `S` — the relative conditions
of Stacks 03KZ — can be tested on the base changes of `f` along morphisms from *affine*
objects of the site, or on a Zariski covering of `Y`, and (for the first three) after one
surjective étale chart of `Y` by a scheme.

The criteria hold for any absolute condition `P` on algebraic spaces which passes to the source
of a representable morphism (Stacks 03KF) and is Zariski local (Stacks 03KE); condition (5)
holds when moreover `P` descends along surjective quasi-compact étale morphisms (Stacks 03L2).
The entries of each `List.TFAE` follow the numbering of the source. The restriction of `f` to a
member `Yᵢ` of a Zariski covering of the target is the first projection of `Yᵢ ×_Y X`, and the
base change of `f` along `g : h_Z ⟶ Y` is `pullback.fst g f`.

## Main definitions

* `AlgebraicGeometry.Space.openSubobject`: an open subscheme of the scheme underlying an
  object of the big fppf category over `S`, regarded as an object of that category.

## References

* [Stacks Project, Tag 02YY](https://stacks.math.columbia.edu/tag/02YY)
* [Stacks Project, Tag 03KE](https://stacks.math.columbia.edu/tag/03KE)
* [Stacks Project, Tag 03KF](https://stacks.math.columbia.edu/tag/03KF)
* [Stacks Project, Tag 03KZ](https://stacks.math.columbia.edu/tag/03KZ)
* [Stacks Project, Tag 03L2](https://stacks.math.columbia.edu/tag/03L2)
* [Stacks Project, Tag 03L3](https://stacks.math.columbia.edu/tag/03L3)
* [Stacks Project, Tag 0ABT](https://stacks.math.columbia.edu/tag/0ABT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` of presheaves on the big fppf site over `S`
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance hasPullbacks_presheaf_relativeLocalCriteria :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

local instance (priority := high) hasPullback_presheaf_relativeLocalCriteria
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf_relativeLocalCriteria B S hS).has_limit _

/-! ### Open subschemes of an object of the site -/

/-- An open subscheme of the scheme underlying an object `T` of the big fppf category over
`S`, presented as an open immersion `j` of schemes, regarded as an object of that category. -/
noncomputable def openSubobject (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) : BigFppfOver B S hS :=
  Over.mk (B.inclusion.preimage
    (show B.inclusion.obj
        (B.obj (@Scheme.size_lt_of_isOpenImmersion _ _ _ j hj T.left.property)) ⟶
      B.inclusion.obj T.left from j) ≫ T.hom)

/-- The inclusion of `AlgebraicGeometry.Space.openSubobject` into the ambient object of the
site. -/
noncomputable def openSubobjectHom (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) : openSubobject B S hS T j hj ⟶ T :=
  Over.homMk (B.inclusion.preimage
    (show B.inclusion.obj
        (B.obj (@Scheme.size_lt_of_isOpenImmersion _ _ _ j hj T.left.property)) ⟶
      B.inclusion.obj T.left from j))

/-- The scheme underlying `AlgebraicGeometry.Space.openSubobject` is the given open
subscheme. -/
theorem toScheme_obj_openSubobject (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) :
    (BigFppfOver.toScheme B S hS).obj (openSubobject B S hS T j hj) = A := rfl

/-- The morphism of schemes underlying `AlgebraicGeometry.Space.openSubobjectHom` is the
given open immersion. -/
theorem toScheme_map_openSubobjectHom (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) :
    (BigFppfOver.toScheme B S hS).map (openSubobjectHom B S hS T j hj) = j :=
  B.inclusion.map_preimage _

/-- A morphism of the big fppf category over `S` whose underlying morphism of schemes is an
open immersion represents an open immersion of algebraic spaces in the sense of
Stacks 02YU. -/
theorem isOpenImmersion_yoneda_map {A D : BigFppfOver B S hS} (j : A ⟶ D)
    (hj : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    IsOpenImmersion B S hS (yoneda.map j) :=
  have := inverseImage_isStableUnderBaseChange B S hS
    (P := @AlgebraicGeometry.IsOpenImmersion.{u}) inferInstance
  MorphismProperty.relative_map (F := yoneda) hj

/-- The inclusion of an open subscheme of the scheme of a site object is an open immersion of
algebraic spaces. -/
theorem isOpenImmersion_yoneda_map_openSubobjectHom (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) :
    IsOpenImmersion B S hS (yoneda.map (openSubobjectHom B S hS T j hj)) :=
  isOpenImmersion_yoneda_map B S hS _
    (by rw [toScheme_map_openSubobjectHom]; exact hj)

end AlgebraicGeometry.Space

/-! ### Remark 68.17.10

Stacks 03L4 states no proposition of its own. Its one mathematical sentence, that a morphism
has property `(β)`, is decent, reasonable or very reasonable when, "(very) loosely speaking",
the fibres of the morphism do, is made precise by Stacks 03L3, whose four cases are the
theorems above. -/

end

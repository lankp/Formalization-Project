/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.SingleModule

/-!
# The direct image along a closed immersion

Let `i : W ⟶ X` be a closed immersion of algebraic spaces.  It identifies `|W|` with a closed subset
of `|X|`, the direct image of modules along `i` is exact and equal to the derived one, and the
derived direct image maps the coherent modules supported in a closed subset `S` of `|W|` into
$D^b_{coh,S}(X)$.

## Main results

* `DCAG.AlgebraicSpace.isClosedEmbedding_ptsMap_of_isClosedImmersion`: `|i|` is a closed
  embedding.
* `DCAG.AlgebraicSpace.nonempty_singleFunctor_comp_push_iso_of_isClosedImmersion`:
  `Ri_* F = i_* F`.
* `DCAG.AlgebraicSpace.shortExact_modulePushforward_of_isClosedImmersion`: `i_*` is exact.
* `DCAG.AlgebraicSpace.dbCohSupported_push_single_of_isClosedImmersion`: `Ri_* F` lies in
  $D^b_{coh,S}(X)$ for a coherent module `F` supported in `S`.

## References

* [Lan26m], Notation 3.9 (`not:triangulated-closed-immersion`)
* [Stacks Project, Tag 073H](https://stacks.math.columbia.edu/tag/073H)

## Tags

closed immersion, direct image, support
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W X : AlgebraicSpaces B S hS}
  (i : W ⟶ X) (hi : IsClosedImmersion B S hS i.hom)

include hi in
/-- **Notation 3.9** (`not:triangulated-closed-immersion`), the points: a closed immersion
`i : W ⟶ X` of algebraic spaces identifies `|W|` with a closed subset of `|X|`.

Source statement: "The space $|W|$ is identified with the closed subset $|i|(|W|)$ of $|X|$." -/
@[paper Lan26m "not:triangulated-closed-immersion" "(points)"]
theorem isClosedEmbedding_ptsMap_of_isClosedImmersion : Topology.IsClosedEmbedding (ptsMap i) :=
  isClosedEmbedding_pointsMap_of_isClosedImmersion B S hS X.2 hi

include hi in
/-- **Notation 3.9** (`not:triangulated-closed-immersion`), the derived direct image: for a closed
immersion `i : W ⟶ X` of algebraic spaces and an `𝒪_W`-module `F`, the complex `Ri_* F` is the
module `i_* F` in degree `0`, naturally in `F`.

Source statement: "For every quasi-coherent $\mathcal{O}_W$-module $\mathcal{F}$, we have
$\mathbf{R}i_\ast\mathcal{F} = i_\ast\mathcal{F}$ [Tag 073H]."  The statement implies the printed
one: `F` is any module. -/
@[paper Lan26m "not:triangulated-closed-immersion" "(derived direct image)"]
theorem nonempty_singleFunctor_comp_push_iso_of_isClosedImmersion :
    Nonempty (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS W.1 W.2) 0 ⋙ push i ≅
      modulePushforward B S hS i ⋙ DerivedCategory.singleFunctor _ 0) :=
  ⟨Examples.Elliptic.singlePushIso i hi⟩

include hi in
/-- **Notation 3.9** (`not:triangulated-closed-immersion`), exactness: the direct image of modules
along a closed immersion `i : W ⟶ X` of algebraic spaces maps short exact sequences to short exact
sequences (AxiomMath's
`AlgebraicGeometry.Space.shortExact_map_modulePushforward_of_isClosedImmersion`).

Source statement: "Hence, $i_\ast$ is exact on quasi-coherent modules."  The statement implies the
printed one: the modules are arbitrary. -/
@[paper Lan26m "not:triangulated-closed-immersion" "(exact)"]
theorem shortExact_modulePushforward_of_isClosedImmersion
    {E : ShortComplex (Space.Modules.{u, u} B S hS W.1 W.2)} (hE : E.ShortExact) :
    (E.map (modulePushforward B S hS i)).ShortExact :=
  shortExact_map_modulePushforward_of_isClosedImmersion B S hS i hi E hE

/-- **Notation 3.9** (`not:triangulated-closed-immersion`), the supports: for a closed immersion
`i : W ⟶ X` into a Noetherian algebraic space and a closed subset `T` of `|W|`, the functor `Ri_*`
maps the coherent `𝒪_W`-modules supported in `T` into $D^b_{coh,|i|(T)}(X)$.

Source statement: "By Lemma 2.9 (1), $\mathbf{R}i_\ast$ maps coherent $\mathcal{O}_W$-modules
supported in a closed subset $S \subseteq |W|$ into $D^b_{\operatorname{coh},S}(X)$." -/
@[paper Lan26m "not:triangulated-closed-immersion" "(support)"]
theorem dbCohSupported_push_single_of_isClosedImmersion (hX : IsNoetherianSpace X)
    (hi : IsClosedImmersion B S hS i.hom) {T : Set (Pts W)} (hT : IsClosed T)
    {F : Space.Modules.{u, u} B S hS W.1 W.2} (hF : coh W F) (h : supportedModules B S hS W T F) :
    DbCohSupported X (ptsMap i '' T) ((push i).obj ((DerivedCategory.singleFunctor _ 0).obj F)) :=
  have hp : IsProperHom i := isProper_of_isClosedImmersion B S hS W.2 X.2 i.hom hi
  BaseChange.dbCohSupported_push_of_isProper i hX hp hT
    (DirectImageLocalization.dbCohSupported_singleAt
      (AlgebraicGeometry.Space.isNoetherian_of_isProper W.2 X.2 hX i.hom hp)
      0 hF h)

end DCAG.AlgebraicSpace

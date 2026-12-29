/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricStalkCohomologyMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapConstruction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkStructureMap
public import Preliminaries.SitesAndSheaves.Point.ModuleStalkDerived
public import Preliminaries.Tags.StacksAttribute

/-!
# The pointwise base-change map on geometric stalkwise cohomology of algebraic spaces

Let

```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```

be a commutative square of algebraic spaces over a scheme `S` contained in a big fppf site `B`,
let `K` be an object of `D(𝒪_X)`, let `K'` be an object of `D(𝒪_{X'})` and let
`φ : L(g')^*K ⟶ K'`.  For a geometric point `x̄'` of `X'` with images `x̄ = g'(x̄')`,
`ȳ' = f'(x̄')` and `ȳ = f(x̄) = g(ȳ')`, Equation 0DKF is the map

`H^i(K_x̄ ⊗ᴸ_{𝒪_{Y,ȳ}} 𝒪_{Y',ȳ'}) ⊗_{(𝒪_{X,x̄} ⊗_{𝒪_{Y,ȳ}} 𝒪_{Y',ȳ'})} 𝒪_{X',x̄'} ⟶ H^i(K'_x̄')`

of `𝒪_{X',x̄'}`-modules.  This file constructs it.  No cartesianness, Tor independence,
quasi-coherence or finiteness is required; the square need only commute, exactly as in the
scheme-level Equation 0DJ7 of
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/StalkCohomologyMap.lean`.

## Main definitions

* `AlgebraicGeometry.Space.geometricDerivedStalk` is the derived geometric stalk
  `D(𝒪_X) ⥤ D(𝒪_{X,x̄})` at a geometric point.
* `AlgebraicGeometry.Space.geometricBaseStalkMap` is the map `𝒪_{Y,ȳ} ⟶ 𝒪_{Y',ȳ'}` of the
  square, the stalk map of `g` transported along the agreement of the two images of `x̄'` in
  `Y`.

## Implementation notes

*The shape.*  The map is a morphism in `ModuleCat 𝒪_{X',x̄'}`, one for each `x̄'` and each `i`.
That is what its consumers need: Stacks 0DKG and 0DKH use Equation 0DKF only through the
condition *"for any `x̄'` and `i` the map (0DKF) is an isomorphism"*, so `IsIso` has to apply to
it.  A bundled isomorphism candidate would beg their question, and a natural transformation
would be the wrong object: naturality holds in `K'`, whereas `x̄'` and `i` vary pointwise and
not along any functor.

*The geometric stalks.*  The four rings are `AlgebraicGeometry.Space.geometricStalkRing`, the
fibre of the structure sheaf at the point of the small étale site attached to the geometric
point by Stacks 04K0.  These are objects of `CommRingCat.{u}`, in the same universe as the
modules, which is what lets the ring-level construction apply; the étale local ring of
Stacks 04KG is the same ring one universe up, and
`AlgebraicGeometry.Space.pointStalkRingEquiv` is the comparison.  The derived geometric stalk
is `DCAG.derivedModuleFiber`, whose module universe is independent of the two universes of
the site — the small étale site has its objects in `Type (u + 1)` and its structure sheaf's
sections in `Type u`.

*The ring maps.*  The four maps of geometric stalks are
`AlgebraicGeometry.Space.stalkStructureMap`, the fibres of the inverse-image structure maps of
the morphisms of small étale ringed topoi of Stacks 03G8.  `stalkStructureMap_square` proves
that they commute, by transporting them to the étale local rings with
`AlgebraicGeometry.Space.stalkStructureMapAsEtaleLocalRingMap_eq` and applying the composition
law `AlgebraicGeometry.Space.etaleLocalRingMap_comp` of Stacks 04NG on each way round.  The
two images of `x̄'` in `Y` are equal rather than identical, so the leg along `g` carries a
transport; this is the analogue of the use of `TopCat.Presheaf.stalkCongr` in the scheme-level
file.

*What is constructed and what is assumed.*  The map is **constructed**, not chosen: its body is
`RingTheory.TorIndependence.ringBaseChangeCohomologyMap`, the image under the
extension/restriction-of-scalars adjunction of an `𝒪_{X,x̄} ⊗_{𝒪_{Y,ȳ}} 𝒪_{Y',ȳ'}`-linear
comparison.  Two premises are carried in the signature.

The first is the instance argument
`Functor.HasLeftDerivedFunctor`, carried exactly as
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullback` carries it: `L(g')^*` of Stacks 06YY
exists once `g'^*` has a resolving datum, and the resolving half at the K-flat class is
Stacks 06YS, which this tree states only for a site which is
`CategoryTheory.SmallCategory`.  The small étale site is only *essentially* small, and the pin
is mathematics and not convenience — 077J's ladder is indexed by sections over the site's
objects, which on the small étale site live one universe above the modules, so the direct sum
indexing it does not exist in `SheafOfModules.{u}`.  See the implementation notes of
`StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/StalkCriterionPartOne.lean` and of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/DerivedModulePushforward.lean`,
which record the same
pin.

The second is the morphism `ps`, the derived pullback-stalk comparison
`K_x̄ ⊗ᴸ_{𝒪_{X,x̄}} 𝒪_{X',x̄'} ⟶ (L(g')^*K)_x̄'`.  The source states this as an equality,
`(L(g')^*K)_x̄' = K_x̄ ⊗ᴸ_{𝒪_{X,x̄}} 𝒪_{X',x̄'}`, and for *schemes* it is
`AlgebraicGeometry.derivedPullbackStalkIso`; for algebraic spaces nothing in this tree
constructs it at any universe, so it is a hypothesis here and the construction is complete
relative to it.  It is the only piece of Equation 0DKF's input that is assumed: everything
downstream of it — the module structure on the source, the Stacks 065Z comparison, the
adjunction — is built.

## References

* [Stacks Project, Tag 0DKF](https://stacks.math.columbia.edu/tag/0DKF)
* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingTheory.TorIndependence
open scoped TensorProduct
open scoped ChangeOfRings

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The derived geometric stalk -/

/-- **The derived geometric stalk of an algebraic space.** The functor
`D(𝒪_X) ⥤ D(𝒪_{X,x̄})` induced by the exact stalk functor at the point of the small étale site
of Stacks 04K0 attached to a geometric point `x̄`.  It sends an object `K` of `D(𝒪_X)` to the
object the source writes `K_x̄`. -/
abbrev geometricDerivedStalk {X : AlgebraicSpaces B S hS} (x : GeometricPoint B S hS X.1) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
      DerivedCategory (ModuleCat.{u} (geometricStalkRing B S hS x)) :=
  DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedTopos B S hS X).O

end AlgebraicGeometry.Space

end

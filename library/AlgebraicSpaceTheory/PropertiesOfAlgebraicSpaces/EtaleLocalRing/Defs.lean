/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.DirectImageStalkStrictHenselization

/-!
# The étale local ring: definitions

AxiomMath's `AlgebraicGeometry.Space.strictHenselizationSpaceHom` is the canonical morphism from the
spectrum of the étale local ring `𝒪_{X,x}` of an algebraic space `X` at a geometric point `x` to
`X`. This file names the ring whose spectrum is the source of this morphism, and makes the étale
local ring a local ring for the instance search. It also says when a homomorphism from the local
ring of an étale chart to the étale local ring is the canonical one.

## Main definitions

* `DCAG.AlgebraicSpace.strictHenselizationRing`: the ring `𝒪_{X,x}` in the universe of the
  schemes.
* `DCAG.AlgebraicSpace.etaleNeighborhood`: the étale neighborhood of a geometric point given
  by an étale chart and a lift of the point.
* `DCAG.AlgebraicSpace.IsCanonicalStalkHom`: the canonical homomorphisms
  `𝒪_{U,u} ⟶ 𝒪_{X,x}`, which send germs to germs.

## Implementation notes

AxiomMath's étale local ring `AlgebraicGeometry.Space.etaleLocalRing` is a colimit in a universe
above that of the schemes, so that its spectrum is not a scheme over the base.  The space
`AlgebraicGeometry.Space.strictHenselizationSpace` is the spectrum of an isomorphic ring.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.18.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04KF, 04KG and 05VP.

## Tags

étale local ring, strict henselization
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The étale local ring of an algebraic space at a geometric point is a local ring. -/
instance instIsLocalRingEtaleLocalRing {X : AlgebraicSpaces B S hS}
    (x : GeometricPoint B S hS X.1) : IsLocalRing (etaleLocalRing B S hS X.1 x) :=
  isLocalRing_etaleLocalRing B S hS X.1 X.2 x

/-- A ring in the universe of the schemes which is isomorphic to `𝒪_{X,x}`
(`nonempty_ringEquiv_strictHenselizationRing`).  Its spectrum is AxiomMath's
`AlgebraicGeometry.Space.strictHenselizationObj`.  It is an abbreviation, so that AxiomMath's lemmas
on this scheme apply. -/
abbrev strictHenselizationRing (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1) :
    Type u :=
  _root_.AlgebraicGeometry.etaleLocalRing (strictHenselizationSite X.2 x)
    (strictHenselizationChart X.2 x) (contains_strictHenselizationSite X.2 x)
    (strictHenselizationChartPoint X.2 x)

variable {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} {a : yonedaSpace B S hS U ⟶ X}

/-- The étale neighborhood of the geometric point `x` of `X` given by an étale morphism `a : U ⟶ X`
from a scheme and a lift `p` of `x` to `U`. -/
def etaleNeighborhood (ha : Space.IsEtale B S hS a.hom) {x : GeometricPoint B S hS X.1}
    (p : x.val.siteObject ⟶ U) (hp : a.hom.app (.op x.val.siteObject) p = x.val.value) :
    SmallEtaleNeighborhood x :=
  ⟨⟨CostructuredArrow.mk a.hom, (isEtale_iff_presheaf_of_yoneda B S hS _).1 ha⟩, p, hp⟩

/-- Let `a : U ⟶ X` be étale, `u` a point of the scheme `U` and `x` a geometric point of `X`.  The
homomorphism `φ : 𝒪_{U,u} ⟶ 𝒪_{X,x}` is canonical if `x` has a lift `p` to `U` with image `u`, such
that `φ` sends the germ at `u` of a section `s` of `𝒪_U` over an open `W` to the germ of `s` at `x`,
taken on the étale neighborhood `W` of `x` ([Stacks, Tag 05VP]). -/
def IsCanonicalStalkHom (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
    (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
      etaleLocalRing B S hS X.1 x) : Prop :=
  ∃ (p : x.val.siteObject ⟶ U) (hp : a.hom.app (.op x.val.siteObject) p = x.val.value),
    (BigFppfOver.toScheme B S hS).map p (closedPoint x.val.carrier) = u ∧
    ∀ (W : ((BigFppfOver.toScheme B S hS).obj U).Opens) (hu : u ∈ W)
      (hW : chartPoint B S hS X.1 (etaleNeighborhood ha p hp) ∈ W)
      (s : Γ((BigFppfOver.toScheme B S hS).obj U, W)),
      φ (((BigFppfOver.toScheme B S hS).obj U).presheaf.germ W u hu s) =
        etaleLocalRingGerm B S hS X.1 x
          (.op (chartOpenNeighborhood B S hS (etaleNeighborhood ha p hp) W hW)) (W.topIso.inv s)

end DCAG.AlgebraicSpace

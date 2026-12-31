/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import Preliminaries.Tags.Attribute
public import SchemeTheory.TopologiesOnSchemes.FppfCompletedLocalRing

/-!
# The spectrum of a local ring over an algebraic space, and étale germs

For an object `T` of the big fppf site over `S` and a point `p` of its scheme, the spectrum of the
local ring `𝒪_{T,p}` is again an object of the site, with its canonical morphism to `T`.  An étale
germ of an algebraic space `X` at a point `p` of `|X|` is an étale morphism `s : U ⟶ X` from a
scheme with a point `u` of `U` over `p`; it defines the morphism `Spec 𝒪_{U,u} ⟶ X`.

## Main definitions

* `DCAG.AlgebraicSpace.stalkObject`: the object `Spec 𝒪_{T,p}` of the site over `S`.
* `DCAG.AlgebraicSpace.stalkHom`: the canonical morphism `l_p : Spec 𝒪_{T,p} ⟶ T` of the
  represented algebraic spaces.
* `DCAG.AlgebraicSpace.stalkClosedPoint`: the closed point of `Spec 𝒪_{T,p}`.
* `DCAG.AlgebraicSpace.EtaleGerm X p`: the étale germs of `(X, p)`.
* `DCAG.AlgebraicSpace.EtaleGerm.localSpace`, `…localHom`: the spectrum of the local ring of
  `U` at `u`, and its morphism to `X`.

## References

* [Lan26g, Lemma 4.8, Definition 5.1]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry (yonedaSpace)

namespace DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The spectrum of the local ring at a point `p` of the scheme of an object `T` of the site, as an
object of the site over `S`.  An abbreviation, so that its scheme is this spectrum. -/
abbrev stalkObject (T : BigFppfOver B S hS) (p : (BigFppfOver.toScheme B S hS).obj T) :
    BigFppfOver B S hS :=
  Over.mk (⟨((BigFppfOver.toScheme B S hS).obj T).fromSpecStalk p ≫ T.hom.hom⟩ :
    B.obj (B.contains_spec_stalk_of_contains T.left.property p) ⟶ B.obj hS)

/-- The canonical morphism `Spec 𝒪_{T,p} ⟶ T` of the site.  An abbreviation, so that it is this
morphism of schemes. -/
abbrev stalkObjectHom (T : BigFppfOver B S hS) (p : (BigFppfOver.toScheme B S hS).obj T) :
    stalkObject T p ⟶ T :=
  Over.homMk ⟨((BigFppfOver.toScheme B S hS).obj T).fromSpecStalk p⟩ rfl

/-- The canonical morphism `l_p : Spec 𝒪_{T,p} ⟶ T` of the represented algebraic spaces.  It is an
abbreviation, so that lemmas on represented morphisms apply. -/
abbrev stalkHom (T : BigFppfOver B S hS) (p : (BigFppfOver.toScheme B S hS).obj T) :
    yonedaSpace B S hS (stalkObject T p) ⟶ yonedaSpace B S hS T :=
  ObjectProperty.homMk (yoneda.map (stalkObjectHom T p))

/-- The closed point of `Spec 𝒪_{T,p}`, as a point of the algebraic space. -/
def stalkClosedPoint {T : BigFppfOver B S hS} (p : (BigFppfOver.toScheme B S hS).obj T) :
    Pts (yonedaSpace B S hS (stalkObject T p)) :=
  (Space.pointsEquivScheme B S hS (stalkObject T p)).symm
    (IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p))

end DCAG.AlgebraicSpace

namespace DCAG.AlgebraicSpace

open AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Definition 5.1** (`def:germ`): an **étale germ** of `(X, p)`, for an algebraic space `X` and a
point `p` of `|X|`, is an étale morphism `s : U ⟶ X` from a scheme with a point `u` of `U` over `p`.

Source statement: "Let $X$ be an algebraic space. Pick $p\in |X|$. An \textbf{\'{e}tale germ} of
$(X,p)$ is an \'{e}tale morphism $s\colon U \to X$ from a scheme and a choice of point $u$ in
$|s|^{-1}(p)$. At times, it is denoted by $s\colon (U,u) \to (X,p)$."  Definition 1.4
(`introdef:germwise_loci`) of the introduction has the same definition. -/
@[paper Lan26g "def:germ", paper Lan26g "introdef:germwise_loci" "(étale germ)"]
structure EtaleGerm (X : AlgebraicSpaces B S hS) (p : Pts X) where
  /-- The scheme `U`, as an object of the site over `S`. -/
  U : BigFppfOver B S hS
  /-- The morphism `s : U ⟶ X`. -/
  hom : yonedaSpace B S hS U ⟶ X
  /-- The morphism `s` is étale. -/
  isEtale_hom : IsEtale B S hS hom.hom
  /-- The point `u` of `U`. -/
  point : (BigFppfOver.toScheme B S hS).obj U
  /-- The point `u` lies over `p`. -/
  ptsMap_point : ptsMap hom ((pointsEquivScheme B S hS U).symm point) = p

namespace EtaleGerm

variable {X : AlgebraicSpaces B S hS} {p : Pts X} (s : EtaleGerm X p)

/-- The spectrum of the local ring `𝒪_{U,u}` of an étale germ `(U, u)`, as an algebraic space.  An
abbreviation, so that the fibre products of representable spaces exist for it. -/
abbrev localSpace : AlgebraicSpaces B S hS := yonedaSpace B S hS (stalkObject s.U s.point)

/-- The morphism `Spec 𝒪_{U,u} ⟶ U ⟶ X` of an étale germ `(U, u)` of `X`.  An abbreviation, so that
the fibre products along `stalkHom` exist for it. -/
abbrev localHom : s.localSpace ⟶ X := stalkHom s.U s.point ≫ s.hom

end EtaleGerm

end DCAG.AlgebraicSpace

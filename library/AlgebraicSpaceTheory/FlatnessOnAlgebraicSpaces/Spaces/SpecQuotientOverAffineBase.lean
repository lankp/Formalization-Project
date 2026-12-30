/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpecQuotientOverAffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.SpecQuotientInSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductInclusion

/-!
# The closed subscheme cut out by an ideal of functions on an affine base

Let `S` be an affine scheme contained in a big fppf site `B`, and let `I` be an ideal of its
ring `Γ(S, ⊤)` of global functions.  This file produces the closed subscheme
`Z = \Spec(Γ(S, ⊤)/I) ⊆ S` as an *object of the big fppf category over `S`*, computes the
kernel of its structure morphism on global functions, and factors through it every object of the
category whose own kernel contains `I`.  For a finitely generated `I` the structure morphism is
of finite presentation.

## Main definitions

* `AlgebraicGeometry.specQuotientToBase`: the closed immersion
  `\Spec(Γ(S, ⊤)/I) ⟶ S`, namely the one cut out by `I` composed with the inverse of
  `AlgebraicGeometry.Scheme.isoSpec`.
* `AlgebraicGeometry.Space.specQuotientOverSite` and
  `AlgebraicGeometry.Space.specQuotientSiteHom`: the same closed subscheme cut out inside an
  arbitrary **affine object `V` of the category** rather than inside the base, together with its
  closed immersion into `V` as a morphism of the category.  The ideal is then an ideal of
  `Γ(V, ⊤)`.

## Main results

* `AlgebraicGeometry.ker_appTop_specQuotientToBase`: the kernel of the structure morphism
  of `Z` on global functions is `I` itself.
* `AlgebraicGeometry.locallyOfFinitePresentation_specQuotientToBase` and
  `AlgebraicGeometry.quasiCompact_specQuotientToBase`: for finitely generated `I` the
  structure morphism of `Z` is locally of finite presentation, and it is always affine, hence
  quasi-compact and quasi-separated.
* `AlgebraicGeometry.Space.ker_appTop_specQuotientSiteHom`,
  `AlgebraicGeometry.Space.exists_comp_eq_specQuotientSiteHom` and
  `AlgebraicGeometry.Space.le_ker_appTop_of_comp_eq_specQuotientSiteHom`: the kernel
  computation and **both directions** of the factorisation over an affine object `V` of the
  category — a morphism `T ⟶ V` factors through the closed subscheme cut out by `I`, over `V`,
  exactly when `I` lies in the kernel of `Γ(V, ⊤) ⟶ Γ(T, ⊤)`.  Nothing is assumed of `T`.

## Implementation notes

The base `S` of the big fppf site plays the role of the source's `S = \Spec R`, so `R` is
`Γ(S, ⊤)` and the closed subscheme has to be transported along
`AlgebraicGeometry.Scheme.isoSpec` to sit over `S` rather than over `\Spec Γ(S, ⊤)`.  That
transport is the only content of the definitions: `AlgebraicGeometry.specQuotientMk`,
`AlgebraicGeometry.BigFppfSite.contains_specQuotient` and
`AlgebraicGeometry.locallyOfFinitePresentation_specQuotientMk` already supply the closed
immersion over `\Spec Γ(S, ⊤)`, its membership of the site and its finite presentation.

The kernel computation is the naturality of `AlgebraicGeometry.Scheme.ΓSpecIso`: pulling
functions back along `\Spec` of the quotient map is the quotient map itself, read through the
two copies of that isomorphism, and the inverse of `isoSpec` on global functions is the inverse
of `ΓSpecIso` because the two compose to the identity.  So the kernel is the kernel of
`Ideal.Quotient.mk I`, which is `I`.

The factorisation is `AlgebraicGeometry.Space.exists_comp_eq_of_ker_le`, whose hypothesis is an
inclusion of kernel ideal sheaves; the base is affine, so
`AlgebraicGeometry.Scheme.ker_le_ker_iff_of_isAffine` turns it into the inclusion of kernels on
global functions, which is the hypothesis stated here.  Both morphisms are taken to the final
object of the big fppf category over `S`, whose underlying scheme is `S`, so that the
factorisation is a morphism *of the category* — which is what the conclusion of Stacks 083K
asks for, the test scheme factoring through the closed subscheme over the base.

Together with `StacksFrontier/RingTheory/Flat/MakeMapZeroIdeal.lean`, which produces the ideal,
this is clause (a) of Stacks 083K and its finite-presentation refinement.  Nothing here carries
the tag: clause (b), the vanishing of `u_Z`, is about a map of modules and no module appears
below.

## References

* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

section SchemeLevel

variable (S : Scheme.{u}) [IsAffine S]

/-- **The closed subscheme of the affine base cut out by an ideal of its global functions.**
`\Spec(Γ(S, ⊤)/I) ⟶ S`, the closed immersion of `AlgebraicGeometry.specQuotientMk` carried over
to `S` along `AlgebraicGeometry.Scheme.isoSpec`. -/
abbrev specQuotientToBase (I : Ideal Γ(S, ⊤)) : Spec (.of (Γ(S, ⊤) ⧸ I)) ⟶ S :=
  specQuotientMk I ≫ S.isoSpec.inv

/-- The morphism `AlgebraicGeometry.specQuotientToBase S I` is a closed immersion. -/
instance isClosedImmersion_specQuotientToBase (I : Ideal Γ(S, ⊤)) :
    IsClosedImmersion (specQuotientToBase S I) :=
  inferInstance

/-- The morphism `AlgebraicGeometry.specQuotientToBase S I` is affine. -/
instance isAffineHom_specQuotientToBase (I : Ideal Γ(S, ⊤)) :
    IsAffineHom (specQuotientToBase S I) :=
  inferInstance

/-- The morphism `AlgebraicGeometry.specQuotientToBase S I` is quasi-compact. -/
instance quasiCompact_specQuotientToBase (I : Ideal Γ(S, ⊤)) :
    QuasiCompact (specQuotientToBase S I) :=
  inferInstance

/-- Pulling global functions back along the inverse of `AlgebraicGeometry.Scheme.isoSpec` is the
inverse of `AlgebraicGeometry.Scheme.ΓSpecIso`: the two morphisms of schemes compose to the
identity, so the two maps on global functions do too, and `ΓSpecIso` is an isomorphism. -/
theorem isoSpec_inv_appTop :
    S.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(S, ⊤)).inv := by
  rw [← cancel_mono (Scheme.ΓSpecIso Γ(S, ⊤)).hom, Iso.inv_hom_id, ← Scheme.toSpecΓ_appTop,
    ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, S.isoSpec.hom_inv_id, Scheme.Hom.id_appTop]

/-- **The kernel of the structure morphism of the closed subscheme cut out by `I` is `I`.** -/
theorem ker_appTop_specQuotientToBase (I : Ideal Γ(S, ⊤)) :
    RingHom.ker (specQuotientToBase S I).appTop.hom = I := by
  have happ : (specQuotientToBase S I).appTop =
      CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        (Scheme.ΓSpecIso (.of (Γ(S, ⊤) ⧸ I))).inv := by
    rw [Scheme.Hom.comp_appTop, isoSpec_inv_appTop]
    exact (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Ideal.Quotient.mk I) : Γ(S, ⊤) ⟶ .of (Γ(S, ⊤) ⧸ I))).symm
  rw [happ, CommRingCat.hom_comp]
  exact (RingHom.ker_comp_of_injective _ fun x y hxy => by
    simpa using congrArg (Scheme.ΓSpecIso (.of (Γ(S, ⊤) ⧸ I))).hom.hom hxy).trans Ideal.mk_ker

end SchemeLevel

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The same closed subscheme over an affine object of the site

The section above is the case `V = AlgebraicGeometry.BigFppfOver.terminalObj` of this one, whose
underlying scheme is the base `S`.  Nothing of it is changed: the declarations there are the
ones the finite-presentation clause of Stacks 083K consumes, and the construction below is a
second one, over an arbitrary affine object `V` of the category rather than over the base.  The
two have the same underlying closed immersion at `V = baseTerminal`, which is
`AlgebraicGeometry.Space.toScheme_map_specQuotientSiteHom_baseTerminal` and holds by definition.

**The ring is the ring of functions on `V`, never that of the base.**  Over `V` the ideal has to
be an ideal of `Γ(V, ⊤)`: the closed subscheme produced is a closed subscheme *of `V`*, and the
factorisation characterises it by the kernel of `Γ(V, ⊤) ⟶ Γ(T, ⊤)` for a morphism `T ⟶ V` of
the category.  An ideal of `Γ(S, ⊤)` would cut out a closed subscheme of the base instead, whose
preimage in `V` is in general strictly smaller than every closed subscheme of `V` one needs — and
the vanishing-locus consumers of this construction are stated over `Γ(V, ⊤)` for the same
reason, recorded in the implementation notes of
`StacksFrontier/AlgebraicGeometry/Spaces/ChartRingLevelZeroLocusOverAffine.lean`. -/

section AffineSiteObject

variable (V : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]

/-- `\Spec Γ(V, ⊤)` lies in the site for an affine object `V` of the category, because it is
isomorphic to the scheme of `V`, which lies in the site: a quasi-compact monomorphism does not
increase the size of a scheme.

This is `AlgebraicGeometry.Space.contains_specGammaTop` with the base replaced by the scheme of
an affine object of the category, whose membership of the site is what being an object of the
size-bounded category of schemes says. -/
theorem contains_specGammaTop_obj :
    B.Contains (Spec Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :=
  lt_of_le_of_lt
    (Scheme.size_le_of_mono_quasiCompact ((BigFppfOver.toScheme B S hS).obj V).isoSpec.inv)
    (show B.Contains ((BigFppfOver.toScheme B S hS).obj V) from V.left.property)

/-- **The closed subscheme of an affine object `V` of the big fppf category over `S` cut out by
an ideal of its global functions, as an object of that category.**  Its scheme is
`\Spec(Γ(V, ⊤)/I)` and its structure morphism to the base is the closed immersion into the
scheme of `V` followed by the structure morphism of `V`.

This is `AlgebraicGeometry.Space.specQuotientOver` relativised: there the closed subscheme is
cut out in the base, here in an arbitrary affine object of the category. -/
def specQuotientOverSite (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    BigFppfOver B S hS :=
  BigFppfOver.mk B S hS
    (B.contains_specQuotient (contains_specGammaTop_obj B S hS V) I)
    (specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I ≫ B.inclusion.map V.hom)

/-- The underlying scheme of `AlgebraicGeometry.Space.specQuotientOverSite B S hS V I` is
`\Spec(Γ(V, ⊤)/I)`. -/
@[simp]
theorem toScheme_obj_specQuotientOverSite
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    (BigFppfOver.toScheme B S hS).obj (specQuotientOverSite B S hS V I) =
      Spec (.of (Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) ⧸ I)) := rfl

/-- **The closed immersion of the closed subscheme cut out by `I` into `V`, as a morphism of the
big fppf category over `S`.**  It is a morphism of the category because the structure morphism
of `AlgebraicGeometry.Space.specQuotientOverSite` was defined to factor through that of `V`. -/
def specQuotientSiteHom (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    specQuotientOverSite B S hS V I ⟶ V :=
  Over.homMk
    (ObjectProperty.homMk (specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I))
    (by apply ObjectProperty.hom_ext; rfl)

/-- The underlying morphism of schemes of `AlgebraicGeometry.Space.specQuotientSiteHom B S hS V I`
is `AlgebraicGeometry.specQuotientToBase` at the scheme of `V`. -/
@[simp]
theorem toScheme_map_specQuotientSiteHom
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    (BigFppfOver.toScheme B S hS).map (specQuotientSiteHom B S hS V I) =
      specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I := rfl

/-- The underlying morphism of schemes of `AlgebraicGeometry.Space.specQuotientSiteHom B S hS V I`
is a closed immersion. -/
instance isClosedImmersion_specQuotientSiteHom
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (specQuotientSiteHom B S hS V I)) :=
  isClosedImmersion_specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I

/-- **The kernel on global functions of the closed immersion into `V` cut out by `I` is `I`.**
This is `AlgebraicGeometry.ker_appTop_specQuotientToBase` at the scheme of `V`. -/
theorem ker_appTop_specQuotientSiteHom
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    RingHom.ker ((BigFppfOver.toScheme B S hS).map
        (specQuotientSiteHom B S hS V I)).appTop.hom = I :=
  ker_appTop_specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I

end AffineSiteObject

/-- The scheme of the final object of the big fppf category over `S` is the base, so it is
affine as soon as the base is.  Not found by instance search, which does not unfold the
underlying scheme of the final object. -/
instance isAffine_toScheme_obj_baseTerminal [IsAffine S] :
    IsAffine ((BigFppfOver.toScheme B S hS).obj (BigFppfOver.terminalObj B S hS)) :=
  ‹IsAffine S›

end AlgebraicGeometry.Space

end

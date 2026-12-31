/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpecQuotientOverAffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelationSize
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic
public import SchemeTheory.Schemes.SpecQuotientInSite

/-!
# The closed subscheme of an ideal of functions on an affine scheme of the site

Let `V` be an affine scheme in the big fppf site of `S` and `I` an ideal of `Γ(V, ⊤)`.  The closed
subscheme `Spec (Γ(V, ⊤) / I)` of `V` is an object of the site.

## Main definitions

* `AlgebraicGeometry.specQuotientToBase`: the closed immersion `Spec (Γ(S, ⊤) / I) ⟶ S` for an
  affine scheme `S`.
* `AlgebraicGeometry.Space.specQuotientOverSite`, `AlgebraicGeometry.Space.specQuotientSiteHom`: the
  closed subscheme of `V` and its immersion, in the site.

## Main results

* `AlgebraicGeometry.ker_appTop_specQuotientToBase`,
  `AlgebraicGeometry.Space.ker_appTop_specQuotientSiteHom`: the kernel on global functions is `I`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

section

variable (S : Scheme.{u}) [IsAffine S]

/-- The closed immersion `Spec (Γ(S, ⊤) / I) ⟶ S` for an ideal `I` of the global functions of an
affine scheme `S`. -/
abbrev specQuotientToBase (I : Ideal Γ(S, ⊤)) : Spec (.of (Γ(S, ⊤) ⧸ I)) ⟶ S :=
  specQuotientMk I ≫ S.isoSpec.inv

/-- `specQuotientToBase S I` is a closed immersion. -/
instance isClosedImmersion_specQuotientToBase (I : Ideal Γ(S, ⊤)) :
    IsClosedImmersion (specQuotientToBase S I) :=
  inferInstance

/-- `specQuotientToBase S I` is affine. -/
instance isAffineHom_specQuotientToBase (I : Ideal Γ(S, ⊤)) :
    IsAffineHom (specQuotientToBase S I) :=
  inferInstance

/-- `specQuotientToBase S I` is quasi-compact. -/
instance quasiCompact_specQuotientToBase (I : Ideal Γ(S, ⊤)) :
    QuasiCompact (specQuotientToBase S I) :=
  inferInstance

/-- The kernel of `specQuotientToBase S I` on global functions is `I`. -/
theorem ker_appTop_specQuotientToBase (I : Ideal Γ(S, ⊤)) :
    RingHom.ker (specQuotientToBase S I).appTop.hom = I := by
  have happ : (specQuotientToBase S I).appTop =
      CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        (Scheme.ΓSpecIso (.of (Γ(S, ⊤) ⧸ I))).inv := by
    rw [Scheme.Hom.comp_appTop, DCAG.RelativeSpec.isoSpec_inv_appTop]
    exact (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Ideal.Quotient.mk I) : Γ(S, ⊤) ⟶ .of (Γ(S, ⊤) ⧸ I))).symm
  rw [happ, CommRingCat.hom_comp]
  exact (RingHom.ker_comp_of_injective _ fun x y hxy ↦ by
    simpa using congrArg (Scheme.ΓSpecIso (.of (Γ(S, ⊤) ⧸ I))).hom.hom hxy).trans Ideal.mk_ker

end

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section

variable (V : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]

/-- The spectrum of the global functions of an affine scheme of the site is in the site. -/
theorem contains_specGammaTop_obj :
    B.Contains (Spec Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :=
  B.contains_of_mono ((BigFppfOver.toScheme B S hS).obj V).isoSpec.inv V.left.property

/-- The closed subscheme of an affine scheme `V` of the site defined by an ideal of its global
functions, as an object of the site. -/
def specQuotientOverSite (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    BigFppfOver B S hS :=
  siteObject B S hS
    (B.contains_specQuotient (contains_specGammaTop_obj B S hS V) I)
    (specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I ≫ B.inclusion.map V.hom)

/-- The scheme of `specQuotientOverSite B S hS V I` is `Spec (Γ(V, ⊤) / I)`. -/
@[simp]
theorem toScheme_obj_specQuotientOverSite
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    (BigFppfOver.toScheme B S hS).obj (specQuotientOverSite B S hS V I) =
      Spec (.of (Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) ⧸ I)) := rfl

/-- The closed immersion of `specQuotientOverSite B S hS V I` into `V`, in the site. -/
def specQuotientSiteHom (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    specQuotientOverSite B S hS V I ⟶ V :=
  Over.homMk
    (ObjectProperty.homMk (specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I))
    (ObjectProperty.hom_ext _ rfl)

/-- The morphism of schemes of `specQuotientSiteHom B S hS V I` is `specQuotientToBase`. -/
@[simp]
theorem toScheme_map_specQuotientSiteHom
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    (BigFppfOver.toScheme B S hS).map (specQuotientSiteHom B S hS V I) =
      specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I := rfl

/-- The morphism of schemes of `specQuotientSiteHom B S hS V I` is a closed immersion. -/
instance isClosedImmersion_specQuotientSiteHom
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (specQuotientSiteHom B S hS V I)) :=
  isClosedImmersion_specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I

/-- The kernel of `specQuotientSiteHom B S hS V I` on global functions is `I`. -/
theorem ker_appTop_specQuotientSiteHom
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    RingHom.ker ((BigFppfOver.toScheme B S hS).map
        (specQuotientSiteHom B S hS V I)).appTop.hom = I :=
  ker_appTop_specQuotientToBase ((BigFppfOver.toScheme B S hS).obj V) I

end

/-- If `S` is affine, the scheme of the final object of the big fppf site of `S` is affine. -/
instance isAffine_toScheme_obj_terminalObj [IsAffine S] :
    IsAffine ((BigFppfOver.toScheme B S hS).obj (baseTerminal B S hS)) :=
  ‹IsAffine S›

end AlgebraicGeometry.Space

end

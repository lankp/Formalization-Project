/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecOpenRestriction/GeneralBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecBaseChange.AffineBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecOpenRestriction.RestrictAlgebra

/-!
# The pullback of a quasi-coherent algebra is quasi-coherent

Let `g : T ⟶ S` be a morphism of schemes and `A` a quasi-coherent `𝒪_S`-algebra. The affine opens of
`T` with image in an affine open of `S` cover `T`, which reduces the quasi-coherence of the pullback
of `A` to affine schemes.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.AffineFactorization`: the index of the cover, an affine open of `T`
  with an affine open of `S` that contains its image.
* `DCAG.AffineAlgebraEquivalence.algebraPullbackRestrictIso`: the restriction of the pullback of `A`
  to an open `W` with image in `V` is the pullback along `W ⟶ V` of the restriction of `A`.

## Main results

* `DCAG.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_obj`: the pullback of a
  quasi-coherent algebra is quasi-coherent.
* `DCAG.AffineAlgebraEquivalence.isIso_baseChangeAlgebraHom`: for `X` affine over `S`, the pullback
  of the algebra of `X` is the algebra of `X ×_S T`.

## References

* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.RelativeSpec.AlgebraSheaf

universe u

namespace AlgebraicGeometry

/-- Every point of `T` has an affine open neighbourhood with image in an affine open of `S`. -/
theorem exists_affineOpen_factorization {T S : Scheme.{u}} (g : T ⟶ S) (x : T) :
    ∃ (W : T.Opens) (V : S.Opens),
      IsAffineOpen W ∧ IsAffineOpen V ∧ x ∈ W ∧ W ≤ g ⁻¹ᵁ V := by
  obtain ⟨V, hV, hgxV, -⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show g.base x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show x ∈ g ⁻¹ᵁ V from hgxV)
  exact ⟨W, V, hW, hV, hxW, hWV⟩

end AlgebraicGeometry

namespace DCAG.AffineAlgebraEquivalence

/-! ### The covering by affine opens with affine image -/

/-- The pairs of an affine open `W` of `T` and an affine open `V` of `S` with `W ≤ g⁻¹V`. -/
abbrev AffineFactorization {T S : Scheme.{u}} (g : T ⟶ S) : Type u :=
  { p : T.Opens × S.Opens // IsAffineOpen p.1 ∧ IsAffineOpen p.2 ∧ p.1 ≤ g ⁻¹ᵁ p.2 }

/-- The affine opens of `T` with image in an affine open of `S` cover `T`. -/
theorem isOpenCover_affineFactorization {T S : Scheme.{u}} (g : T ⟶ S) :
    IsOpenCover fun p : AffineFactorization g ↦ p.1.1 := by
  refine IsOpenCover.mk (eq_top_iff.mpr fun x _ ↦ ?_)
  obtain ⟨W, V, hW, hV, hxW, hWV⟩ := exists_affineOpen_factorization g x
  exact Opens.mem_iSup.mpr ⟨⟨(W, V), hW, hV, hWV⟩, hxW⟩

/-! ### The reduction to a morphism of affine schemes -/

variable {T S : Scheme.{u}} (g : T ⟶ S) (A : DCAG.RelativeSpec.AlgebraSheaf.{u} S)

/-- For `W ≤ g⁻¹V`, the restriction to `W` of the pullback of `A` is the pullback along `W ⟶ V` of
the restriction of `A` to `V`. -/
noncomputable def algebraPullbackRestrictIso {W : T.Opens} {V : S.Opens}
    (h : W ≤ g ⁻¹ᵁ V) :
    (algebraPullback W.ι).obj ((algebraPullback g).obj A) ≅
      (algebraPullback (g.resLE V W h)).obj ((algebraPullback V.ι).obj A) :=
  ((algebraPullbackComp W.ι g).app A).symm ≪≫
    eqToIso (congrArg (fun f : W.toScheme ⟶ S ↦ (algebraPullback f).obj A)
      (g.resLE_comp_ι h).symm) ≪≫
    (algebraPullbackComp (g.resLE V W h) V.ι).app A

/-- The restriction of the pullback of a quasi-coherent algebra to an affine open of `T` with image
in an affine open of `S` is quasi-coherent. -/
theorem isQuasicoherent_algebraPullback_restrict
    [DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent A] {W : T.Opens} {V : S.Opens}
    (hW : IsAffineOpen W) (hV : IsAffineOpen V) (h : W ≤ g ⁻¹ᵁ V) :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent
      ((algebraPullback W.ι).obj ((algebraPullback g).obj A)) :=
  have : IsAffine W.toScheme := hW
  have : IsAffine V.toScheme := hV
  have : DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent ((algebraPullback V.ι).obj A) :=
    isQuasicoherent_algebraPullback_of_isOpenImmersion V.ι A
  DCAG.RelativeSpec.AlgebraSheaf.isQuasicoherent_of_iso
    (algebraPullbackRestrictIso g A h).symm
    (isQuasicoherent_algebraPullback_of_isAffine (g.resLE V W h)
      ((algebraPullback V.ι).obj A))

/-! ### The theorem -/

/-- The pullback of a quasi-coherent algebra along a morphism of schemes is quasi-coherent. -/
instance isQuasicoherent_algebraPullback_obj
    [DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent A] :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent ((algebraPullback g).obj A) := by
  refine DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_of_presentations
    (underlyingModule ((algebraPullback g).obj A))
    (fun p : AffineFactorization g ↦ p.1.1) (isOpenCover_affineFactorization g) fun p ↦ ?_
  obtain ⟨⟨W, V⟩, hW, hV, h⟩ := p
  have : ((Scheme.Modules.restrictFunctor W.ι).obj
      (underlyingModule ((algebraPullback g).obj A))).IsQuasicoherent :=
    isQuasicoherent_restrict_underlyingModule W.ι ((algebraPullback g).obj A)
      (isQuasicoherent_algebraPullback_restrict g A hW hV h)
  exact (DCAG.AlgebraicGeometry.AffinePushforward.nonempty_presentation_of_isoSpec
    hW.isoSpec _).some

/-- For `X` affine over `S`, the homomorphism from the pullback of the algebra of `X` to the algebra
of `X ×_S T` is an isomorphism. -/
theorem isIso_baseChangeAlgebraHom (X : Over S) [IsAffineHom X.hom] :
    IsIso (baseChangeAlgebraHom g X) :=
  have := isQuasicoherent_pushforwardAlgebra X.hom
  isIso_baseChangeAlgebraHom_of_isQuasicoherent g X inferInstance

end DCAG.AffineAlgebraEquivalence

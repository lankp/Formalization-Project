/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/CoproductDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.InvariantBaseChange
public import SchemeTheory.GroupoidSchemes.Pullback

/-!
# Groupoid schemes which are disjoint unions, and their invariant rings

A groupoid scheme `G` is the disjoint union of two groupoid schemes `G₁` and `G₂` when it
receives morphisms from them which exhibit its object scheme as the coproduct of the two object
schemes and its arrow scheme as the coproduct of the two arrow schemes. Since a morphism of
groupoid schemes already carries compatibility with source, target, identity and composition,
this says exactly that the quintuple `(U, R, s, t, c)` of `G` is the disjoint union of the
quintuples of `G₁` and of `G₂`.

On global functions a disjoint union becomes a product, and the subring of invariant functions
of `G` becomes the product of the two subrings of invariant functions: the canonical ring
homomorphism `invariantRing G →+* invariantRing G₁ × invariantRing G₂`, given by pullback of
functions along the two object maps, is an isomorphism. Dually the spectrum of the invariant
ring of `G` is the disjoint union of the spectra of the two invariant rings, compatibly with
the canonical morphisms from the object schemes.

## Main definitions

* `AlgebraicGeometry.GroupoidScheme.IsCoproductDecomposition` says that a pair of morphisms of
  groupoid schemes into `G` exhibits `G` as the disjoint union of their sources.
* `AlgebraicGeometry.GroupoidScheme.invariantRingProdHom` is the canonical homomorphism from
  the invariant ring of `G` to the product of the invariant rings of `G₁` and `G₂`.
* `AlgebraicGeometry.GroupoidScheme.IsCoproductDecomposition.invariantSpectrumCoprodIso`
  presents the spectrum of the invariant ring of `G` as the binary coproduct of the spectra of
  the two invariant rings.

## Main results

* `AlgebraicGeometry.bijective_prod_appTop`: global functions on a scheme presented as the
  disjoint union of two others are the product of the global functions on the two pieces.

## Implementation notes

The two coproduct conditions are stated on the underlying schemes, as the assertion that the
morphism out of a binary coproduct of schemes is an isomorphism. This is the same idiom used
for the decompositions of
`AlgebraicGeometry.GroupoidScheme.exists_finite_openClosed_subgroupoid`, and it is equivalent
to the corresponding condition in `CategoryTheory.Over S` because the forgetful functor from
the over category creates colimits.

The ring isomorphism is produced from an explicitly given ring homomorphism rather than from an
existence statement, and `invariantRingProdHom_apply_fst_coe` and
`invariantRingProdHom_apply_snd_coe` record that it is pullback of functions along the two
object maps.

## References

* [Stacks Project, Tag 03BK](https://stacks.math.columbia.edu/tag/03BK)
* [Stacks Project, Tag 0DT9](https://stacks.math.columbia.edu/tag/0DT9)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids

noncomputable section

universe u

namespace AlgebraicGeometry

/-! ### Global functions on a disjoint union of two schemes -/

private theorem isIso_appTop {X Z : Scheme.{u}} (f : X ⟶ Z) [IsIso f] : IsIso f.appTop :=
  ⟨(inv f).appTop,
    by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop],
    by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]⟩

/-- The global functions on a binary coproduct of schemes, with the two pullback maps, are a
product of the global functions on the two summands. -/
private def coprodSectionsFanIsLimit (X Y : Scheme.{u}) :
    IsLimit (BinaryFan.mk ((coprod.inl : X ⟶ X ⨿ Y).appTop)
      ((coprod.inr : Y ⟶ X ⨿ Y).appTop)) :=
  IsLimit.ofIsoLimit (limit.isLimit (pair Γ(X, ⊤) Γ(Y, ⊤)))
    (Cone.ext (Scheme.coprodPresheafObjIso (X := X) (Y := Y) ⊤).symm (by
      rintro ⟨⟨⟩⟩
      · exact ((Iso.inv_comp_eq _).2 (Scheme.coprodPresheafObjIso_hom_fst ⊤).symm).symm
      · exact ((Iso.inv_comp_eq _).2 (Scheme.coprodPresheafObjIso_hom_snd ⊤).symm).symm))

private theorem bijective_coprodSectionsProd (X Y : Scheme.{u}) :
    Function.Bijective (RingHom.prod (coprod.inl : X ⟶ X ⨿ Y).appTop.hom
      (coprod.inr : Y ⟶ X ⨿ Y).appTop.hom) := by
  have h1 := (coprodSectionsFanIsLimit X Y).conePointUniqueUpToIso_hom_comp
    (CommRingCat.prodFanIsLimit Γ(X, ⊤) Γ(Y, ⊤)) ⟨WalkingPair.left⟩
  have h2 := (coprodSectionsFanIsLimit X Y).conePointUniqueUpToIso_hom_comp
    (CommRingCat.prodFanIsLimit Γ(X, ⊤) Γ(Y, ⊤)) ⟨WalkingPair.right⟩
  have key : RingHom.prod (coprod.inl : X ⟶ X ⨿ Y).appTop.hom
      (coprod.inr : Y ⟶ X ⨿ Y).appTop.hom =
      ((coprodSectionsFanIsLimit X Y).conePointUniqueUpToIso
        (CommRingCat.prodFanIsLimit Γ(X, ⊤) Γ(Y, ⊤))).hom.hom := by
    ext a
    · exact (ConcreteCategory.congr_hom h1 a).symm
    · exact (ConcreteCategory.congr_hom h2 a).symm
  rw [key]
  exact ConcreteCategory.bijective_of_isIso _

/-- If the morphism out of the binary coproduct of two schemes over a third is an isomorphism,
then the global functions on the target are the product of the global functions on the two
pieces, by pullback along the two morphisms. -/
theorem bijective_prod_appTop {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsIso (coprod.desc f g)] :
    Function.Bijective (RingHom.prod f.appTop.hom g.appTop.hom) := by
  have hf : f.appTop = (coprod.desc f g).appTop ≫ (coprod.inl : X ⟶ X ⨿ Y).appTop := by
    rw [← Scheme.Hom.comp_appTop, coprod.inl_desc]
  have hg : g.appTop = (coprod.desc f g).appTop ≫ (coprod.inr : Y ⟶ X ⨿ Y).appTop := by
    rw [← Scheme.Hom.comp_appTop, coprod.inr_desc]
  have key : RingHom.prod f.appTop.hom g.appTop.hom =
      (RingHom.prod (coprod.inl : X ⟶ X ⨿ Y).appTop.hom
        (coprod.inr : Y ⟶ X ⨿ Y).appTop.hom).comp (coprod.desc f g).appTop.hom := by
    ext a
    · exact congrArg (fun k : Γ(Z, ⊤) ⟶ Γ(X, ⊤) => k.hom a) hf
    · exact congrArg (fun k : Γ(Z, ⊤) ⟶ Γ(Y, ⊤) => k.hom a) hg
  rw [key, RingHom.coe_comp]
  have := isIso_appTop (coprod.desc f g)
  exact (bijective_coprodSectionsProd X Y).comp (ConcreteCategory.bijective_of_isIso _)

end AlgebraicGeometry

end

end

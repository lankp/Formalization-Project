/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/Adjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic

/-!
# Pullback and direct image of sheaves of algebras are adjoint

For a morphism of schemes `g : T ⟶ S`, the pullback `A ↦ g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T` of sheaves of algebras
is left adjoint to the direct image.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.algebraPushforward`: the direct image `B ↦ g_* B`.
* `DCAG.AffineAlgebraEquivalence.algebraPullbackPushforwardAdjunction`: the adjunction.

## Main results

* `DCAG.AffineAlgebraEquivalence.homEquiv_right`: on sheaves of rings, the bijection of the
  adjunction is that of the inverse and the direct image.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.AffineAlgebraEquivalence

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- The direct image of sheaves of algebras along `g : T ⟶ S`. The algebra structure of `g_* B` is
given by `𝒪_S ⟶ g_* 𝒪_T`. -/
noncomputable def algebraPushforward :
    DCAG.RelativeSpec.AlgebraSheaf T ⥤ DCAG.RelativeSpec.AlgebraSheaf S :=
  Under.post (TopCat.Sheaf.pushforward CommRingCat g.base) ⋙ Under.map (⟨g.c⟩ :
    S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj T.sheaf)

/-- The map `g⁻¹𝒪_S ⟶ 𝒪_T` is adjoint to `𝒪_S ⟶ g_* 𝒪_T`. -/
theorem unit_comp_map_inverseImageStructureMap :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base).unit.app S.sheaf ≫
        (TopCat.Sheaf.pushforward CommRingCat g.base).map (inverseImageStructureMap g) =
      (⟨g.c⟩ : S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj T.sheaf) :=
  Eq.trans
    (Adjunction.homEquiv_apply (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base)
      S.sheaf T.sheaf (inverseImageStructureMap g)).symm
    (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base).homEquiv
      S.sheaf T.sheaf).apply_symm_apply _)

/-- The right adjoint of the composite that defines the pullback of algebras is the direct image. -/
noncomputable def rightIso :
    Under.map (inverseImageStructureMap g) ⋙
        Under.post (TopCat.Sheaf.pushforward CommRingCat g.base) ⋙
          Under.map ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base).unit.app
            S.sheaf) ≅
      algebraPushforward g :=
  NatIso.ofComponents (fun B ↦ Under.isoMk (Iso.refl _)
    (Eq.trans (Category.comp_id _)
      (Eq.trans (congrArg (fun k ↦ (TopCat.Sheaf.pullbackPushforwardAdjunction
          CommRingCat g.base).unit.app S.sheaf ≫ k)
        ((TopCat.Sheaf.pushforward CommRingCat g.base).map_comp
          (inverseImageStructureMap g) B.hom))
        (Eq.trans (Category.assoc _ _ _).symm
          (congrArg (fun k ↦ k ≫ (TopCat.Sheaf.pushforward CommRingCat g.base).map B.hom)
            (unit_comp_map_inverseImageStructureMap g)))))) (by
    intro B B' f
    ext
    exact Eq.trans (Category.comp_id _) (Category.id_comp _).symm)

/-- The pullback of sheaves of algebras is left adjoint to the direct image. -/
noncomputable def algebraPullbackPushforwardAdjunction :
    algebraPullback g ⊣ algebraPushforward g :=
  ((Under.postAdjunctionLeft (X := S.sheaf)
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base)).comp
    (Under.mapPushoutAdj (inverseImageStructureMap g))).ofNatIsoRight (rightIso g)

/-- On sheaves of rings, the bijection of the adjunction sends `u` to the adjoint of the composite
of `g⁻¹A ⟶ g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T` with `u`. -/
theorem homEquiv_right (A : DCAG.RelativeSpec.AlgebraSheaf S)
    (Q : DCAG.RelativeSpec.AlgebraSheaf T) (u : (algebraPullback g).obj A ⟶ Q) :
    ((algebraPullbackPushforwardAdjunction g).homEquiv A Q u).right =
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base).homEquiv
        A.right Q.right (pushout.inl _ _ ≫ u.right) :=
  (congrArg Under.Hom.right (Adjunction.homEquiv_unit _ _ _ u)).trans
    (Adjunction.homEquiv_unit (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base)
      A.right Q.right (pushout.inl _ _ ≫ u.right)).symm

end DCAG.AffineAlgebraEquivalence

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecOpenRestriction/RestrictAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecOpenRestriction.InverseImageIso
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Basic

/-!
# The base change of a sheaf of algebras along an open immersion

For an open immersion `j : U ⟶ T` and a sheaf `B` of commutative `𝒪_T`-algebras, the base
change `j⁻¹B ⊗_{j⁻¹𝒪_T} 𝒪_U` is the restriction `W ↦ B(j(W))`.  So it is quasi-coherent if `B` is.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.restrictAlgebra`: the restriction of a sheaf of algebras to `U`.
* `DCAG.AffineAlgebraEquivalence.algebraPullbackIsoRestrictAlgebra`: its isomorphism with the base
  change.

## Main results

* `DCAG.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_of_isOpenImmersion`: the base
  change of a quasi-coherent algebra is quasi-coherent.

## References

* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.RelativeSpec.AlgebraSheaf

universe u

namespace DCAG.AffineAlgebraEquivalence

variable {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j]

/-- The map `𝒪_U ⟶ 𝒪_T|_U` given on sections over `W` by the isomorphism `Γ(U, W) ≅ Γ(T, j(W))`. -/
noncomputable def restrictAlgebraStructureMap :
    U.sheaf ⟶ (j.isOpenEmbedding.sheafPullback CommRingCat.{u}).obj T.sheaf :=
  ⟨{ app := fun W ↦ (j.appIso W.unop).inv
     naturality := fun {_ _} i ↦ j.appIso_inv_naturality i }⟩

/-- The restriction of a sheaf of algebras `B` to an open subscheme, with sections `B(j(W))` over
`W`. -/
noncomputable def restrictAlgebra (B : DCAG.RelativeSpec.AlgebraSheaf.{u} T) :
    DCAG.RelativeSpec.AlgebraSheaf.{u} U :=
  Under.mk (restrictAlgebraStructureMap j ≫
    (j.isOpenEmbedding.sheafPullback CommRingCat.{u}).map B.hom)

/-- The restriction of a quasi-coherent sheaf of algebras to an open subscheme is quasi-coherent. -/
instance isQuasicoherent_restrictAlgebra (B : DCAG.RelativeSpec.AlgebraSheaf.{u} T)
    [DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent B] :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent (restrictAlgebra j B) :=
  Scheme.Modules.isQuasicoherent_restrictFunctor j (underlyingModule B)

/-- The map `𝒪_U ⟶ 𝒪_T|_U` followed by `𝒪_T|_U ⟶ 𝒪_U` is the identity. -/
theorem restrictAlgebraStructureMap_comp_naive :
    restrictAlgebraStructureMap j ≫ naiveInverseImageStructureMap j = 𝟙 U.sheaf := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun V ↦ ?_)
  obtain ⟨W⟩ := V
  exact appIso_inv_comp_naiveInverseImageStructureMap_app j W

/-- The isomorphism between the inverse image along `j` and the restriction `P ↦ (W ↦ P(j(W)))`, by
uniqueness of left adjoints. -/
noncomputable abbrev inverseImageUniq :
    TopCat.Sheaf.pullback CommRingCat.{u} j.base ≅
      j.isOpenEmbedding.sheafPullback CommRingCat.{u} :=
  Adjunction.leftAdjointUniq (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} j.base)
    (naiveInverseImageAdjunction j)

/-- The isomorphism `𝒪_T|_U ≅ j⁻¹𝒪_T` followed by `j⁻¹𝒪_T ⟶ 𝒪_U` is the map `𝒪_T|_U ⟶ 𝒪_U`. -/
theorem inverseImageUniq_inv_comp_inverseImageStructureMap :
    (inverseImageUniq j).inv.app T.sheaf ≫ inverseImageStructureMap j =
      naiveInverseImageStructureMap j := by
  refine Eq.trans (congrArg (fun k ↦ (inverseImageUniq j).inv.app T.sheaf ≫ k)
    (Adjunction.homEquiv_symm_eq_leftAdjointUniq_comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} j.base)
      (naiveInverseImageAdjunction j) (comorphismSheafHom j))) ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k ↦ k ≫ _) ((inverseImageUniq j).inv_hom_id_app T.sheaf)).trans
      (Category.id_comp _))

/-- For an open immersion `j`, the map from `j⁻¹B` to the base change of `B` is an isomorphism. -/
theorem isIso_algebraPullbackMap_app_of_isOpenImmersion
    (B : DCAG.RelativeSpec.AlgebraSheaf.{u} T) : IsIso ((algebraPullbackMap j).app B) :=
  (algebraPullback_isPushout j B).isIso_inl_of_isIso

/-- The isomorphism of `j⁻¹B` with the base change of `B`. -/
noncomputable def algebraPullbackMapIso
    (B : DCAG.RelativeSpec.AlgebraSheaf.{u} T) :
    (TopCat.Sheaf.pullback CommRingCat.{u} j.base).obj B.right ≅
      ((algebraPullback j).obj B).right :=
  @asIso _ _ _ _ _ (isIso_algebraPullbackMap_app_of_isOpenImmersion j B)

/-- The isomorphism of sheaves of rings between the restriction of `B` to `U` and the base change of
`B`. -/
noncomputable def restrictAlgebraRingIso
    (B : DCAG.RelativeSpec.AlgebraSheaf.{u} T) :
    (restrictAlgebra j B).right ≅ ((algebraPullback j).obj B).right :=
  ((inverseImageUniq j).app B.right).symm ≪≫ algebraPullbackMapIso j B

/-- The isomorphism `restrictAlgebraRingIso` is compatible with the maps from `𝒪_U`. -/
theorem restrictAlgebra_hom_comp_restrictAlgebraRingIso
    (B : DCAG.RelativeSpec.AlgebraSheaf.{u} T) :
    (restrictAlgebraStructureMap j ≫
          (j.isOpenEmbedding.sheafPullback CommRingCat.{u}).map B.hom) ≫
        ((inverseImageUniq j).inv.app B.right ≫ (algebraPullbackMap j).app B) =
      ((algebraPullback j).obj B).hom := by
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun k ↦ restrictAlgebraStructureMap j ≫ k)
    (Category.assoc ((j.isOpenEmbedding.sheafPullback CommRingCat.{u}).map B.hom)
      ((inverseImageUniq j).inv.app B.right) ((algebraPullbackMap j).app B)).symm) ?_
  refine Eq.trans (congrArg (fun k ↦ restrictAlgebraStructureMap j ≫
      k ≫ (algebraPullbackMap j).app B) ((inverseImageUniq j).inv.naturality B.hom)) ?_
  refine Eq.trans (congrArg (fun k ↦ restrictAlgebraStructureMap j ≫ k)
    (Category.assoc ((inverseImageUniq j).inv.app T.sheaf)
      ((TopCat.Sheaf.pullback CommRingCat.{u} j.base).map B.hom)
      ((algebraPullbackMap j).app B))) ?_
  refine Eq.trans (congrArg (fun k ↦ restrictAlgebraStructureMap j ≫
      (inverseImageUniq j).inv.app T.sheaf ≫ k) (algebraPullback_isPushout j B).w) ?_
  refine Eq.trans (congrArg (fun k ↦ restrictAlgebraStructureMap j ≫ k)
    (Category.assoc ((inverseImageUniq j).inv.app T.sheaf) (inverseImageStructureMap j)
      ((algebraPullback j).obj B).hom).symm) ?_
  refine Eq.trans (congrArg (fun k ↦ restrictAlgebraStructureMap j ≫
      k ≫ ((algebraPullback j).obj B).hom)
    (inverseImageUniq_inv_comp_inverseImageStructureMap j)) ?_
  refine Eq.trans (Category.assoc (restrictAlgebraStructureMap j)
    (naiveInverseImageStructureMap j) ((algebraPullback j).obj B).hom).symm ?_
  refine Eq.trans (congrArg (fun k ↦ k ≫ ((algebraPullback j).obj B).hom)
    (restrictAlgebraStructureMap_comp_naive j)) ?_
  exact Category.id_comp _

/-- The isomorphism of algebras between the restriction of `B` to `U` and its base change along the
open immersion. -/
noncomputable def algebraPullbackIsoRestrictAlgebra
    (B : DCAG.RelativeSpec.AlgebraSheaf.{u} T) :
    restrictAlgebra j B ≅ (algebraPullback j).obj B :=
  Under.isoMk (restrictAlgebraRingIso j B)
    (restrictAlgebra_hom_comp_restrictAlgebraRingIso j B)

/-- The base change of a quasi-coherent sheaf of algebras along an open immersion is
quasi-coherent.  This is the case of an open immersion of [Stacks, Tag 01LX], part (2). -/
theorem isQuasicoherent_algebraPullback_of_isOpenImmersion
    (B : DCAG.RelativeSpec.AlgebraSheaf.{u} T)
    [DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent B] :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent ((algebraPullback j).obj B) :=
  DCAG.RelativeSpec.AlgebraSheaf.isQuasicoherent_of_iso
    (algebraPullbackIsoRestrictAlgebra j B) (isQuasicoherent_restrictAlgebra j B)

/-- If the base change of `B` along an open immersion is quasi-coherent, so is the restriction of
the module underlying `B`. -/
theorem isQuasicoherent_restrict_underlyingModule
    (B : DCAG.RelativeSpec.AlgebraSheaf.{u} T)
    (h : DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent ((algebraPullback j).obj B)) :
    ((Scheme.Modules.restrictFunctor j).obj (underlyingModule B)).IsQuasicoherent :=
  DCAG.RelativeSpec.AlgebraSheaf.isQuasicoherent_of_iso
    (algebraPullbackIsoRestrictAlgebra j B).symm h

end DCAG.AffineAlgebraEquivalence

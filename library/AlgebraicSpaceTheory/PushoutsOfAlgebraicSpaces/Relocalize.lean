/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/Relocalize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.PointsRelocalized
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.HasCompactification
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact

/-!
# Compactifications and change of the base scheme

Let `g : S ⟶ S'` be a morphism in a big fppf site.  An algebraic space over `S` is one over `S'`.

## Main results

* `AlgebraicGeometry.Space.isOpenImmersion_relocalize_iff`,
  `AlgebraicGeometry.Space.hasCompactification_relocalize_iff`: a morphism over `S` is an open
  immersion, or has a compactification, if and only if this holds over `S'`

## References

* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
* [Stacks Project, Tag 0F4D](https://stacks.math.columbia.edu/tag/0F4D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S S' : Scheme.{u}} {hS : B.Contains S} {hS' : B.Contains S'}

/-- A morphism of presheaves over `S` is an open immersion if and only if it is one over `S'`. -/
theorem isOpenImmersion_relocalize_iff (g : B.obj hS ⟶ B.obj hS')
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    IsOpenImmersion B S' hS' ((OverShriek.relocalizePresheafFunctor g).map f) ↔
      IsOpenImmersion B S hS f :=
  ⟨presheaf_relocalizeMap_of B S S' hS hS' g _ f, Space.presheaf_relocalized B S S' hS hS' g _ f⟩

/-- The extension to `S'` of a morphism `m` over `S` is the morphism which corresponds to it under
the equivalence of presheaves over `S` with presheaves over `S'` and the presheaf of `S`. -/
private theorem relocalizePresheafFunctor_map_eq (g : B.obj hS ⟶ B.obj hS')
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (m : X ⟶ Y)
    (u : (OverShriek.relocalizePresheafFunctor g).obj X ⟶
      (OverShriek.relocalizePresheafFunctor g).obj Y)
    (h : ((smallerBasePresheafEquivalence B S S' hS hS' g).functor.map m).left ≫
        (smallerBasePresheafForgetIso B S S' hS hS' g).hom.app Y =
      (smallerBasePresheafForgetIso B S S' hS hS' g).hom.app X ≫ u) :
    (OverShriek.relocalizePresheafFunctor g).map m = u := by
  rw [← cancel_epi ((smallerBasePresheafForgetIso B S S' hS hS' g).hom.app X),
    ← (smallerBasePresheafForgetIso B S S' hS hS' g).hom.naturality m]
  exact h

/-- A factorization of a morphism `f : X ⟶ Y` over `S` through a presheaf over `S'` comes from one
over `S`, up to an isomorphism. -/
private theorem exists_iso_relocalizePresheafFunctor_obj (g : B.obj hS ⟶ B.obj hS')
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) {X'' : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type u}
    (j' : (OverShriek.relocalizePresheafFunctor g).obj X ⟶ X'')
    (p' : X'' ⟶ (OverShriek.relocalizePresheafFunctor g).obj Y)
    (hjp' : j' ≫ p' = (OverShriek.relocalizePresheafFunctor g).map f) :
    ∃ (Xb : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (j : X ⟶ Xb) (p : Xb ⟶ Y)
      (e : (OverShriek.relocalizePresheafFunctor g).obj Xb ≅ X''),
      (OverShriek.relocalizePresheafFunctor g).map j = j' ≫ e.inv ∧
        (OverShriek.relocalizePresheafFunctor g).map p = e.hom ≫ p' := by
  let E := smallerBasePresheafEquivalence B S S' hS hS' g
  let ψ := smallerBasePresheafForgetIso B S S' hS hS' g
  let Xo : Over (yoneda.obj (Over.mk g)) := Over.mk (p' ≫ ψ.inv.app Y ≫ (E.functor.obj Y).hom)
  let φp : Xo ⟶ E.functor.obj Y := Over.homMk (p' ≫ ψ.inv.app Y)
  have hfψ : ψ.hom.app X ≫ (OverShriek.relocalizePresheafFunctor g).map f =
      (E.functor.map f).left ≫ ψ.hom.app Y := (ψ.hom.naturality f).symm
  let φj : E.functor.obj X ⟶ Xo := Over.homMk (ψ.hom.app X ≫ j') (by
    change (ψ.hom.app X ≫ j') ≫ p' ≫ ψ.inv.app Y ≫ (E.functor.obj Y).hom = _
    rw [Category.assoc, reassoc_of% hjp', reassoc_of% hfψ, Iso.hom_inv_id_app_assoc]
    exact Over.w (E.functor.map f))
  let p : E.inverse.obj Xo ⟶ Y := E.inverse.map φp ≫ E.unitIso.inv.app Y
  let j : X ⟶ E.inverse.obj Xo := E.unitIso.hom.app X ≫ E.inverse.map φj
  have hFp : E.functor.map p = E.counitIso.hom.app Xo ≫ φp := by simp [p]
  have hFj : E.functor.map j = φj ≫ E.counitIso.inv.app Xo := by simp [j]
  let e : (OverShriek.relocalizePresheafFunctor g).obj (E.inverse.obj Xo) ≅ X'' :=
    (ψ.app (E.inverse.obj Xo)).symm ≪≫ (Over.forget _).mapIso (E.counitIso.app Xo)
  refine ⟨E.inverse.obj Xo, j, p, e,
    relocalizePresheafFunctor_map_eq g j _ ?_,
    relocalizePresheafFunctor_map_eq g p _ ?_⟩
  · rw [hFj]
    simp only [e, φj, ψ, Over.comp_left, Over.homMk_left, Iso.trans_inv, Iso.symm_inv,
      Functor.mapIso_inv, Over.forget_map, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [hFp]
  simp only [e, φp, Over.comp_left, Over.homMk_left, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Over.forget_map, Iso.app_hom, Iso.app_inv, Category.assoc]
  exact congrArg (fun t ↦ _ ≫ t) (Category.comp_id p')

/-- A morphism to an algebraic space over `S` has a compactification if and only if it has one over
`S'`. -/
theorem hasCompactification_relocalize_iff (g : B.obj hS ⟶ B.obj hS')
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    HasCompactification B S' hS' ((OverShriek.relocalizePresheafFunctor g).map f) ↔
      HasCompactification B S hS f := by
  constructor
  · rintro ⟨X'', j', p', hX'', hj', hj'qc, hp', hjp'⟩
    have := relocalizePresheaf_faithful g
    obtain ⟨Xb, j, p, e, hj, hp⟩ := exists_iso_relocalizePresheafFunctor_obj g f j' p' hjp'
    have hXb : IsAlgebraicSpace B S hS Xb :=
      (isAlgebraicSpace_viewOver_iff B S S' hS hS' g Xb).1
        (isAlgebraicSpace_of_iso B S' hS' e.symm hX'')
    refine ⟨Xb, j, p, hXb, (isOpenImmersion_relocalize_iff g j).1 ?_,
      (isQuasiCompact_relocalize_iff B S hS S' hS' g j).1 ?_,
      (isProper_relocalize_iff B S hS S' hS' g hXb hY p).1 ?_,
      (OverShriek.relocalizePresheafFunctor g).map_injective ?_⟩
    · rw [hj]
      exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hj'
    · rw [hj]
      exact (isQuasiCompact_comp_isIso_iff B S' hS' j' e.inv).2 hj'qc
    · rw [hp]
      exact (isProper_isIso_comp_iff B S' hS' e.hom p').2 hp'
    · rw [Functor.map_comp, hj, hp, Category.assoc, Iso.inv_hom_id_assoc, hjp']
  · rintro ⟨X'', j, p, hX'', hj, hjqc, hp, rfl⟩
    exact ⟨_, _, _, isAlgebraicSpace_viewOver B S S' hS hS' g X'' hX'',
      (isOpenImmersion_relocalize_iff g j).2 hj,
      (isQuasiCompact_relocalize_iff B S hS S' hS' g j).2 hjqc,
      (isProper_relocalize_iff B S hS S' hS' g hX'' hY p).2 hp, (Functor.map_comp _ j p).symm⟩

end AlgebraicGeometry.Space

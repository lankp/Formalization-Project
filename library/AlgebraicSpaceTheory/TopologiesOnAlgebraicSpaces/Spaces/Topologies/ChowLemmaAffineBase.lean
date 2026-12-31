/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/PhCoveringProperSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Induction
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints

/-!
# Chow's lemma over an affine scheme of the site

Chow's lemma for an algebraic space that is proper over an affine scheme over a base scheme `S`,
with all morphisms over `S`.

## Main results

* `AlgebraicGeometry.Space.exists_isProper_isSurjective_isHQuasiProjective_of_isProper`:
  an algebraic space that is proper over an affine scheme is the image of a proper surjective
  morphism from a scheme that is H-quasi-projective over an affine scheme.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 089J
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An algebraic space over `S` with a morphism to the presheaf represented by `S'` over `S` comes
from an algebraic space over `S'`. -/
private theorem exists_relocalize_iso (S' : Scheme.{u}) (hS' : B.Contains S')
    (g : B.obj hS' ⟶ B.obj hS) {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hQ : IsAlgebraicSpace B S hS Q) (q : Q ⟶ yoneda.obj (Over.mk g)) :
    ∃ (P : AlgebraicSpaces B S' hS') (e : (OverShriek.relocalizePresheafFunctor g).obj P.1 ≅ Q),
      e.hom ≫ q = OverShriek.relocalizeToYoneda g P.1 := by
  let E := spacesOverSmallerBaseEquivalence B S' S hS' hS g
  let P : AlgebraicSpaces B S' hS' := E.inverse.obj ⟨Over.mk q, hQ⟩
  let c := (ObjectProperty.ι _).mapIso (E.counitIso.app ⟨Over.mk q, hQ⟩)
  refine ⟨P, ((spacesOverSmallerBaseFunctorForgetIso B S' S hS' hS g).app P).symm ≪≫
    (Over.forget _).mapIso c, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w c.hom)).trans ?_)
  exact relocalizeToYoneda_eq B S' S hS' hS g P

/-- An algebraic space over `S'` is proper over `S'` if its extension to `S` is proper over `S'`. -/
private theorem isProper_toYonedaId_of_relocalize (S' : Scheme.{u}) (hS' : B.Contains S')
    (g : B.obj hS' ⟶ B.obj hS) (P : AlgebraicSpaces B S' hS')
    (h : IsProper B S hS (OverShriek.relocalizeToYoneda g P.1)) :
    IsProper B S' hS' (toYonedaId B S' hS' P.1) := by
  have := isIso_relocalizeToYoneda_yonedaId B S' S hS' hS g
  refine (isProper_relocalize_iff B S' hS' S hS g P.2 (isAlgebraicSpace_yoneda B S' hS' _) _).mp ?_
  refine (isProper_comp_isIso_iff B S hS _ (OverShriek.relocalizeToYoneda g _)).mp ?_
  rwa [relocalizeToYoneda_naturality B S' S hS' hS g]

/-- Chow's lemma for an algebraic space that is proper over the spectrum of a ring, over a base
`S`. -/
private theorem exists_schemeCover_of_isProper_toSpec (A : CommRingCat.{u})
    (hA : B.Contains (Spec A))
    (g : B.obj hA ⟶ B.obj hS) {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : IsAlgebraicSpace B S hS Q)
    (q : Q ⟶ yoneda.obj (Over.mk g)) (hq : IsProper B S hS q) :
    ∃ (V : BigFppfOver B S hS) (ρ : yoneda.obj V ⟶ Q),
      IsProper B S hS ρ ∧ IsSurjective B S hS ρ ∧
        ∃ (T : Scheme.{u}) (t : (BigFppfOver.toScheme B S hS).obj V ⟶ T),
          IsAffine T ∧ IsHQuasiProjective t := by
  obtain ⟨P, e, he⟩ := exists_relocalize_iso B S hS (Spec A) hA g hQ q
  have hP := isProper_toYonedaId_of_relocalize B S hS (Spec A) hA g P <| by
    rw [← he]
    exact (isProper_isIso_comp_iff B S hS e.hom q).mpr hq
  obtain ⟨V, p, hp, hps, hpq⟩ :=
    hasChowSchemeCover_of_isSeparated_isFiniteType B A hA P.1 P.2 _ hP.1 hP.2.1
  let i := relocalizedYonedaIso B (B.obj hA) (B.obj hS) g V
  let r := (OverShriek.relocalizePresheafFunctor g).map p
  have hr : IsProper B S hS r :=
    (isProper_relocalize_iff B (Spec A) hA S hS g (isAlgebraicSpace_yoneda B _ hA V) P.2 p).mpr hp
  exact ⟨(Over.map g).obj V, i.inv ≫ r ≫ e.hom,
    (isProper_isIso_comp_iff B S hS i.inv _).mpr ((isProper_comp_isIso_iff B S hS r e.hom).mpr hr),
    isSurjective_comp B S hS (isSurjective_of_isIso B S hS i.inv) (isSurjective_comp B S hS
      (isSurjective_relocalize B (Spec A) hA S hS g p hps) (isSurjective_of_isIso B S hS e.hom)),
    Spec A, B.inclusion.map V.hom, inferInstance, hpq⟩

/-- An algebraic space `Q` over `S` that is proper over an affine scheme `U` over `S` admits a
proper surjective morphism from a scheme over `S` that is H-quasi-projective over an affine scheme.
This is [Stacks, Tag 089J] for a proper morphism to an affine scheme, with all morphisms over `S`.
-/
theorem exists_isProper_isSurjective_isHQuasiProjective_of_isProper
    (U : BigFppfOver B S hS)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : IsAlgebraicSpace B S hS Q)
    (q : Q ⟶ yoneda.obj U) (hq : IsProper B S hS q) :
    ∃ (V : BigFppfOver B S hS) (ρ : yoneda.obj V ⟶ Q),
      IsProper B S hS ρ ∧ IsSurjective B S hS ρ ∧
        ∃ (T : Scheme.{u}) (t : (BigFppfOver.toScheme B S hS).obj V ⟶ T),
          IsAffine T ∧ IsHQuasiProjective t := by
  let e : Spec Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) ≅ (BigFppfOver.toScheme B S hS).obj U :=
    ((BigFppfOver.toScheme B S hS).obj U).isoSpec.symm
  have hA : B.Contains (Spec Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :=
    (Scheme.size_congr e).trans_lt U.left.property
  let i : B.obj hA ≅ U.left := B.inclusion.preimageIso e
  let j : U ≅ Over.mk (i.hom ≫ U.hom) := (Over.isoMk i rfl).symm
  exact exists_schemeCover_of_isProper_toSpec B S hS _ hA (i.hom ≫ U.hom) hQ
    (q ≫ (yoneda.mapIso j).hom) ((isProper_comp_isIso_iff B S hS q _).mpr hq)

end AlgebraicGeometry.Space

end

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.TorLocus.ProjectiveCoproducts
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPushforwardCoproductQuasicoherent
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.NoetherianDerivedEquivalence

/-!
# Direct images along flat morphisms and `(-)^×`

For a cartesian square `W = X ×_Z Y` with `v : Y ⟶ Z` flat, flat base change for the direct image
gives `Lv^* ∘ Rg_* ≅ Rf_* ∘ Lu^*` on `D_qc`, and the uniqueness of right adjoints gives
`g^× ∘ Rv_* ≅ Ru_* ∘ f^×`.

## Main definitions

* `FourierMukai.Duality.pushQcPullQcIso`: `Lv^* ∘ Rg_* ≅ Rf_* ∘ Lu^*`.
* `FourierMukai.Duality.pushQcUpperTimesIso`: `g^× ∘ Rv_* ≅ Ru_* ∘ f^×`.

## Main results

* `FourierMukai.Duality.isPerfect_of_isIso`: an isomorphism is perfect.
* `FourierMukai.Duality.preservesColimit_comp_of_preservesColimit`: if `F` and
  `F ⋙ H` preserve the colimit of `K`, then `H` preserves the colimit of `K ⋙ F`.

## References

* [Stacks, Tag 08IR]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

section BaseChange

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **Flat base change for the direct image on `D_qc`** (Stacks 08IR): for a cartesian square
`W = X ×_Z Y` with `v` flat, `Lv^* ∘ Rg_* ≅ Rf_* ∘ Lu^*` (AxiomMath's
`quasicoherentDerivedBaseChange`, invertible for Tor independent squares). -/
def pushQcPullQcIso (sq : IsPullback u f g v) (hgqc : IsQuasiCompact B S hS g.hom)
    (hgqs : IsQuasiSeparated B S hS g.hom) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (hvf : IsFlat B S hS v.hom) :
    pushQc g hgqc hgqs ⋙ pullQc v ≅ pullQc u ⋙ pushQc f hfqc hfqs :=
  @asIso _ _ _ _ (quasicoherentDerivedBaseChange g v f u sq.w hgqc hgqs hfqc hfqs)
    (isIso_quasicoherentDerivedBaseChange _ _ _ _ _ _ _ _ _ fun K =>
      isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g v f u sq hgqc hgqs
        (torIndependent_of_isFlat g hvf) K.obj K.property)

/-- **`(-)^×` commutes with flat direct images**: for a cartesian square `W = X ×_Z Y` with `v`
flat, `g^× ∘ Rv_* ≅ Ru_* ∘ f^×`, the conjugate of `pushQcPullQcIso` (uniqueness of right
adjoints). -/
def pushQcUpperTimesIso (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g) (hf : IsQcqsHom hZ f)
    (hvqc : IsQuasiCompact B S hS v.hom) (hvqs : IsQuasiSeparated B S hS v.hom)
    (huqc : IsQuasiCompact B S hS u.hom) (huqs : IsQuasiSeparated B S hS u.hom)
    (hvf : IsFlat B S hS v.hom) :
    pushQc v hvqc hvqs ⋙ upperTimes g hg ≅ upperTimes f hf ⋙ pushQc u huqc huqs :=
  (((upperTimesAdj g hg).comp
      (quasicoherentDerivedModuleAdjunction B S hS v hvqc hvqs)).ofNatIsoLeft
    (pushQcPullQcIso sq hg.qc hg.qs hf.qc hf.qs hvf)).rightAdjointUniq
    ((quasicoherentDerivedModuleAdjunction B S hS u huqc huqs).comp (upperTimesAdj f hf))

end BaseChange

/-- An isomorphism of algebraic spaces is perfect (it is étale). -/
theorem isPerfect_of_isIso {X Y : AlgebraicSpaces B S hS} (e : X ⟶ Y) [IsIso e.hom] :
    Space.IsPerfect B S hS e.hom :=
  isPerfect_of_isFlat_of_isLocallyOfFinitePresentation e
    (isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS e.hom))
    (isLocallyOfFinitePresentation_of_isEtale B S hS (isEtale_of_isIso B S hS e.hom))

/-- If `F` and `F ⋙ H` preserve the colimit of `K`, which exists, then `H` preserves the colimit of
`K ⋙ F`. -/
theorem preservesColimit_comp_of_preservesColimit {C D E : Type*} [Category C] [Category D]
    [Category E] {I : Type*} [Category I] (K : I ⥤ C) (F : C ⥤ D) (H : D ⥤ E) [HasColimit K]
    [PreservesColimit K F] [PreservesColimit K (F ⋙ H)] : PreservesColimit (K ⋙ F) H :=
  preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves F (colimit.isColimit K))
    (isColimitOfPreserves (F ⋙ H) (colimit.isColimit K))

end FourierMukai.Duality

#print axioms FourierMukai.Duality.pushQcPullQcIso
#print axioms FourierMukai.Duality.pushQcUpperTimesIso
#print axioms FourierMukai.Duality.preservesColimit_comp_of_preservesColimit

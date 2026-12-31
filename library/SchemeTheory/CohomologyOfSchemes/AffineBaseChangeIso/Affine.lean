/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.Units
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Corner
public import SchemeTheory.ConstructionsOfSchemes.AffineBaseChangeIso.PushoutComparison
public import SchemeTheory.Schemes.AffineBaseChangeIso.AffineSections

/-!
# Base change of direct images for affine schemes

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_affine`: the base change
  morphism of a cartesian square of affine schemes is an isomorphism on every quasi-coherent module.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.TwoSquare
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChangeIso

/-! ### The square of spectra of a pushout square of rings -/

section Spectra

variable {A B A' B' : CommRingCat.{u}} {pb : A ⟶ B} {qa : A ⟶ A'} {qb : B ⟶ B'} {pb' : A' ⟶ B'}

/-- A commutative square of rings gives a commutative square of spectra. -/
lemma specSquareOfRingSquare (hw : pb ≫ qb = qa ≫ pb') :
    Spec.map qb ≫ Spec.map pb = Spec.map pb' ≫ Spec.map qa := by
  rw [← Spec.map_comp, ← Spec.map_comp, hw]

/-- The base change morphism of the square of spectra of a pushout of rings is an isomorphism on
every quasi-coherent module. -/
theorem isIso_baseChangeNatTrans_specSquare (hsq : IsPushout pb qa qb pb')
    (F : (Spec B).Modules) [F.IsQuasicoherent] :
    IsIso ((AffinePushforward.baseChangeNatTrans (specSquareOfRingSquare hsq.w)).app F) := by
  have hsrc : ((Scheme.Modules.pushforward (Spec.map pb) ⋙
      Scheme.Modules.pullback (Spec.map qa)).obj F).IsQuasicoherent :=
    SectionsColimit.isQuasicoherent_pullback_specMap qa _
  have htgt : ((Scheme.Modules.pullback (Spec.map qb) ⋙
      Scheme.Modules.pushforward (Spec.map pb')).obj F).IsQuasicoherent :=
    AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom (Spec.map pb') _
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_moduleSpecΓ _ ?_
  refine isIso_of_isPushout hsq
    (u := (pushforwardΓIso A B pb).inv.app F ≫
      pullbackΓUnit qa ((Scheme.Modules.pushforward (Spec.map pb)).obj F))
    (isIso_transposeExtend_comp qa _ _ (isIso_transposeExtend_pullbackΓUnit qa _))
    (v := pullbackΓUnit qb F) (isIso_transposeExtend_pullbackΓUnit qb F)
    ((pushforwardΓIso A' B' pb').app ((Scheme.Modules.pullback (Spec.map qb)).obj F)) _
    fun x => ?_
  exact congr($(AffineBaseChange.app_top_unit_comp_baseChangeNatTrans
    (specSquareOfRingSquare hsq.w) F).hom x)

end Spectra

/-! ### The all-affine case -/

section Affine

variable {Y' Y T' T : Scheme.{u}} {q' : Y' ⟶ Y} {p' : Y' ⟶ T'} {p : Y ⟶ T} {q : T' ⟶ T}

/-- A cartesian square of affine schemes gives a commutative square of spectra of global sections.
-/
lemma specSquare (hq : IsPullback q' p' p q) [IsAffine Y] [IsAffine T'] [IsAffine T] :
    Spec.map q'.appTop ≫ Spec.map p.appTop = Spec.map p'.appTop ≫ Spec.map q.appTop :=
  specSquareOfRingSquare (isPushout_appTop_of_isPullback hq).w

/-- The base change morphism of a cartesian square of affine schemes is an isomorphism on `G` if
that of the square of spectra is one on the inverse image of `G`. -/
theorem isIso_of_isIso_specSquare (hq : IsPullback q' p' p q) [IsAffine Y'] [IsAffine Y]
    [IsAffine T'] [IsAffine T] (G : Y.Modules)
    (H : IsIso ((AffinePushforward.baseChangeNatTrans (specSquare hq)).app
      ((Scheme.Modules.pullback Y.isoSpec.inv).obj G))) :
    IsIso ((AffinePushforward.baseChangeNatTrans hq.w).app G) :=
  isIso_baseChangeNatTrans_of_cornerIso hq.w (specSquare hq)
    (a := Y'.isoSpec.hom) (b := Y.isoSpec.inv) (c := T'.isoSpec.hom) (d := T.isoSpec.inv)
    (Scheme.isoSpec_hom_naturality p') (Scheme.isoSpec_inv_naturality p).symm
    (by rw [Scheme.isoSpec_hom_naturality]; simp)
    (by rw [Scheme.isoSpec_hom_naturality]; simp) G H

/-- For a cartesian square of affine schemes, the base change morphism `q^* p_* G ⟶ p'_* q'^* G` is
an isomorphism on every quasi-coherent module `G`. -/
theorem isIso_baseChangeNatTrans_of_affine (hq : IsPullback q' p' p q) [IsAffine Y']
    [IsAffine Y] [IsAffine T'] [IsAffine T] (G : Y.Modules) [G.IsQuasicoherent] :
    IsIso ((AffinePushforward.baseChangeNatTrans hq.w).app G) := by
  have hqc : ((Scheme.Modules.pullback Y.isoSpec.inv).obj G).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback _ G
  exact isIso_of_isIso_specSquare hq G
    (isIso_baseChangeNatTrans_specSquare (isPushout_appTop_of_isPullback hq) _)

end Affine

end DCAG.AlgebraicGeometry.AffineBaseChangeIso

end

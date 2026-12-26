/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.Nagata
import FourierMukai.Duality.TorLocus.TorDimensionLocus

/-!
# The map `ρ(f,g)` for `f` of finite Tor-dimension

For composable 1-morphisms `f : Z ⟶ Y`, `g : Y ⟶ X` of `(Sp/S)_{Noeth,sep,fp}` with `f` of finite
Tor-dimension, `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` is an isomorphism ([GL26, Lemma 2.21], case (1);
[Nee23, Proposition 9.12 (i)]).

The constituents of `ρ` (`rho`, `FourierMukai/Duality/Rho.lean`) are isomorphisms, except for the
restriction to `Z` of the base change map of the cartesian square `(u', p', p₃, j₂)`.  As `Z` is
open in `U'` and `f` is the restriction of `p'` to it, that one is an isomorphism by [Nee23, Theorem
6.10].

## Main results

* `FourierMukai.Duality.isIso_rho_app_of_hasFiniteTorDimension`

## References

* [GL26, Lemma 2.21]
* [Nee23, Theorem 6.10, Proposition 9.12]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality


universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X}

/-- **Lemma 2.21, case (1)** (`lem:neeman186`; [Nee23, Proposition 9.12 (i)]): for `X`, `Y`
Noetherian and `f : Z ⟶ Y` of finite tor-dimension, and every datum `D` of compactifications
defining `ρ(f,g)`, the map `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` is an isomorphism on all of `D_qc(X)`.

Source statement ([GL26]): Let `f : Z ⟶ Y` and `g : Y ⟶ X` be a pair of composable 1-morphisms in
`(Sp/S)_{Noeth,sep,fp}`.  Then the morphism `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` is an isomorphism if
[…] `f` is of finite tor-dimension (e.g. flat).

Source statement ([Nee23]): Let `X ⟶ Y ⟶ Z` be composable 1-morphisms in `S_e`.  The map
`ρ(f, g) : (gf)^! ⟶ f^!g^!` is an isomorphism if […] `f` is of finite Tor-dimension.

[GL26] takes `f` and `g` in `(Sp/S)_{Noeth,sep,fp}`.  That `Z` is Noetherian and that `f` is of
finite presentation is not needed.

For quasi-compact quasi-separated spaces finite tor-dimension is the notion of [GL26,
Remark 4.2 (4)], by
`FourierMukai.RelativelyPerfect.hasGlobalFiniteTorDimension_iff_hasFiniteTorDimension`. -/
@[paper GL26 "lem:neeman186" "(1)", paper Nee23 "9.12" "(i), Noetherian algebraic spaces"]
theorem isIso_rho_app_of_hasFiniteTorDimension (D : RhoData f g) (hXN : IsNoetherian B S hS hZ X.1)
    (hYN : IsNoetherian B S hS hZ Y.1) (hftd : HasFiniteTorDimension f)
    (E : (AlgebraicSpace.Dqc X).FullSubcategory) : IsIso ((rho D hXN hYN).app E) := by
  have hF := D.facts hXN hYN
  have hp₂ := pQcqs hZ D.c₂ hXN.1 hXN.2.1
  have hp₃ : IsQcqsHom hZ D.c₃.p := isQcqsHom_of_qcqs hZ _ hF.2.2.1.1 hF.2.2.1.2.1 hF.2.1.2.1
  have hj₂f : IsFlat B S hS D.c₂.j.hom :=
    isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS D.c₂.isOpenImmersion_j)
  have hw : IsOpenImmersion B S hS (D.c₁.j ≫ D.i).hom :=
    isOpenImmersion_comp B S hS _ _ D.c₁.isOpenImmersion_j hF.2.2.2.2.2.2.1
  have hwp : (D.c₁.j ≫ D.i) ≫ pullback.snd D.c₃.p D.c₂.j = f := by
    rw [Category.assoc, pullback.lift_snd, D.c₁.fac]
  have hγ := (baseChange_of_isOpenImmersion (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃
    D.c₃.isProper_p hF.2.1 hYN hj₂f _ hw (by rwa [hwp])).1 ((upperTimes D.c₂.p hp₂).obj E)
  have hγ' := (NatIso.isIso_map_iff (quasicoherentDerivedModulePullbackCompIso D.c₁.j D.i)
    _).2 hγ
  simp only [rho, rhoOfIso]
  refine IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' ?_ (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)))
  exact hγ'

end FourierMukai.Duality

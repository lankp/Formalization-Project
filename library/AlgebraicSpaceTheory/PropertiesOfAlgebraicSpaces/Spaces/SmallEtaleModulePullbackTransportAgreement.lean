/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackTransportAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.SmallEtaleDerivedPullbackCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.Categories.Adjunction.BaseChangeSquareMates
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackTensorSections

/-!
# The two compositors of the inverse image of modules on algebraic spaces agree

The inverse image of `𝒪`-modules along a composite `f ≫ g` of morphisms of algebraic spaces is
compared with the composite of the inverse images in two ways: through the composition comparison
of Stacks 03LU, `AlgebraicGeometry.Space.modulePullbackCompIso`, carried by the pullback datum
`AlgebraicGeometry.Space.toposPullbackData`; and through the compositor of the morphisms of small
étale ringed topoi followed by the transport `AlgebraicGeometry.Space.pullbackModulesCompTransport`
along the 2-isomorphism comparing their composite with the morphism of ringed topoi of `f ≫ g`.
This file shows the two agree, and deduces that the two compositors of the derived pullback built
from them agree as well.

## Main results

* `AlgebraicGeometry.Space.pullbackModulesCompIso_inv_comp_pullbackModulesCompTransport_hom`: the
  underived compositors agree.
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

/-! ### Comparing two compositors of left adjoints through their conjugates -/

namespace DCAG.CategoryTheory

/-- Two compositors of left adjoints agree once their conjugates do. Let `L_f ⊣ P_f`, `L_g ⊣ P_g`,
`L_c ⊣ P_c` and `L_{fg} ⊣ P_{fg}` be adjunctions, compared with a second family `L'_f ⊣ R_f`,
`L'_g ⊣ R_g`, `L'_{fg} ⊣ R_{fg}` along isomorphisms `ε` of the left adjoints whose conjugates are
the transports along equations `P = R` of the right adjoints. Let `γ : L_c ≅ L_g ⋙ L_f` and
`T : L_c ≅ L_{fg}` have conjugates `δ` and `τ`. If the comparison `μ : R_f ⋙ R_g ≅ R_{fg}` of the
second family is `δ⁻¹` followed by `τ` up to the transports, then the comparison `γ⁻¹ ≫ T` of the
first family is any comparison `M` of the second family whose conjugate is `μ⁻¹`, read through the
`ε`. -/
theorem inv_comp_hom_eq_whisker_comp_comp_inv_of_conjugateEquiv
    {CX CY CZ : Type*} [Category CX] [Category CY] [Category CZ]
    {Lf Lf' : CY ⥤ CX} {Pf Rf : CX ⥤ CY} {Lg Lg' : CZ ⥤ CY} {Pg Rg : CY ⥤ CZ}
    {Lc Lfg Lfg' : CZ ⥤ CX} {Pc Pfg Rfg : CX ⥤ CZ}
    (Af : Lf ⊣ Pf) (Ag : Lg ⊣ Pg) (Ac : Lc ⊣ Pc) (Afg : Lfg ⊣ Pfg)
    (Af' : Lf' ⊣ Rf) (Ag' : Lg' ⊣ Rg) (Afg' : Lfg' ⊣ Rfg)
    (pf : Pf = Rf) (pg : Pg = Rg) (pfg : Pfg = Rfg)
    (εf : Lf ≅ Lf') (εg : Lg ≅ Lg') (εfg : Lfg ≅ Lfg')
    (hεf : conjugateEquiv Af' Af εf.hom = eqToHom pf.symm)
    (hεg : conjugateEquiv Ag' Ag εg.hom = eqToHom pg.symm)
    (hεfg : conjugateEquiv Afg' Afg εfg.hom = eqToHom pfg.symm)
    (γ : Lc ≅ Lg ⋙ Lf) (δ : Pc ≅ Pf ⋙ Pg) (hγ : conjugateEquiv Ac (Ag.comp Af) γ.inv = δ.hom)
    (T : Lc ≅ Lfg) (τ : Pc ≅ Pfg) (hT : conjugateEquiv Afg Ac T.hom = τ.inv)
    (m : Rf ⋙ Rg = Pf ⋙ Pg) (μ : Rf ⋙ Rg ≅ Rfg)
    (hμ : μ = eqToIso m ≪≫ δ.symm ≪≫ τ ≪≫ eqToIso pfg)
    (M : Lg' ⋙ Lf' ⟶ Lfg') (hM : conjugateEquiv Afg' (Ag'.comp Af') M = μ.inv) :
    γ.inv ≫ T.hom =
      ((Functor.whiskerLeft Lg εf.hom ≫ Functor.whiskerRight εg.hom Lf') ≫ M) ≫ εfg.inv := by
  subst hμ pf pg pfg
  have hL : conjugateEquiv Afg (Ag.comp Af) (γ.inv ≫ T.hom) = τ.inv ≫ δ.hom := by
    rw [← conjugateEquiv_comp Afg Ac (Ag.comp Af), hT, hγ]
  have hεfg' : conjugateEquiv Afg Afg' εfg.inv = 𝟙 _ := by
    have h := conjugateEquiv_comp Afg Afg' Afg εfg.inv εfg.hom
    rwa [hεfg, eqToHom_refl, Category.comp_id, Iso.hom_inv_id, conjugateEquiv_id] at h
  have hR : conjugateEquiv Afg (Ag.comp Af)
      (((Functor.whiskerLeft Lg εf.hom ≫ Functor.whiskerRight εg.hom Lf') ≫ M) ≫ εfg.inv) =
      τ.inv ≫ δ.hom := by
    rw [← conjugateEquiv_comp Afg Afg' (Ag.comp Af),
      ← conjugateEquiv_comp Afg' (Ag'.comp Af') (Ag.comp Af),
      ← conjugateEquiv_comp (Ag'.comp Af') (Ag.comp Af') (Ag.comp Af),
      conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft, hεf, hεg,
      hM, hεfg']
    simp
  exact (conjugateEquiv Afg (Ag.comp Af)).injective (hL.trans hR.symm)

end DCAG.CategoryTheory

namespace CategoryTheory.PullbackData

/-- The inverse of the composition comparison of a transported pullback pseudofunctor datum,
written out. -/
theorem transport_compIso_inv {A : Type*} [Category A] {M : A → Type*} [∀ a, Category (M a)]
    (P' : PullbackData A M) (pull' : ∀ {a b : A}, (a ⟶ b) → (M b ⥤ M a))
    (ε : ∀ {a b : A} (f : a ⟶ b), pull' f ≅ P'.pull f) {a b d : A} (f : a ⟶ b) (g : b ⟶ d) :
    ((transport P' pull' ε).compIso f g).inv =
      ((Functor.whiskerLeft (pull' g) (ε f).hom ≫ Functor.whiskerRight (ε g).hom (P'.pull f)) ≫
        (P'.compIso f g).inv) ≫ (ε (f ≫ g)).inv :=
  rfl

end CategoryTheory.PullbackData

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y Z : AlgebraicSpaces B S hS}
  (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The adjunction of the inverse image and the direct image of modules of the morphism of small
étale ringed topoi of `f`. -/
abbrev toposModulesAdj (h : X ⟶ Y) :=
  RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS h)

/-- The conjugate of the transport `pullbackModulesCompTransport` is the inverse of the transport
of the direct images. -/
theorem conjugateEquiv_pullbackModulesCompTransport_hom :
    conjugateEquiv (toposModulesAdj B S hS (f ≫ g))
        (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHomComp B S hS f g))
        (pullbackModulesCompTransport B S hS f g).hom =
      (pushforwardModulesCompTransport B S hS f g).inv :=
  DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom' _ _ _

/-- The conjugate of the identification of the two spellings of the inverse image of modules
along `h` is the transport along the equation of the two spellings of the direct image. -/
theorem conjugateEquiv_toposPullbackModulesIso_hom (h : X ⟶ Y) :
    conjugateEquiv (modulePullbackAdjunction B S hS h) (toposModulesAdj B S hS h)
        (toposPullbackModulesIso h).hom =
      eqToHom (pushforwardModules_eq_modulePushforward B S hS h).symm := by
  have e : toposPullbackModulesIso h = pullbackModulesIsoModulePullback B S hS h :=
    (pullbackModulesIsoModulePullback_eq_eqToIso h).symm
  rw [e]
  exact (DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom' _ _ _).trans
    (congrArg Iso.inv (pushforwardModulesIsoModulePushforward_eq_eqToIso B S hS h))

/-- The two compositors of the inverse image of modules agree: the inverse of the compositor of the
morphisms of small étale ringed topoi of `f` and `g`, followed by the transport
`AlgebraicGeometry.Space.pullbackModulesCompTransport` along the 2-isomorphism comparing their
composite with the morphism of ringed topoi of `f ≫ g`, is the composition comparison of the
pullback datum `AlgebraicGeometry.Space.toposPullbackData`, that is, the composition comparison of
Stacks 03LU read in the spelling the derived pullback is built from. -/
theorem pullbackModulesCompIso_inv_comp_pullbackModulesCompTransport_hom :
    (RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f)
        (smallEtaleRingedToposHom B S hS g)).inv ≫ (pullbackModulesCompTransport B S hS f g).hom =
      ((toposPullbackData B S hS).compIso f g).inv := by
  have hμ : modulePushforwardCompIso B S hS f g =
      eqToIso (modulePushforward_comp_eq B S hS f g) ≪≫
        (RingedToposHom.pushforwardModulesCompIso (smallEtaleRingedToposHom B S hS f)
          (smallEtaleRingedToposHom B S hS g)).symm ≪≫
        pushforwardModulesCompTransport B S hS f g ≪≫
        eqToIso (pushforwardModules_eq_modulePushforward B S hS (f ≫ g)) := rfl
  have key := DCAG.CategoryTheory.inv_comp_hom_eq_whisker_comp_comp_inv_of_conjugateEquiv
    (toposModulesAdj B S hS f) (toposModulesAdj B S hS g)
    (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHomComp B S hS f g))
    (toposModulesAdj B S hS (f ≫ g))
    (Lf' := (toposModulePullbackData B S hS).pull f)
    (Lg' := (toposModulePullbackData B S hS).pull g)
    (Lfg' := (toposModulePullbackData B S hS).pull (f ≫ g))
    (modulePullbackAdjunction B S hS f) (modulePullbackAdjunction B S hS g)
    (modulePullbackAdjunction B S hS (f ≫ g))
    (pushforwardModules_eq_modulePushforward B S hS f)
    (pushforwardModules_eq_modulePushforward B S hS g)
    (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
    (toposPullbackModulesIso f) (toposPullbackModulesIso g) (toposPullbackModulesIso (f ≫ g))
    (conjugateEquiv_toposPullbackModulesIso_hom B S hS f)
    (conjugateEquiv_toposPullbackModulesIso_hom B S hS g)
    (conjugateEquiv_toposPullbackModulesIso_hom B S hS (f ≫ g))
    (RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g))
    (RingedToposHom.pushforwardModulesCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g))
    (RingedToposHom.conjugateEquiv_pullbackModulesCompIso_inv (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g))
    (pullbackModulesCompTransport B S hS f g) (pushforwardModulesCompTransport B S hS f g)
    (conjugateEquiv_pullbackModulesCompTransport_hom B S hS f g)
    (modulePushforward_comp_eq B S hS f g) (modulePushforwardCompIso B S hS f g) hμ
    ((toposModulePullbackData B S hS).compIso f g).inv
    (DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom _ _ _)
  exact key.trans (PullbackData.transport_compIso_inv _ _ _ f g).symm

/-- The inverse image of modules along the composite of the morphisms of small étale ringed topoi
of `f` and `g` is additive. -/
instance pullbackModules_smallEtaleRingedToposHomComp_additive :
    (smallEtaleRingedToposHomComp B S hS f g).toModulesHom.pullbackModules.Additive :=
  RingedToposHom.pullbackModules_additive (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHomComp B S hS f g)

end AlgebraicGeometry.Space

end

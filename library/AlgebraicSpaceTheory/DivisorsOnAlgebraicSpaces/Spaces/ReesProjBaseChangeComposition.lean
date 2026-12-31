/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ReesProjBaseChangeComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupRelativeProj
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeComposition

/-!
# Base change of the relative `Proj` of a Rees algebra along a composite

## Main results

* `DCAG.Blowup.reesSituationBaseChange_id`: the base change morphism along the identity is the
  identity.
* `DCAG.Blowup.reesSituationBaseChange_comp`: the base change morphism along a composite of flat
  morphisms is the composite of the base change morphisms.

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 01OF](https://stacks.math.columbia.edu/tag/01OF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.ModuleLimits

universe u

namespace DCAG.Blowup

/-! ### The comparison of Rees algebras on sections -/

/-- The comparison of the inverse image of the Rees algebra of `I` with the Rees algebra of
`I.comap g` takes the section over `W ⊆ g⁻¹(V)` given by `a` over `V` to the pullback of `a`, as a
function. -/
theorem reesPieceAmbient_reesGradedPullbackHom_pullbackSection_le {Z X : Scheme.{u}} (g : Z ⟶ X)
    (I : X.IdealSheafData) (n : ℤ) (V : X.Opens) (W : Z.Opens) (hW : W ≤ g ⁻¹ᵁ V)
    (a : (reesPiece I n).val.obj (op V)) :
    reesPieceAmbient (I.comap g) n W
        (((reesGradedPullbackHom g I).app n).val.app (op W)
          (Scheme.Modules.pullbackSection g (reesPiece I n) V W hW a))
      = (g.appLE V W hW) (reesPieceAmbient I n V a) := by
  have key : ((reesGradedPullbackHom g I).app n).val.app (op W)
        (Scheme.Modules.pullbackSection g (reesPiece I n) V W hW a)
      = (reesPiece (I.comap g) n).val.map (homOfLE hW).op
          (((reesGradedPullbackHom g I).app n).val.app (op (g ⁻¹ᵁ V))
            (Scheme.Modules.pullbackSection g (reesPiece I n) V (g ⁻¹ᵁ V) le_rfl a)) := by
    rw [← pullbackSection_shrink g (reesPiece I n) V (g ⁻¹ᵁ V) W le_rfl hW hW a]
    exact PresheafOfModules.naturality_apply ((reesGradedPullbackHom g I).app n).val
      (homOfLE hW).op _
  rw [key]
  refine (reesPieceAmbient_restrict (I.comap g) n W (g ⁻¹ᵁ V) hW _).trans ?_
  rw [reesPieceAmbient_reesGradedPullbackHom_pullbackSection g I n V a, Scheme.Hom.appLE,
    CommRingCat.comp_apply]

/-- The statement of `reesPieceAmbient_reesGradedPullbackHom_pullbackSection_le` for an ideal sheaf
`J` that is the inverse image of `I`. -/
theorem reesPieceAmbient_reesSituationTransportedPullbackHom_pullbackSection {Z X : Scheme.{u}}
    (g : Z ⟶ X) (I : X.IdealSheafData) {J : Z.IdealSheafData} (h : I.comap g = J) (n : ℤ)
    (V : X.Opens) (W : Z.Opens) (hW : W ≤ g ⁻¹ᵁ V) (a : (reesPiece I n).val.obj (op V)) :
    reesPieceAmbient J n W
        (((reesSituationTransportedPullbackHom g I h).app n).val.app (op W)
          (Scheme.Modules.pullbackSection g (reesPiece I n) V W hW a))
      = (g.appLE V W hW) (reesPieceAmbient I n V a) := by
  subst h
  exact reesPieceAmbient_reesGradedPullbackHom_pullbackSection_le g I n V W hW a

/-! ### The identity -/

/-- Restriction of a section along the identity over one open is the identity. -/
private theorem appLE_id_apply {X : Scheme.{u}} (U : X.Opens) (r : Γ(X, U)) :
    (Scheme.Hom.appLE (𝟙 X) U U le_rfl) r = r :=
   congrArg (fun φ : Γ(X, U) ⟶ Γ(X, U) ↦ φ r)
    (Scheme.Hom.appLE_eq_app (f := (𝟙 X : X ⟶ X)) (U := U))

/-- The comparison of Rees algebras along the identity is the canonical isomorphism
`(𝟙 X)^* 𝒜 ≅ 𝒜`. -/
theorem reesSituationTransportedPullbackHom_id {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : I.comap (𝟙 X) = I) :
    reesSituationTransportedPullbackHom (𝟙 X) I h
      = DCAG.Conormal.gradedPullbackId (reesSituation I).algebra := by
  refine SheafOfModules.GradedAlgebra.UnitalHom.ext fun n ↦ ?_
  rcases lt_or_ge n 0 with hn | hn
  · exact (reesPiece_negative_isZero I n hn).eq_of_tgt _ _
  refine hom_ext_of_pullbackSection (𝟙 X) fun U a ↦ ?_
  refine reesPieceAmbient_injective I n hn ((𝟙 X) ⁻¹ᵁ U) ?_
  have hL : reesPieceAmbient I n ((𝟙 X) ⁻¹ᵁ U)
        (((reesSituationTransportedPullbackHom (𝟙 X) I h).app n).val.app (op ((𝟙 X) ⁻¹ᵁ U))
          (Scheme.Modules.pullbackSection (𝟙 X) (reesPiece I n) U ((𝟙 X) ⁻¹ᵁ U) le_rfl a))
      = reesPieceAmbient I n U a :=
    (reesPieceAmbient_reesSituationTransportedPullbackHom_pullbackSection (𝟙 X) I h n U
        ((𝟙 X) ⁻¹ᵁ U) le_rfl a).trans
      (appLE_id_apply U (reesPieceAmbient I n U a))
  have hR : reesPieceAmbient I n ((𝟙 X) ⁻¹ᵁ U)
        (((DCAG.Conormal.gradedPullbackId (reesSituation I).algebra).app n).val.app
          (op ((𝟙 X) ⁻¹ᵁ U))
          (Scheme.Modules.pullbackSection (𝟙 X) (reesPiece I n) U ((𝟙 X) ⁻¹ᵁ U) le_rfl a))
      = reesPieceAmbient I n U a :=
    congrArg (reesPieceAmbient I n U)
      (pullbackIdHom_pullbackSection_self (reesPiece I n) U a)
  exact hL.trans hR.symm

/-- The base change morphism of the relative `Proj` of a Rees algebra along the identity is the
identity. -/
theorem reesSituationBaseChange_id {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : I.comap (𝟙 X) = I) :
    reesSituationBaseChange (𝟙 X) I h = 𝟙 (reesSituation I).relativeProj :=
  (DCAG.RelativeProj.Situation.relativeProjBaseChange_congr (s := reesSituation I)
        (s' := reesSituation I) (𝟙 X)
        (fun m ↦ isIso_reesSituationTransportedPullbackHom_app (𝟙 X) I h m)
        (fun m ↦ DCAG.Conormal.isIso_gradedPullbackId_app (reesSituation I).algebra (m : ℤ))
        (reesSituationTransportedPullbackHom_id I h)).trans
    (DCAG.RelativeProj.Situation.relativeProjBaseChange_id (s := reesSituation I))

/-! ### Composites -/

section Comp

variable {Y Z X : Scheme.{u}} (q : Y ⟶ Z) (g : Z ⟶ X) (I : X.IdealSheafData)
  {J : Z.IdealSheafData} (hJ : I.comap g = J) {K : Y.IdealSheafData} (hK : J.comap q = K)
  (hKK : I.comap (q ≫ g) = K)

/-- The comparison along `q ≫ g` takes the section over the preimage of `V` given by `a` to the
pullback of `a` along `q ≫ g`, as a function. -/
private theorem reesPieceAmbient_canHom_comp (n : ℤ) (V : X.Opens)
    (a : (reesPiece I n).val.obj (op V)) :
    reesPieceAmbient K n (q ⁻¹ᵁ (g ⁻¹ᵁ V))
        (((reesSituationTransportedPullbackHom (q ≫ g) I hKK).app n).val.app
          (op (q ⁻¹ᵁ (g ⁻¹ᵁ V)))
          ((canHom q g (q ≫ g) rfl (reesPiece I n)).val.app (op (q ⁻¹ᵁ (g ⁻¹ᵁ V)))
            (doublePullbackSection q g (reesPiece I n) V a))) =
      ((q ≫ g).appLE V (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl) (reesPieceAmbient I n V a) := by
  have h : (canHom q g (q ≫ g) rfl (reesPiece I n)).val.app
        (op (q ⁻¹ᵁ (g ⁻¹ᵁ V))) (doublePullbackSection q g (reesPiece I n) V a) =
      Scheme.Modules.pullbackSection (q ≫ g) (reesPiece I n) V
        (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl a :=
    canHom_val_app_pullbackSection q g (q ≫ g) rfl (reesPiece I n) V (g ⁻¹ᵁ V)
      (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl le_rfl le_rfl a
  rw [h]
  exact reesPieceAmbient_reesSituationTransportedPullbackHom_pullbackSection (q ≫ g) I hKK
    n V (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl a

/-- The comparison along `g` followed by that along `q` takes the section over the preimage of `V`
given by `a` to the iterated pullback of `a`, as a function. -/
private theorem reesPieceAmbient_pullback_map_comp (n : ℤ) (V : X.Opens)
    (a : (reesPiece I n).val.obj (op V)) :
    reesPieceAmbient K n (q ⁻¹ᵁ (g ⁻¹ᵁ V))
        (((reesSituationTransportedPullbackHom q J hK).app n).val.app
          (op (q ⁻¹ᵁ (g ⁻¹ᵁ V)))
          (((Scheme.Modules.pullback q).map
              ((reesSituationTransportedPullbackHom g I hJ).app n)).val.app
            (op (q ⁻¹ᵁ (g ⁻¹ᵁ V))) (doublePullbackSection q g (reesPiece I n) V a))) =
      (q.appLE (g ⁻¹ᵁ V) (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl)
        ((g.appLE V (g ⁻¹ᵁ V) le_rfl) (reesPieceAmbient I n V a)) := by
  have h := Scheme.Modules.pullbackSection_naturality q
    ((reesSituationTransportedPullbackHom g I hJ).app n) (g ⁻¹ᵁ V)
    (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl
    (Scheme.Modules.pullbackSection g (reesPiece I n) V (g ⁻¹ᵁ V) le_rfl a)
  refine (congrArg (fun z ↦ reesPieceAmbient K n (q ⁻¹ᵁ (g ⁻¹ᵁ V))
    (((reesSituationTransportedPullbackHom q J hK).app n).val.app
      (op (q ⁻¹ᵁ (g ⁻¹ᵁ V))) z)) h).trans ?_
  refine (reesPieceAmbient_reesSituationTransportedPullbackHom_pullbackSection q J hK n
    (g ⁻¹ᵁ V) (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl _).trans ?_
  exact congrArg (fun z : Γ(Z, g ⁻¹ᵁ V) ↦ (q.appLE (g ⁻¹ᵁ V) (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl) z)
    (reesPieceAmbient_reesSituationTransportedPullbackHom_pullbackSection g I hJ n V
      (g ⁻¹ᵁ V) le_rfl a)

/-- The canonical isomorphism `q^* g^* Iⁿ ≅ (q ≫ g)^* Iⁿ` followed by the comparison of Rees
algebras along `q ≫ g` is the inverse image of the comparison along `g` followed by the comparison
along `q`. -/
theorem canHom_comp_reesSituationTransportedPullbackHom (n : ℕ) :
    canHom q g (q ≫ g) rfl ((reesSituation I).algebra.piece (n : ℤ)) ≫
        (reesSituationTransportedPullbackHom (q ≫ g) I hKK).app (n : ℤ) =
      (Scheme.Modules.pullback q).map
          ((reesSituationTransportedPullbackHom g I hJ).app (n : ℤ)) ≫
        (reesSituationTransportedPullbackHom q J hK).app (n : ℤ) := by
  refine hom_ext_of_doublePullbackSection q g (F := reesPiece I (n : ℤ)) fun V a ↦ ?_
  refine reesPieceAmbient_injective K (n : ℤ) (Int.natCast_nonneg n) (q ⁻¹ᵁ (g ⁻¹ᵁ V)) ?_
  have hLE : (q.appLE (g ⁻¹ᵁ V) (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl)
        ((g.appLE V (g ⁻¹ᵁ V) le_rfl) (reesPieceAmbient I (n : ℤ) V a)) =
      ((q ≫ g).appLE V (q ⁻¹ᵁ (g ⁻¹ᵁ V)) le_rfl) (reesPieceAmbient I (n : ℤ) V a) := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact (reesPieceAmbient_canHom_comp q g I hKK n V a).trans
    (hLE.symm.trans (reesPieceAmbient_pullback_map_comp q g I hJ hK n V a).symm)

end Comp

/-- For flat morphisms `q : Y ⟶ Z` and `g : Z ⟶ X`, the base change morphism of the relative `Proj`
of a Rees algebra along `q ≫ g` is the composite of those along `q` and `g`. -/
theorem reesSituationBaseChange_comp {Y Z X : Scheme.{u}} (q : Y ⟶ Z) (g : Z ⟶ X)
    [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Flat g] (I : X.IdealSheafData)
    {J : Z.IdealSheafData} (hJ : I.comap g = J) {K : Y.IdealSheafData} (hK : J.comap q = K)
    (hKK : I.comap (q ≫ g) = K) :
    reesSituationBaseChange q J hK ≫ reesSituationBaseChange g I hJ =
      reesSituationBaseChange (q ≫ g) I hKK :=
  DCAG.RelativeProj.Situation.relativeProjBaseChange_comp (s := reesSituation I)
    (s' := reesSituation J) (s'' := reesSituation K) g q
    (reesSituationTransportedPullbackHom g I hJ)
    (fun m ↦ isIso_reesSituationTransportedPullbackHom_app g I hJ m)
    (reesSituationTransportedPullbackHom q J hK)
    (fun m ↦ isIso_reesSituationTransportedPullbackHom_app q J hK m)
    (reesSituationTransportedPullbackHom (q ≫ g) I hKK)
    (fun m ↦ isIso_reesSituationTransportedPullbackHom_app (q ≫ g) I hKK m)
    (fun n ↦ canHom_comp_reesSituationTransportedPullbackHom q g I hJ hK hKK n)

/-- The comparison morphisms along `q` and `g` compose to the one along any `k` equal to `q ≫ g`. -/
theorem reesSituationBaseChange_comp_of_eq {Y Z X : Scheme.{u}} (q : Y ⟶ Z) (g : Z ⟶ X)
    {k : Y ⟶ X} [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Flat k] (hk : q ≫ g = k) (I : X.IdealSheafData) {J : Z.IdealSheafData}
    (hJ : I.comap g = J) {K : Y.IdealSheafData} (hK : J.comap q = K) (hKk : I.comap k = K) :
    reesSituationBaseChange q J hK ≫ reesSituationBaseChange g I hJ =
      reesSituationBaseChange k I hKk := by
  subst hk
  exact reesSituationBaseChange_comp q g I hJ hK hKk

end DCAG.Blowup

end

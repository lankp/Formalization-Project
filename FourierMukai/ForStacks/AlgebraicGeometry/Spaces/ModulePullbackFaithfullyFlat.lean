/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FlatLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Properties
import StacksFrontier.AlgebraicGeometry.DevissageNoetherian.EmptySupportVanishing
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Functoriality
import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestrictionBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartFppfDescent
import StacksFrontier.AlgebraicGeometry.Spaces.SupportGeometricStalkCriterion
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
import StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.FlatSurjectiveDescent

/-!
# Faithfully flat morphisms and modules on étale presentations

A flat and surjective morphism `f : Y ⟶ X` of algebraic spaces is covered by a flat and surjective
morphism of schemes `W ⟶ U` between étale presentations of `Y` and `X`.  A quasi-coherent module on
`X` is zero if and only if its restriction to the scheme `U` is, and pullback of modules along a
flat and surjective morphism of schemes detects zero.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isZero_of_isZero_pullback_of_flat_of_surjective`: a module on a
  scheme whose pullback along a flat and surjective morphism is zero is zero.
* `AlgebraicGeometry.Space.isZero_restrictToChart_iff`: a quasi-coherent module on an algebraic
  space is zero if and only if its restriction to an étale presentation is.
* `AlgebraicGeometry.Space.exists_smallEtale_charts_of_isFlat_of_isSurjective`: the morphism of
  étale presentations.

## References

* [GW20] U. Görtz, T. Wedhorn, *Algebraic geometry I. Schemes*, 2nd edition, 2020
* [Stacks Project, Tag 07TY](https://stacks.math.columbia.edu/tag/07TY)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Pullback along a faithfully flat morphism of schemes detects zero modules**
([GW20, Proposition 14.11]): if `f : X ⟶ Y` is flat and surjective and `f^*M = 0`, then `M = 0`.
This is AxiomMath's
`Stacks.Cohomology.TorAmplitude.FlatDescent.isZero_of_isZero_modulePullback`: the stalk of `f^*M` at
`x` is the base change of `M_{f(x)}` along a faithfully flat homomorphism. -/
theorem Scheme.Modules.isZero_of_isZero_pullback_of_flat_of_surjective {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Flat f] [Surjective f] (M : Y.Modules)
    (h : IsZero ((Scheme.Modules.pullback f).obj M)) : IsZero M :=
  Stacks.Cohomology.TorAmplitude.FlatDescent.isZero_of_isZero_modulePullback f.toLRSHom.toShHom
    f.surjective
    (fun x ↦ Stacks.Cohomology.TorAmplitude.FlatDescent.isZero_of_isZero_stalkBaseChange
      f.toLRSHom.toShHom x (Flat.stalkMap f x)
      (LocallyRingedSpace.isLocalHomStalkMap f.toLRSHom x) (Y.isLocalRing _) (X.isLocalRing x)) M h

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A quasi-coherent module is zero if and only if its restriction to an étale presentation is**:
for `φ : U ⟶ X` étale and surjective from a scheme, `Supp(φ^*F) = |φ|⁻¹(Supp(F))` (Stacks 07TY,
AxiomMath's `supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent`), and a module with
empty support is zero. -/
theorem isZero_restrictToChart_iff (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1)
    (hU : IsSurjective B S hS U.1.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) :
    IsZero (restrictToChart B S hS X.2 F U) ↔ IsZero F := by
  have := hF
  have h07TY := supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent B S hS X U F
  rw [← supportOfSheaf_eq_empty_iff_isZero B S hS X F]
  refine ⟨fun h ↦ ?_, fun h ↦ SheafOfModules.isZero_of_supp_eq_empty _ ?_⟩
  · rw [SheafOfModules.supp_eq_empty_of_isZero h] at h07TY
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨v, rfl⟩ := hU x
    obtain ⟨u, rfl⟩ := (pointsEquivScheme B S hS
      ((SmallEtale.toOver B S hS X.1).obj U)).symm.surjective v
    exact (Set.ext_iff.1 h07TY u).2 hx
  · rw [h07TY, h, Set.preimage_empty]

/-- **Étale presentations adapted to a faithfully flat morphism**: for `f : Y ⟶ X` flat and
surjective, let `s : U ⟶ X` and `t : W ⟶ Y ×_X U` be étale and surjective from schemes.  Then
`W ⟶ Y ×_X U ⟶ Y` is an étale presentation of `Y`, and `g : W ⟶ Y ×_X U ⟶ U` is a flat and
surjective morphism of schemes over `f`. -/
theorem exists_smallEtale_charts_of_isFlat_of_isSurjective {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsFlat B S hS f.hom) (hs : IsSurjective B S hS f.hom) :
    ∃ (U : SmallEtale B S hS X.1) (W : SmallEtale B S hS Y.1) (g : W.1.left ⟶ U.1.left),
      IsSurjective B S hS U.1.hom ∧ IsSurjective B S hS W.1.hom ∧
        Flat ((BigFppfOver.toScheme B S hS).map g) ∧
          Surjective ((BigFppfOver.toScheme B S hS).map g) ∧
            yoneda.map g ≫ U.1.hom = W.1.hom ≫ f.hom := by
  obtain ⟨U, hU⟩ := exists_surjective_smallEtale_chart B S hS X.1 X.2
  let s := chartToSpace B S hS X U
  have hsét : IsEtale B S hS s.hom := isEtale_chartToSpace B S hS X U
  have sq := IsPullback.of_hasPullback f s
  have hf' : IsFlat B S hS (pullback.snd f s).hom :=
    (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq hf
  obtain ⟨V, hV⟩ := exists_surjective_smallEtale_chart B S hS (pullback f s).1 (pullback f s).2
  let t := chartToSpace B S hS (pullback f s) V
  have htét : IsEtale B S hS t.hom := isEtale_chartToSpace B S hS (pullback f s) V
  let W : SmallEtale B S hS Y.1 := ⟨CostructuredArrow.mk (t ≫ pullback.fst f s).hom,
    presheaf_etale_of_isEtale B S hS
      (isEtale_comp B S hS htét (isEtale_of_isPullback B S hS _ _ _ _ sq.flip hsét))⟩
  have hW : IsSurjective B S hS W.1.hom :=
    isSurjective_comp B S hS hV (isSurjective_of_isPullback B S hS sq.flip hU)
  let g : W.1.left ⟶ U.1.left := yoneda.preimage (t ≫ pullback.snd f s).hom
  have hg : yoneda.map g = (t ≫ pullback.snd f s).hom := yoneda.map_preimage _
  have hgf : Flat ((BigFppfOver.toScheme B S hS).map g) := by
    refine (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      isEtaleLocalOnSourceAndTarget_flat g).1 ?_
    rw [hg]
    exact isFlat_comp B S hS (chartSpace B S hS _ V).2 (pullback f s).2 (chartSpace B S hS _ U).2
      _ _ (isFlat_of_isEtale B S hS htét) hf'
  have hgs : Surjective ((BigFppfOver.toScheme B S hS).map g) := by
    refine ⟨(surjective_pointsMap_yoneda_iff B S hS g).1 ?_⟩
    rw [hg]
    exact isSurjective_comp B S hS hV (isSurjective_of_isPullback B S hS sq hs)
  have hcomm : yoneda.map g ≫ U.1.hom = W.1.hom ≫ f.hom := by
    rw [hg]
    exact congrArg (fun k ↦ k.hom) (show (t ≫ pullback.snd f s) ≫ s = (t ≫ pullback.fst f s) ≫ f by
      rw [Category.assoc, Category.assoc, sq.w])
  exact ⟨U, W, g, hU, hW, hgf, hgs, hcomm⟩

end Space

end AlgebraicGeometry

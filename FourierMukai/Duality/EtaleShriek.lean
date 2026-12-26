/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.ShriekBaseChange
import FourierMukai.Statements.NonVacuity
import StacksFrontier.AlgebraicGeometry.Spaces.UnramifiedDiagonal
import StacksFrontier.AlgebraicGeometry.Spaces.SeparationCancellation

/-!
# The self-fibre product of an étale morphism and base change of the upper shriek functor

For `t : V ⟶ Y`, the algebraic space `W = V ×_Y V` with its projections `pr₁, pr₂` and its diagonal
`Δ`.  For `t` étale with a compactification `c`, base change along `t` gives the compactification
`pr₂ = p' ∘ j'` (`compactificationBaseChange`), and `LΔ^*pr₂^! ≅ L𝟙^*`.

## Main definitions

* `selfFibre`: `V ×_Y V`, the fibre product of presheaves, as an algebraic space.
* `selfFibreFst`, `selfFibreSnd`: the projections `V ×_Y V ⟶ V`.
* `selfFibreDiag`: the diagonal `V ⟶ V ×_Y V`.
* `pullQcIdIso`: `L𝟙^* ≅ 𝟭` on `D_qc` (AxiomMath's `smallEtaleDerivedModulePullbackIdIso`).
* `selfFibreFstIso`: `LΔ^*Lpr₁^* ≅ L𝟙^*`.
* `selfFibreSndIso`: `LΔ^*pr₂^! ≅ L𝟙^*` for the base-changed compactification `pr₂ = p' ∘ j'`.  The
  diagonal is an open immersion because `t` is unramified (Stacks 05W1, 06CR; AxiomMath's
  `isOpenImmersion_diagonal_of_isUnramified`), so `m = j' ∘ Δ` is an open immersion and a section of
  the proper `p'`, hence proper (Stacks 04NX) with closed image, and
  `LΔ^*pr₂^! = Lm^*p'^× ≅ m^×p'^× ≅ (p' ∘ m)^× = 𝟙^×` (`upperTimesIsoPullQc`).

## Main results

* `isPullback_selfFibre`: `V ×_Y V` is the fibre product in algebraic spaces.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable {V Y : AlgebraicSpaces B S hS} (t : V ⟶ Y)

/-- `V ×_Y V`, the fibre product of presheaves, as an algebraic space. -/
abbrev selfFibre : AlgebraicSpaces B S hS :=
  ⟨pullback t.hom t.hom, isAlgebraicSpace_pullback B S hS t.hom t.hom V.2 V.2 Y.2⟩

/-- The first projection `V ×_Y V ⟶ V`. -/
abbrev selfFibreFst : selfFibre t ⟶ V := ObjectProperty.homMk (pullback.fst t.hom t.hom)

/-- The second projection `V ×_Y V ⟶ V`. -/
abbrev selfFibreSnd : selfFibre t ⟶ V := ObjectProperty.homMk (pullback.snd t.hom t.hom)

/-- The diagonal `V ⟶ V ×_Y V`. -/
abbrev selfFibreDiag : V ⟶ selfFibre t := ObjectProperty.homMk (pullback.diagonal t.hom)

/-- `V ×_Y V` is the fibre product in algebraic spaces. -/
theorem isPullback_selfFibre :
    IsPullback (selfFibreFst t) (selfFibreSnd t) t t :=
  IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) (IsPullback.of_hasPullback t.hom t.hom)

theorem selfFibreDiag_fst : selfFibreDiag t ≫ selfFibreFst t = 𝟙 V :=
  ObjectProperty.hom_ext _ (pullback.diagonal_fst t.hom)

theorem selfFibreDiag_snd : selfFibreDiag t ≫ selfFibreSnd t = 𝟙 V :=
  ObjectProperty.hom_ext _ (pullback.diagonal_snd t.hom)

variable (hVN : IsNoetherian B S hS hZ V.1) (c : Compactification t)

/-- `L𝟙^* ≅ 𝟭` on `D_qc` (AxiomMath's `smallEtaleDerivedModulePullbackIdIso`). -/
def pullQcIdIso (X : AlgebraicSpaces B S hS) : pullQc (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => (ObjectProperty.fullyFaithfulι _).preimageIso
      ((smallEtaleDerivedModulePullbackIdIso B S hS X).app A.obj))
    (fun φ => ObjectProperty.hom_ext _
      ((smallEtaleDerivedModulePullbackIdIso B S hS X).hom.naturality φ.hom))

/-- `LΔ^*Lpr₁^* ≅ L𝟙^*`. -/
def selfFibreFstIso : pullQc (selfFibreFst t) ⋙ pullQc (selfFibreDiag t) ≅ pullQc (𝟙 V) :=
  quasicoherentDerivedModulePullbackCompIso (selfFibreDiag t) (selfFibreFst t) ≪≫
    eqToIso (by rw [selfFibreDiag_fst]; rfl)

variable {t} in
/-- `LΔ^*pr₂^! ≅ L𝟙^*` for the base-changed compactification `pr₂ = p' ∘ j'`: `m = j' ∘ Δ` is an
open immersion and a section of the proper `p'`. -/
def selfFibreSndIso (hét : IsEtale B S hS t.hom) :
    upperShriek (compactificationBaseChange (isPullback_selfFibre t) c) hVN.1 hVN.2.1 ⋙
      pullQc (selfFibreDiag t) ≅ pullQc (𝟙 V) := by
  let cB := compactificationBaseChange (isPullback_selfFibre t) c
  have hNB := isNoetherian_of_isProper' hZ cB.p hVN cB.isProper_p
  have hp' := pQcqs hZ cB hVN.1 hVN.2.1
  have hΔo : IsOpenImmersion B S hS (selfFibreDiag t).hom :=
    isOpenImmersion_diagonal_of_isUnramified B S hS V.2 Y.2 t.hom
      (isUnramified_of_isEtale B S hS hét)
  let m : V ⟶ cB.space := selfFibreDiag t ≫ cB.j
  have hm1 : m ≫ cB.p = 𝟙 V := by
    change selfFibreDiag t ≫ cB.j ≫ cB.p = 𝟙 V
    rw [cB.fac]; exact selfFibreDiag_snd t
  have hmo : IsOpenImmersion B S hS m.hom :=
    isOpenImmersion_comp B S hS _ _ hΔo cB.isOpenImmersion_j
  have hid : IsProper B S hS (𝟙 V : V ⟶ V).hom :=
    AlgebraicSpace.isProperHom_id _
  have hmp : IsProper B S hS m.hom :=
    AlgebraicGeometry.Space.isProper_of_comp_of_isSeparated B S hS V.2 cB.space.2 V.2 m.hom cB.p.hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, hm1]; exact hid) cB.isProper_p.1
  have hmcl : IsClosed (Set.range (pointsMap B S hS V.1 m.hom)) :=
    (isClosedMap_pointsMap_of_pullback_fst_id B S hS m.hom
      (hmp.2.2 _ cB.space.2 (𝟙 _))).isClosed_range
  have hm : IsQcqsHom hZ m := isQcqsHom_of_qcqs hZ _ hVN.1 hVN.2.1 hNB.2.1
  have hmq : IsQcqsHom hZ (m ≫ cB.p) := isQcqsHom_of_qcqs hZ _ hVN.1 hVN.2.1 hVN.2.1
  have hidq : IsQcqsHom hZ (𝟙 V) := isQcqsHom_of_qcqs hZ _ hVN.1 hVN.2.1 hVN.2.1
  have hcl1 : IsClosed (Set.range (pointsMap B S hS V.1 (𝟙 V : V ⟶ V).hom)) := by
    rw [ObjectProperty.FullSubcategory.id_hom, pointsMap_id, Set.range_id]
    exact isClosed_univ
  let eM : upperTimes m hm ≅ pullQc m :=
    FourierMukai.Duality.upperTimesIsoPullQc m
      hm hmo hmcl
  let eId : upperTimes (𝟙 V) hidq ≅ pullQc (𝟙 V) :=
    FourierMukai.Duality.upperTimesIsoPullQc (𝟙 V)
      hidq (WeakApproximability.isOpenImmersion_id V) hcl1
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (upperTimes cB.p hp')
      (quasicoherentDerivedModulePullbackCompIso (selfFibreDiag t) cB.j ≪≫ eM.symm) ≪≫
    (FourierMukai.Duality.upperTimesCompIso m cB.p hm hp'
      hmq).symm ≪≫
    upperTimesCongr hm1 hmq hidq ≪≫ eId

end FourierMukai.Duality

#print axioms FourierMukai.Duality.pullQcIdIso
#print axioms FourierMukai.Duality.selfFibreFstIso
#print axioms FourierMukai.Duality.selfFibreSndIso

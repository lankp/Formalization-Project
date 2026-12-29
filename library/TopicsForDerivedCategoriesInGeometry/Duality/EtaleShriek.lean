/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePushforwardSplitCounit
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# The self-fibre product of an étale morphism and base change of the upper shriek functor

For `t : V ⟶ Y`, the algebraic space `W = V ×_Y V` with its projections `pr₁, pr₂` and its diagonal
`Δ` (AxiomMath's `selfFibreSquare`, `selfFibreFst`, `selfFibreSnd`, `selfFibreDiagonal`).  For `t`
étale with a compactification `c`, base change along `t` gives the compactification `pr₂ = p' ∘ j'`
(`compactificationBaseChange`), and `LΔ^*pr₂^! ≅ L𝟙^*`.

## Main definitions

* `pullQcIdIso`: `L𝟙^* ≅ 𝟭` on `D_qc` (AxiomMath's `smallEtaleDerivedModulePullbackIdIso`).
* `selfFibreFstIso`: `LΔ^*Lpr₁^* ≅ L𝟙^*`.
* `selfFibreSndIso`: `LΔ^*pr₂^! ≅ L𝟙^*` for the base-changed compactification `pr₂ = p' ∘ j'`.  The
  diagonal is an open immersion because `t` is unramified (Stacks 05W1, 06CR; AxiomMath's
  `isOpenImmersion_diagonal_of_isUnramified`), so `m = j' ∘ Δ` is an open immersion and a section of
  the proper `p'`, hence proper (Stacks 04NX) with closed image, and
  `LΔ^*pr₂^! = Lm^*p'^× ≅ m^×p'^× ≅ (p' ∘ m)^× = 𝟙^×` (`upperTimesIsoPullQc`).

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 04NX, 05W1, 06CR.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {V Y : AlgebraicSpaces B S hS} (t : V ⟶ Y)

variable (hVN : IsNoetherian B S hS B.contains_terminal V.1) (c : Compactification t)

/-- `L𝟙^* ≅ 𝟭` on `D_qc` (AxiomMath's `smallEtaleDerivedModulePullbackIdIso`). -/
def pullQcIdIso (X : AlgebraicSpaces B S hS) : pullQc (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A ↦ (ObjectProperty.fullyFaithfulι _).preimageIso
      ((smallEtaleDerivedModulePullbackIdIso B S hS X).app A.obj))
    (fun φ ↦ ObjectProperty.hom_ext _
      ((smallEtaleDerivedModulePullbackIdIso B S hS X).hom.naturality φ.hom))

/-- `LΔ^*Lpr₁^* ≅ L𝟙^*`. -/
def selfFibreFstIso :
    pullQc (selfFibreFst B S hS t) ⋙ pullQc (selfFibreDiagonal B S hS t) ≅ pullQc (𝟙 V) :=
  quasicoherentDerivedModulePullbackCompIso (selfFibreDiagonal B S hS t) (selfFibreFst B S hS t) ≪≫
    eqToIso (by rw [selfFibreDiagonal_comp_fst])

variable {t} in
/-- `LΔ^*pr₂^! ≅ L𝟙^*` for the base-changed compactification `pr₂ = p' ∘ j'`: `m = j' ∘ Δ` is an
open immersion and a section of the proper `p'`. -/
def selfFibreSndIso (hét : IsEtale B S hS t.hom) :
    upperShriek (compactificationBaseChange (isPullback_selfFibreSquare B S hS t) c) hVN.1 hVN.2.1 ⋙
      pullQc (selfFibreDiagonal B S hS t) ≅ pullQc (𝟙 V) := by
  let cB := compactificationBaseChange (isPullback_selfFibreSquare B S hS t) c
  have hNB := BaseChange.isNoetherianSpace_of_isProperHom cB.p hVN cB.isProper_p
  have hp' := cB.isQcqsHom_p hVN.1 hVN.2.1
  have hΔo : IsOpenImmersion B S hS (selfFibreDiagonal B S hS t).hom :=
    isOpenImmersion_diagonal_of_isUnramified B S hS V.2 Y.2 t.hom
      (isUnramified_of_isEtale B S hS hét)
  let m : V ⟶ cB.space := selfFibreDiagonal B S hS t ≫ cB.j
  have hm1 : m ≫ cB.p = 𝟙 V := by
    simp only [m, Category.assoc, cB.fac]
    exact selfFibreDiagonal_comp_snd B S hS t
  have hmo : IsOpenImmersion B S hS m.hom :=
    isOpenImmersion_comp B S hS _ _ hΔo cB.isOpenImmersion_j
  have hmcl : IsClosed (Set.range (pointsMap B S hS V.1 m.hom)) :=
    isClosed_range_of_comp_of_isSeparated B S hS V.2 cB.space.2 V.2 m.hom cB.p.hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, hm1]
          exact (AlgebraicSpace.isProperHom_id V).2.2) cB.isProper_p.1
  have hm : IsQcqsHom m := isQcqsHom_of_qcqs _ hVN.1 hVN.2.1 hNB.2.1
  have hmq : IsQcqsHom (m ≫ cB.p) := isQcqsHom_of_qcqs _ hVN.1 hVN.2.1 hVN.2.1
  have hidq : IsQcqsHom (𝟙 V) := isQcqsHom_of_qcqs _ hVN.1 hVN.2.1 hVN.2.1
  have hcl1 : IsClosed (Set.range (pointsMap B S hS V.1 (𝟙 V : V ⟶ V).hom)) := by
    rw [ObjectProperty.FullSubcategory.id_hom, pointsMap_id, Set.range_id]
    exact isClosed_univ
  let eM : upperTimes m hm ≅ pullQc m := upperTimesIsoPullQc m hm hmo hmcl
  let eId : upperTimes (𝟙 V) hidq ≅ pullQc (𝟙 V) :=
    upperTimesIsoPullQc (𝟙 V) hidq (isOpenImmersion_of_isIso B S hS (𝟙 V.1)) hcl1
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (upperTimes cB.p hp')
      (quasicoherentDerivedModulePullbackCompIso (selfFibreDiagonal B S hS t) cB.j ≪≫ eM.symm) ≪≫
    (upperTimesCompIso m cB.p hm hp' hmq).symm ≪≫
    upperTimesCongr hm1 hmq hidq ≪≫ eId

end DCAG.Duality

#print axioms DCAG.Duality.pullQcIdIso
#print axioms DCAG.Duality.selfFibreFstIso
#print axioms DCAG.Duality.selfFibreSndIso

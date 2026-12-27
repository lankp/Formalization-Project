/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Mates.Delta
public import FourierMukai.Mates.ShiftRestrict

/-!
# Lemma 2.13, `Δ`, on `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), **Lemma
2.13** (`lem:spacey_Lipman_Hashimoto`): on the category `Sp` of quasi-compact quasi-separated
algebraic spaces, `(^*, _*)` on `D_qc` is an adjoint pair of monoidal `Δ`-pseudofunctors.  This file
proves the `Δ` part for the adjoint pair of pseudofunctors `dqcPullPushData`
(`FourierMukai/Mates/Qcqs.lean`), on `D_qc`.

## Main results

`D_qc(X) ⊆ D(𝒪_X)` is a triangulated subcategory (Stacks 06UQ,
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`), so `D_qc(X)`
(Mathlib's `ObjectProperty.FullSubcategory`) carries the shift and the triangulated structure of a
triangulated subcategory, and the restrictions of `Lf^*`, `Rf_*` commute with the shifts
(`ObjectProperty.commShiftLift`).  For morphisms `f : X ⟶ Y`, `g : Y ⟶ Z` of `Sp`, with
`R := dqcRestriction` (so that `R.pull f`, `R.push f`, `R.adj f`, `R.pullComp f g`,
`R.pullId X`, `pushCompQc f g`, `pushIdQc X` are the fields of `dqcPullPushData`, by
`dqcPullPushData_fields_eq`):

* `dqcRestriction_pull_isTriangulated`, `dqcRestriction_push_isTriangulated`: `Lf^*` and `Rf_*` on
  `D_qc` are triangulated functors;
* `dqcRestriction_adj_commShift`: the adjunction `Lf^* ⊣ Rf_*` on `D_qc` is compatible with the
  shifts (its unit and counit are morphisms of `Δ`-functors);
* `dqcRestriction_pullComp_hom_commShift`, `dqcRestriction_pullId_hom_commShift`: `d_{f,g}` (Stacks
  0D6D) and `L(𝟙)^* ≅ 𝟭` on `D_qc` commute with the shifts;
* `dqc_pushComp_hom_commShift`, `dqc_pushId_hom_commShift`: `c_{f,g}` (Stacks 0D6E) and
  `R(𝟙)_* ≅ 𝟭` on `D_qc` commute with the shifts.

Together with `dqcPullPushData` this is: `(^*, _*)` is an adjoint pair of `Δ`-pseudofunctors on `Sp`
with values the `Δ`-categories `D_qc(X)`.  The monoidal part of the lemma is
`dqcPullPushData_isMonoidal` (`FourierMukai/Mates/MonoidalPseudofunctor.lean`).

The statements are written with the functors `R.pull f`, `R.push f` (rather than
`(dqcPullPushData …).pull f`, which is the same functor by definition) because Lean finds the shift
structures on the former by instance search.

## Implementation notes

### Proof

`DeltaRes`: for any restriction `R` of the pullback pseudofunctor of algebraic spaces to
subcategories stable under the shift, the restricted structure isomorphisms and the restricted
unit have the components of those on `D(𝒪)`, which commute with the shifts
(`FourierMukai/Mates/Delta.lean`, `delta_adj`); so they commute with the shifts
(`FourierMukai/Mates/ShiftRestrict.lean`).  The restricted `c_{f,g}` is the conjugate of the
restricted `d_{f,g}` (`commShift_conjugateEquiv`).

The proofs use AxiomMath's
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback` and
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj` (as for `dqcPullPushData`) and
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory` (Stacks 06UQ).

### Non-vacuity

`Sp` is inhabited over an affine, locally Noetherian base (`FourierMukai/Mates/NonVacuity.lean`,
`nonempty_sp`), and the statements apply to `f = g = 𝟙`.

## References

* [GL26] Lemma 2.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 06UQ, 0D6D, 0D6E.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Mates

open FourierMukai.AlgebraicSpace

open FourierMukai.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Restrictions of the pullback pseudofunctor to subcategories stable under the shift -/

namespace DeltaRes

open FourierMukai.AlgebraicSpace

variable {W : ObjectProperty (AlgebraicSpaces B S hS)}
  (R : (pullPseudofunctor B S hS).Restriction W)
  [∀ X : AlgebraicSpaces B S hS, (R.prop X).IsStableUnderShift ℤ]
  {X Y Z : W.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The restriction of `d_{f,g}` commutes with the shifts. -/
theorem pullComp : NatTrans.CommShift (R.pullComp f g).hom ℤ := by
  have : NatTrans.CommShift ((pullPseudofunctor B S hS).pullComp f.hom g.hom).hom ℤ :=
    delta_pullComp f.hom g.hom
  exact commShift_res_to_comp (R.prop X.obj) (R.prop Y.obj) (R.prop Z.obj) _ _ _
    ((pullPseudofunctor B S hS).pullComp f.hom g.hom).hom _ fun _ ↦ R.pullComp_hom_app_hom f g _

/-- The restriction of `L(𝟙)^* ≅ 𝟭` commutes with the shifts. -/
theorem pullId (X : W.FullSubcategory) : NatTrans.CommShift (R.pullId X).hom ℤ := by
  have : NatTrans.CommShift ((pullPseudofunctor B S hS).pullId X.obj).hom ℤ := delta_pullId X.obj
  exact commShift_res_to_id (R.prop X.obj) _ ((pullPseudofunctor B S hS).pullId X.obj).hom _
    fun _ ↦ R.pullId_hom_app_hom X _

/-- The restricted adjunction `Lf^* ⊣ Rf_*` is compatible with the shifts. -/
theorem adj : (R.adj f).CommShift ℤ := by
  have : ((pullPseudofunctor B S hS).adj f.hom).CommShift ℤ := delta_adj f.hom
  have : NatTrans.CommShift ((pullPseudofunctor B S hS).adj f.hom).unit ℤ :=
    Adjunction.CommShift.commShift_unit
  exact Adjunction.CommShift.mk' _ _
    (commShift_res_unit (R.prop Y.obj) (R.prop X.obj) _ _
      ((pullPseudofunctor B S hS).adj f.hom).unit _ fun _ ↦ R.adj_unit_app_hom f _)

/-- The restriction of `c_{f,g}` (the conjugate of the restriction of `d_{f,g}`) commutes with
the shifts. -/
theorem pushComp :
    NatTrans.CommShift ((R.restrict.pushComp f g).hom : R.push (f ≫ g) ⟶ R.push f ⋙ R.push g)
      ℤ := by
  have := adj R f
  have := adj R g
  have := adj R (f ≫ g)
  have := pullComp R f g
  rw [CategoricalPreliminaries.PullPseudofunctor.pushComp_hom]
  exact commShift_conjugateEquiv (R.adj (f ≫ g)) ((R.adj g).comp (R.adj f)) (R.pullComp f g).inv

/-- The restriction of `R(𝟙)_* ≅ 𝟭` commutes with the shifts. -/
theorem pushId (X : W.FullSubcategory) :
    NatTrans.CommShift ((R.restrict.pushId X).hom :
      R.push (𝟙 X) ⟶ 𝟭 (R.prop X.obj).FullSubcategory) ℤ := by
  have := adj R (𝟙 X)
  have := pullId R X
  rw [CategoricalPreliminaries.PullPseudofunctor.pushId_hom]
  exact commShift_conjugateEquiv (R.adj (𝟙 X)) Adjunction.id (R.pullId X).inv

end DeltaRes

namespace DeltaRes

variable {W : ObjectProperty (AlgebraicSpaces B S hS)}
  (R : (pullPseudofunctor B S hS).Restriction W)
  [∀ X : AlgebraicSpaces B S hS, (R.prop X).IsTriangulated]
  {X Y : W.FullSubcategory} (f : X ⟶ Y)

/-- The restriction of `Lf^*` to triangulated subcategories is a triangulated functor. -/
theorem pull_isTriangulated : (R.pull f).IsTriangulated := by
  have : ((pullPseudofunctor B S hS).pull f.hom).IsTriangulated := delta_pull f.hom
  infer_instance

/-- The restriction of `Rf_*` to triangulated subcategories is a triangulated functor. -/
theorem push_isTriangulated : (R.push f).IsTriangulated := by
  have : ((pullPseudofunctor B S hS).push f.hom).IsTriangulated := delta_push f.hom
  infer_instance

end DeltaRes

/-! ### Lemma 2.13, `Δ`, on `D_qc` of quasi-compact quasi-separated algebraic spaces -/

/-- `D_qc(X)` is a triangulated subcategory of `D(𝒪_X)` (Stacks 06UQ), in the spelling of the
restriction data `dqcRestriction`. -/
theorem dqcRestriction_isTriangulated
    (X : AlgebraicSpaces B S hS) :
    (dqcRestriction.prop X).IsTriangulated := by
  rw [dqcRestriction_prop]
  exact Dqc_isTriangulated X

section Dqc

variable {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `Lf^* : D_qc(Y) ⥤ D_qc(X)` is a
triangulated functor.

The source statement is quoted at `pullPushDataQc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, f^*)"]
theorem dqcRestriction_pull_isTriangulated :
    haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
    (dqcRestriction.pull f).IsTriangulated :=
  haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
  DeltaRes.pull_isTriangulated _ f

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `Rf_* : D_qc(X) ⥤ D_qc(Y)` is a
triangulated functor, for `f` a morphism of `Sp`.

The source statement is quoted at `pullPushDataQc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, f_*)"]
theorem dqcRestriction_push_isTriangulated :
    haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
    (dqcRestriction.push f).IsTriangulated :=
  haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
  DeltaRes.push_isTriangulated _ f

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: the adjunction `Lf^* ⊣ Rf_*` on `D_qc`
is compatible with the shifts.

The source statement is quoted at `pullPushDataQc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, adjunction)"]
theorem dqcRestriction_adj_commShift :
    haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
    (dqcRestriction.adj f).CommShift ℤ :=
  haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
  DeltaRes.adj _ f

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `d_{f,g} : L(f ≫ g)^* ≅ Lf^* Lg^*`
(Stacks 0D6D) on `D_qc` is an isomorphism of `Δ`-functors.

The source statement is quoted at `pullPushDataQc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, d_{f,g})"]
theorem dqcRestriction_pullComp_hom_commShift :
    haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
    NatTrans.CommShift (dqcRestriction.pullComp f g).hom ℤ :=
  haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
  DeltaRes.pullComp _ f g

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `L(𝟙)^* ≅ 𝟭` on `D_qc` is an isomorphism
of `Δ`-functors.

The source statement is quoted at `pullPushDataQc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, d for identities)"]
theorem dqcRestriction_pullId_hom_commShift (X : Sp B S hS) :
    haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
    NatTrans.CommShift (dqcRestriction.pullId X).hom ℤ :=
  haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
  DeltaRes.pullId _ X

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*`
(Stacks 0D6E) on `D_qc` is an isomorphism of `Δ`-functors.

The source statement is quoted at `pullPushDataQc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, c_{f,g})"]
theorem dqc_pushComp_hom_commShift :
    haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
    NatTrans.CommShift (F₁ := dqcRestriction.push (f ≫ g))
      (F₂ := dqcRestriction.push f ⋙ dqcRestriction.push g) (pushCompQc f g).hom ℤ :=
  haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
  DeltaRes.pushComp dqcRestriction f g

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`: `R(𝟙)_* ≅ 𝟭` on `D_qc` is an isomorphism
of `Δ`-functors.

The source statement is quoted at `pullPushDataQc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, c for identities)"]
theorem dqc_pushId_hom_commShift (X : Sp B S hS) :
    haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
    NatTrans.CommShift (F₁ := dqcRestriction.push (𝟙 X))
      (F₂ := 𝟭 (dqcRestriction.prop X.obj).FullSubcategory) (pushIdQc X).hom ℤ :=
  haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
  DeltaRes.pushId dqcRestriction X

/-- The functors and transformations in the statements of this file are the fields of
`dqcPullPushData` (all equalities hold by definition). -/
theorem dqcPullPushData_fields_eq :
    dqcPullPushData.pull f = dqcRestriction.pull f ∧
    dqcPullPushData.push f = dqcRestriction.push f ∧
    dqcPullPushData.adj f = dqcRestriction.adj f ∧
    dqcPullPushData.pullComp f g = dqcRestriction.pullComp f g ∧
    dqcPullPushData.pullId X = dqcRestriction.pullId X ∧
    dqcPullPushData.pushComp f g = pushCompQc f g ∧
    dqcPullPushData.pushId X = pushIdQc X :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Dqc

end FourierMukai.Mates

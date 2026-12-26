/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.Mates.AdjunctionUnits
import FourierMukai.Openness.ConeSupport

/-!
# The closed sets of the proof of Theorem 12.3 do not depend on the adjunction

GL26, **Remark C.5** (`cmp:rem:enhanced`), item (e) for **Theorem 12.3**
(`thm:openness_for_equivalence_fullfaithful_dbcoh`).  The proof of Theorem 12.3 writes
`fm(K) = |S'| ∖ f₁(Supp C₁)` and `FM(K) = |S'| ∖ (f₁(Supp C₁) ∪ f₂(Supp C₂))`, where `C₁` and
`C₂` are cones of the unit at `G₁` and of the counit at `G₂` of an adjunction `Φ_K ⊣ Φ_{K'}` on
`D_qc` (`Openness.loci_eq_compl_of_cones`).  These closed sets do not depend on the adjunction:
two adjunctions with the same functors have units, and counits, that differ by an automorphism
of the right adjoint (Lemma C.1 (2),
`FourierMukai.CategoricalPreliminaries.unitsComparisonIso_spec`), so their cones are isomorphic and
have the same derived-fibre support.

## Main results

* `FourierMukai.Openness.derivedFibreSupport_cone_unit_eq`,
  `FourierMukai.Openness.derivedFibreSupport_cone_counit_eq`: the derived-fibre supports of
  cones of the units, and of the counits, of two adjunctions agree.
* `FourierMukai.Openness.image_derivedFibreSupport_cones_eq`: Remark C.5 (e) for Theorem 12.3.

## References

* [GL26] Remark C.5, Lemma C.1, Theorem 12.3
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {Y₁ Y₂ : AlgebraicSpaces B S hS}
  {L : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
  {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}

/-- For two adjunctions `h h' : L ⊣ R` between `D_qc(Y₁)` and `D_qc(Y₂)`, cones in `D(Y₁)` of the
units `η_G` and `η'_G` have the same derived-fibre support: `η'_G = η_G ≫ β_{LG}` for an
automorphism `β` of `R` (Lemma C.1 (2)), so the two triangles are isomorphic. -/
theorem derivedFibreSupport_cone_unit_eq (h h' : L ⊣ R) (G : (Dqc Y₁).FullSubcategory)
    {C C' : D B S hS Y₁} {v : (R.obj (L.obj G)).obj ⟶ C} {w : C ⟶ G.obj⟦(1 : ℤ)⟧}
    {v' : (R.obj (L.obj G)).obj ⟶ C'} {w' : C' ⟶ G.obj⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (h.unit.app G).hom v w ∈ distTriang (D B S hS Y₁))
    (hT' : Triangle.mk (h'.unit.app G).hom v' w' ∈ distTriang (D B S hS Y₁)) :
    AlgebraicSpace.derivedFibreSupport Y₁ C = AlgebraicSpace.derivedFibreSupport Y₁ C' := by
  let β := FourierMukai.CategoricalPreliminaries.Adjunction.unitsComparisonIso h h'
  have hu : h'.unit.app G = h.unit.app G ≫ β.hom.app (L.obj G) := by
    rw [(FourierMukai.CategoricalPreliminaries.unitsComparisonIso_spec h h').2.1, NatTrans.comp_app,
      Functor.whiskerLeft_app]
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hT hT'
    (Arrow.isoMk (Iso.refl G.obj) ((Dqc Y₁).ι.mapIso (β.app (L.obj G)))
      (by simpa using congrArg (Dqc Y₁).ι.map hu))
  exact AlgebraicSpace.derivedFibreSupport_eq_of_iso (Triangle.π₃.mapIso e)

/-- For two adjunctions `h h' : L ⊣ R` between `D_qc(Y₁)` and `D_qc(Y₂)`, cones in `D(Y₂)` of the
counits `ε_G` and `ε'_G` have the same derived-fibre support: `ε_G = L(β_G) ≫ ε'_G` for the same
automorphism `β` of `R`. -/
theorem derivedFibreSupport_cone_counit_eq (h h' : L ⊣ R) (G : (Dqc Y₂).FullSubcategory)
    {C C' : D B S hS Y₂} {v : G.obj ⟶ C} {w : C ⟶ (L.obj (R.obj G)).obj⟦(1 : ℤ)⟧}
    {v' : G.obj ⟶ C'} {w' : C' ⟶ (L.obj (R.obj G)).obj⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (h.counit.app G).hom v w ∈ distTriang (D B S hS Y₂))
    (hT' : Triangle.mk (h'.counit.app G).hom v' w' ∈ distTriang (D B S hS Y₂)) :
    AlgebraicSpace.derivedFibreSupport Y₂ C = AlgebraicSpace.derivedFibreSupport Y₂ C' := by
  let β := FourierMukai.CategoricalPreliminaries.Adjunction.unitsComparisonIso h h'
  have hc : L.map (β.hom.app G) ≫ h'.counit.app G = h.counit.app G := by
    rw [(FourierMukai.CategoricalPreliminaries.unitsComparisonIso_spec h h').2.2.1,
      NatTrans.comp_app,
      Functor.whiskerRight_app, ← Category.assoc, ← L.map_comp, Iso.hom_inv_id_app, L.map_id,
      Category.id_comp]
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hT hT'
    (Arrow.isoMk ((Dqc Y₂).ι.mapIso (L.mapIso (β.app G))) (Iso.refl G.obj)
      (by simpa using congrArg (Dqc Y₂).ι.map hc))
  exact AlgebraicSpace.derivedFibreSupport_eq_of_iso (Triangle.π₃.mapIso e)

/-- **Remark C.5 (e)** (`cmp:rem:enhanced`) for **Theorem 12.3**
(`thm:openness_for_equivalence_fullfaithful_dbcoh`): the closed sets `f₁(Supp C₁)` and
`f₂(Supp C₂)` of the proof of Theorem 12.3, for `C₁` a cone of the unit at `G₁` and `C₂` a cone
of the counit at `G₂` of an adjunction `L ⊣ R` between `D_qc(Y₁)` and `D_qc(Y₂)`, are the same for
any two adjunctions `h h' : L ⊣ R`.  With `L ⊣ R` the adjunction `Φ_K ⊣ Φ_{K'}`, these are the
sets of `Openness.loci_eq_compl_of_cones` whose complements are `fm(K)` and `FM(K)`.

Source statement: "By \Cref{cmp:lem:units}\eqref{cmp:lem:units2}, changing the adjunction data
preserves the cones of its unit and counit up to isomorphism.  Hence, the criteria for full
faithfulness and equivalence, as well as \Cref{thm:openness_for_equivalence_fullfaithful_dbcoh},
are independent of this choice."

The library's statement of Theorem 12.3 (`isOpen_FMLocus_and_isOpen_fmLocus`) mentions no
adjunction: `fm(K)` and `FM(K)` are defined by the full faithfulness and the equivalence of the
fibre transforms, so that statement is independent of the choice by its form.  This declaration
is the independence of the closed sets of its proof.  The criteria part of item (e) is
`FourierMukai.CategoricalPreliminaries.Adjunction.isIso_unit_iff_of_adjunction` and
`FourierMukai.CategoricalPreliminaries.Adjunction.isIso_counit_iff_of_adjunction`, and the
isomorphism of the cones is
`FourierMukai.CategoricalPreliminaries.Adjunction.nonempty_iso_triangle_unit_and_counit`. -/
@[paper GL26 "cmp:rem:enhanced" "Theorem 12.3 independent of the adjunction"]
theorem image_derivedFibreSupport_cones_eq {S' : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (h h' : L ⊣ R) (G₁ : (Dqc Y₁).FullSubcategory)
    (G₂ : (Dqc Y₂).FullSubcategory) {C₁ C₁' : D B S hS Y₁} {C₂ C₂' : D B S hS Y₂}
    {v₁ : (R.obj (L.obj G₁)).obj ⟶ C₁} {w₁ : C₁ ⟶ G₁.obj⟦(1 : ℤ)⟧}
    {v₁' : (R.obj (L.obj G₁)).obj ⟶ C₁'} {w₁' : C₁' ⟶ G₁.obj⟦(1 : ℤ)⟧}
    {v₂ : G₂.obj ⟶ C₂} {w₂ : C₂ ⟶ (L.obj (R.obj G₂)).obj⟦(1 : ℤ)⟧}
    {v₂' : G₂.obj ⟶ C₂'} {w₂' : C₂' ⟶ (L.obj (R.obj G₂)).obj⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk (h.unit.app G₁).hom v₁ w₁ ∈ distTriang (D B S hS Y₁))
    (hT₁' : Triangle.mk (h'.unit.app G₁).hom v₁' w₁' ∈ distTriang (D B S hS Y₁))
    (hT₂ : Triangle.mk (h.counit.app G₂).hom v₂ w₂ ∈ distTriang (D B S hS Y₂))
    (hT₂' : Triangle.mk (h'.counit.app G₂).hom v₂' w₂' ∈ distTriang (D B S hS Y₂)) :
    ptsMap f₁ '' AlgebraicSpace.derivedFibreSupport Y₁ C₁ =
      ptsMap f₁ '' AlgebraicSpace.derivedFibreSupport Y₁ C₁' ∧
      ptsMap f₂ '' AlgebraicSpace.derivedFibreSupport Y₂ C₂ =
        ptsMap f₂ '' AlgebraicSpace.derivedFibreSupport Y₂ C₂' := by
  rw [derivedFibreSupport_cone_unit_eq h h' G₁ hT₁ hT₁',
    derivedFibreSupport_cone_counit_eq h h' G₂ hT₂ hT₂']
  exact ⟨rfl, rfl⟩

end FourierMukai.Openness

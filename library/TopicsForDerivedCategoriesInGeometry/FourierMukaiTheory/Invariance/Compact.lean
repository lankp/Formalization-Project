/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Recollement
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Induced
public import TriangulatedCategories.Basic

/-!
# GL26 Remark 2.6, (1) ⇔ (4): equivalences of `D_qc` and of `Perf`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.6** (`rmk:equivalences_induced`), over algebraic spaces.  For Noetherian algebraic
spaces `Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves coproducts:
(1) `Φ` is an equivalence iff (4) `Φ` restricts to an equivalence on `Perf`.

## Main results

* `isEquivalenceOn_perf_of_isEquivalence`: (1) ⇒ (4).  An equivalence preserves and reflects
  compact objects, and the compact objects of `D_qc(Y_i)` are the perfect ones (Stacks 09M8).
  (Exactness and coproducts are not used.)
* `isEquivalence_of_isEquivalenceOn_perf`: (4) ⇒ (1): `Φ` has a right adjoint
  (Brown representability, Stacks 0A8G, `WeakApproximability.isLeftAdjoint_of_brown`), which
  preserves coproducts because `Φ` preserves compact objects (Neeman 1996, Theorem 5.1), and the
  unit and counit are invertible at compact generators (GL26 Lemma 2.5,
  `lem:equivalence_or_fully_faithful_via_compacts`, in the form
  `Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty`).

The implications through (2) and (3) are in
`FourierMukaiTheory/Invariance/InducedEquivalence.lean`.

## References

* [GL26] Remark 2.6, Lemma 2.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 09IY, 09M8, 0A8G.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Invariance

open DCAG.AlgebraicSpace

open DCAG.CategoricalPreliminaries DCAG.Equivalence
  DCAG.RelativelyQuasiPerfect DCAG.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y₁ Y₂ : AlgebraicSpaces B S hS}
  (Φ : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)

/-- **Remark 2.6, (1) ⇒ (4)** (`rmk:equivalences_induced`): an equivalence
`Φ : D_qc(Y₁) ⟶ D_qc(Y₂)`, for `Y_i` quasi-compact quasi-separated, restricts to an equivalence
`Perf(Y₁) ⟶ Perf(Y₂)`. -/
theorem isEquivalenceOn_perf_of_isEquivalence (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hY₁qs : IsQuasiSeparatedSpace Y₁)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1)
    (hY₂qs : IsQuasiSeparatedSpace Y₂) [Φ.IsEquivalence] :
    IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ Perf Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory ↦ Perf Y₂ A.obj) Φ := by
  have hadd : Φ.asEquivalence.functor.Additive :=
    DCAG.CategoricalPreliminaries.Adjunction.additive_leftAdjoint_of_pretriangulated
      Φ.asEquivalence.toAdjunction
  have hcomp : ∀ P : (Dqc Y₁).FullSubcategory,
      IsCompactAb.{u} (Φ.obj P) ↔ IsCompactAb.{u} P :=
    fun P ↦ isCompactAb_functor_obj_iff Φ.asEquivalence P
  have hperf : ∀ P : (Dqc Y₁).FullSubcategory, Perf Y₂ (Φ.obj P).obj ↔ Perf Y₁ P.obj := fun P ↦
    (isCompactAb_iff_perf hY₂qc hY₂qs (Φ.obj P)).symm.trans
      ((hcomp P).trans (isCompactAb_iff_perf hY₁qc hY₁qs P))
  refine isEquivalenceOn_of_fullyFaithfulOn
    (fullyFaithfulOn_of_full_faithful fun A hA ↦ (hperf A).2 hA) fun Bq hB ↦ ?_
  let e : Φ.obj (Φ.asEquivalence.inverse.obj Bq) ≅ Bq := Φ.asEquivalence.counitIso.app Bq
  have : (Perf Y₂).IsClosedUnderIsomorphisms := inferInstance
  exact ⟨_, (hperf _).1 ((Perf Y₂).prop_of_iso ((Dqc Y₂).ι.mapIso e.symm) hB), ⟨e.symm⟩⟩

/-- **Brown representability for `D_qc`** (Stacks 0A8G; Neeman 1996, Theorem 4.1): for `Y₁`
quasi-compact quasi-separated, an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves
coproducts has a right adjoint (`D_qc(Y₁)` has a compact generator, Stacks 09IY). -/
theorem isLeftAdjoint_of_preservesCoproducts (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hY₁qs : IsQuasiSeparatedSpace Y₁) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) Φ) : Φ.IsLeftAdjoint := by
  have : HasCoproducts.{u} (Dqc Y₁).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) Y₁.1
    Y₁.2
  obtain ⟨G₁, hG₁c, hG₁⟩ := exists_compactGenerator hY₁qc hY₁qs
  exact WeakApproximability.isLeftAdjoint_of_brown Φ hΦ G₁
    ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb G₁).2 hG₁c) hG₁

/-- **Remark 2.6, (4) ⇒ (1), for a left adjoint**: an exact left adjoint `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)`
restricting to an equivalence `Perf(Y₁) ⟶ Perf(Y₂)` is an equivalence.  Since `Φ` preserves the
perfect complexes, which are the compact objects, its right adjoint preserves coproducts
([Nee96, Theorem 5.1]); an exact functor with such an adjoint is an equivalence if it is one on the
compact objects (`isEquivalence_iff_isEquivalenceOn_compactObjectProperty`, [GL26, Lemma 2.5]). -/
theorem isEquivalence_of_isEquivalenceOn_perf_of_adjunction
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hY₁qs : IsQuasiSeparatedSpace Y₁)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1)
    (hY₂qs : IsQuasiSeparatedSpace Y₂) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory} (adj : Φ ⊣ R)
    (h : IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ Perf Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory ↦ Perf Y₂ A.obj) Φ) : Φ.IsEquivalence := by
  have : HasCoproducts.{u} (Dqc Y₁).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) Y₁.1
    Y₁.2
  have : HasCoproducts.{u} (Dqc Y₂).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) Y₂.1
    Y₂.2
  obtain ⟨G₁, hG₁c, hG₁⟩ := exists_compactGenerator hY₁qc hY₁qs
  obtain ⟨G₂, hG₂c, hG₂⟩ := exists_compactGenerator hY₂qc hY₂qs
  have hc₁ := compactObjectProperty_eq hY₁qc hY₁qs
  have hc₂ := compactObjectProperty_eq hY₂qc hY₂qs
  have hFc : ∀ A : (Dqc Y₁).FullSubcategory, IsCompactAb.{u} A →
      IsCompactAb.{u} (Φ.obj A) := fun A hA ↦
    (isCompactAb_iff_perf hY₂qc hY₂qs _).2
      ((CategoricalPreliminaries.fullyFaithfulOn_iff_exists.1 h.fullyFaithfulOn).choose A
        ((isCompactAb_iff_perf hY₁qc hY₁qs A).1 hA))
  have h' : IsEquivalenceOn (compactObjectProperty.{u} (Dqc Y₁).FullSubcategory)
      (compactObjectProperty.{u} (Dqc Y₂).FullSubcategory) Φ := by
    rw [hc₁, hc₂]
    exact h
  -- the right adjoint of a functor that preserves compact objects preserves coproducts
  have := preservesCoproducts_of_compact adj hG₁c hG₁ hFc
  exact (isEquivalence_iff_isEquivalenceOn_compactObjectProperty adj hG₁c hG₁ hG₂c hG₂).2 h'

/-- **Remark 2.6, (4) ⇒ (1)** (`rmk:equivalences_induced`): let `Y₁`, `Y₂` be quasi-compact
quasi-separated algebraic spaces and `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` an exact functor that preserves
coproducts.  If `Φ` restricts to an equivalence `Perf(Y₁) ⟶ Perf(Y₂)`, then `Φ` is an equivalence.
By Brown representability `Φ` has a right adjoint, and
`isEquivalence_of_isEquivalenceOn_perf_of_adjunction` applies. -/
theorem isEquivalence_of_isEquivalenceOn_perf (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1)
    (hY₁qs : IsQuasiSeparatedSpace Y₁)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1)
    (hY₂qs : IsQuasiSeparatedSpace Y₂) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) Φ)
    (h : IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ Perf Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory ↦ Perf Y₂ A.obj) Φ) : Φ.IsEquivalence :=
  have := isLeftAdjoint_of_preservesCoproducts Φ hY₁qc
    hY₁qs hΦ
  isEquivalence_of_isEquivalenceOn_perf_of_adjunction Φ hY₁qc
    hY₁qs hY₂qc hY₂qs (Adjunction.ofIsLeftAdjoint Φ) h

end DCAG.Invariance

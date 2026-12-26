/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Gluing
import FourierMukai.WeakApproximability.GluedTStructure
import FourierMukai.WeakApproximability.PreferredClassTransport
import FourierMukai.WeakApproximability.TStructureExt

/-!
# The glued `t`-structure and the preferred equivalence class

Let `D_Z → D → D_U` be a recollement.  Replacing the `t`-structures on `D_Z` and `D_U` by
equivalent ones changes the glued `t`-structure only up to equivalence.  If `D_Z` and `D_U` are
weakly approximable and `D` has a compact generator `G'` with `Hom(G', G'[n]) = 0` for `n ≫ 0`,
then the gluing of two `t`-structures of the preferred classes of `D_Z` and `D_U` is in the
preferred class of `D` [LP26, proof of Proposition 5.8].

Every `t`-structure of the preferred class of a weakly approximable category is part of weak
approximation data [Burke/Neeman/Pauwels:2023, Lemma 3.7].

## Main results

* `FourierMukai.WeakApproximability.tStructureEquivalent_of_inPreferredClass`,
  `FourierMukai.WeakApproximability.inPreferredClass_of_weakApproximationData_univ`: the preferred
  class is the equivalence class of the `t`-structure of any weak approximation data.
* `FourierMukai.WeakApproximability.exists_weakApproximationData_of_inPreferredClass`: every
  `t`-structure of the preferred class is part of weak approximation data.
* `FourierMukai.WeakApproximability.tStructureEquivalent_gluedTStructure`: gluing respects
  equivalence.
* `FourierMukai.WeakApproximability.inPreferredClass_gluedTStructure`: the glued `t`-structure of
  two preferred ones is preferred.

## Implementation notes

Direct sums are indexed by a universe `w` independent of the Hom universes, the form for
AxiomMath's `D(𝒪_X)`.  The statements are first proved for categories with morphisms in `Type w`
and carried over by triangulated models
(`exists_triangulatedEquivalence_of_locallySmall`).

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
* [Burke/Neeman/Pauwels:2023] J. Burke, A. Neeman, B. Pauwels, *Gluing approximable
  triangulated categories*, Forum Math. Sigma (2023).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open FourierMukai.PreferredEquivalence

namespace FourierMukai.WeakApproximability

universe w v v' u u' uZ uD uU vZ vD vU

/-! ### Equivalence of `t`-structures -/

section Single

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Neeman's equivalence of `t`-structures (Definition 2.9), in every degree: there is `N ≥ 0`
with `t₁^{≤ k} ⊆ t₂^{≤ k + N}` and `t₂^{≤ k} ⊆ t₁^{≤ k + N}` for all `k`. -/
theorem exists_le_le_of_tStructureEquivalent {t₁ t₂ : TStructure C}
    (h : TStructureEquivalent t₁ t₂) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ k : ℤ, t₁.le k ≤ t₂.le (k + N) ∧ t₂.le k ≤ t₁.le (k + N) := by
  obtain ⟨n, hn, h₁, h₂⟩ := h
  refine ⟨n, hn.le, fun k => ⟨?_, ?_⟩⟩
  · have := shift_aisle_inclusion h₁ (-(k + n))
    rwa [show -n - -(k + n) = k by ring, show (0 : ℤ) - -(k + n) = k + n by ring] at this
  · have := shift_aisle_inclusion h₂ (-k)
    rwa [show (0 : ℤ) - -k = k by ring, show n - -k = k + n by ring] at this

/-- The preferred class is closed under Neeman's equivalence. -/
theorem inPreferredClass_of_tStructureEquivalent {t t' : TStructure C}
    (h : InPreferredClass.{w} t) (h' : TStructureEquivalent t' t) :
    InPreferredClass.{w} t' := by
  obtain ⟨G, tG, hGc, hGg, htG, heq⟩ := h
  exact ⟨G, tG, hGc, hGg, htG, tStructureEquivalent_trans h' heq⟩

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  (e : C ≌ D) [e.functor.Additive] [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ]
  [e.functor.IsTriangulated] [e.inverse.IsTriangulated]

/-- A `t`-structure whose transport along a triangulated equivalence is in the preferred class is
in the preferred class. -/
theorem inPreferredClass_of_transport {t : TStructure C}
    (h : InPreferredClass.{w} (transportTStructure e t)) :
    InPreferredClass.{w} t := by
  have heq : transportTStructure e.symm (transportTStructure e t) = t := by
    apply FourierMukai.WeakApproximability.TStructure.ext_le_zero
    funext Y
    exact propext ⟨fun h => (t.le 0).prop_of_iso (e.unitIso.app Y).symm h,
      fun h => (t.le 0).prop_of_iso (e.unitIso.app Y) h⟩
  exact heq ▸ inPreferredClass_transport_symm e h

omit [e.inverse.IsTriangulated] in
/-- `t`-structures whose transports along a triangulated equivalence are equivalent are
equivalent. -/
theorem tStructureEquivalent_of_transport {t₁ t₂ : TStructure C}
    (h : TStructureEquivalent (transportTStructure e t₁)
      (transportTStructure e t₂)) : TStructureEquivalent t₁ t₂ := by
  obtain ⟨n, hn, hle, hge⟩ := h
  exact ⟨n, hn,
    fun X hX => (t₂.le 0).prop_of_iso (e.unitIso.app X).symm
      (hle (e.functor.obj X) ((t₁.le (-n)).prop_of_iso (e.unitIso.app X) hX)),
    fun X hX => (t₁.le n).prop_of_iso (e.unitIso.app X).symm
      (hge (e.functor.obj X) ((t₂.le 0).prop_of_iso (e.unitIso.app X) hX))⟩

end Single

/-! ### The preferred class of a weakly approximable category -/

section Preferred

/-- **The preferred class consists of the `t`-structures equivalent to that of any weak
approximation data** (Neeman, Facts 1.26(i), Proposition 3.6 and Remark 2.11), for direct sums
indexed by the Hom universe.  Two compactly generated `t`-structures are equivalent by Stacks 09SR
(`CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting`, from
AxiomMath/Stacks). -/
theorem tStructureEquivalent_of_inPreferredClass_of_weakApproximationData {C : Type u}
    [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [CategoryTheory.IsTriangulated C] [HasCoproducts.{v} C]
    (W : WeakApproximationData.{v} C) {t : TStructure C}
    (ht : InPreferredClass.{v} t) :
    TStructureEquivalent t W.t := by
  obtain ⟨G, tG, hGc, hGg, htG, heq⟩ := ht
  have h₁ := tStructureEquivalent_compactlyGenerated W _
    (compactTStructure_le_zero W.G W.G_compact)
  have h₂ := tStructureEquivalent_of_isClassicalGeneratorOnCompacts _ _ W.G G
    (compactTStructure_le_zero W.G W.G_compact) htG
    (CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting W.G_compact
      W.G_isZeroDetecting)
    (CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting hGc hGg) W.G_compact
      hGc
  exact tStructureEquivalent_trans heq
    (tStructureEquivalent_symm (tStructureEquivalent_trans h₁ h₂))

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [LocallySmall.{w} C] [HasCoproducts.{w} C]

/-- **A `t`-structure of the preferred class is equivalent to the `t`-structure of any weak
approximation data** (Neeman, Facts 1.26(i), Proposition 3.6 and Remark 2.11), for a coproduct
universe `w` independent of the Hom universe. -/
theorem tStructureEquivalent_of_inPreferredClass
    (W : WeakApproximationData.{w} C) {t : TStructure C}
    (ht : InPreferredClass.{w} t) : TStructureEquivalent t W.t := by
  obtain ⟨D', _, _, _, _, _, _, eD, _, _, _, _, _, _, hD'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} C
  have := hD' inferInstance
  have : HasCoproducts.{w} D' := hasCoproducts_of_equivalence eD
  exact tStructureEquivalent_of_transport eD
    (tStructureEquivalent_of_inPreferredClass_of_weakApproximationData
      (W.transport eD) (inPreferredClass_transport eD ht))

/-- **The `t`-structure of weak approximation data is in the preferred class** (Neeman,
Facts 1.26(i); [Burke/Neeman/Pauwels:2023, Lemma 3.7]), for a coproduct universe `w`. -/
theorem inPreferredClass_of_weakApproximationData_univ (W : WeakApproximationData.{w} C) :
    InPreferredClass.{w} W.t := by
  obtain ⟨D', _, _, _, _, _, _, eD, _, _, _, _, _, _, hD'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} C
  have := hD' inferInstance
  have : HasCoproducts.{w} D' := hasCoproducts_of_equivalence eD
  exact inPreferredClass_of_transport eD (inPreferredClass_of_weakApproximationData
    (W.transport eD))

/-- **Every `t`-structure of the preferred class of a weakly approximable category is part of weak
approximation data** [Burke/Neeman/Pauwels:2023, Lemma 3.7]. -/
theorem exists_weakApproximationData_of_inPreferredClass (h : IsWeaklyApproximable.{w} C)
    {t : TStructure C} (ht : InPreferredClass.{w} t) :
    ∃ W : WeakApproximationData.{w} C, W.t = t := by
  obtain ⟨W⟩ := h
  obtain ⟨D', _, _, _, _, _, _, eD, _, _, _, _, _, _, hD'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} C
  have := hD' inferInstance
  have : HasCoproducts.{w} D' := hasCoproducts_of_equivalence eD
  let W' := (W.transport eD).rebaseTStructure
    (transportTStructure eD t) (tStructureEquivalent_symm
      (tStructureEquivalent_transport eD
        (tStructureEquivalent_of_inPreferredClass W ht)))
  -- back along `eD⁻¹`
  let : eD.symm.functor.CommShift ℤ := inferInstanceAs (eD.inverse.CommShift ℤ)
  let : eD.symm.inverse.CommShift ℤ := inferInstanceAs (eD.functor.CommShift ℤ)
  have : eD.inverse.Additive := eD.toAdjunction.right_adjoint_additive
  have : eD.symm.functor.Additive := inferInstanceAs eD.inverse.Additive
  have : eD.symm.functor.IsTriangulated := inferInstanceAs eD.inverse.IsTriangulated
  refine ⟨W'.transport eD.symm, ?_⟩
  apply FourierMukai.WeakApproximability.TStructure.ext_le_zero
  funext Y
  exact propext ⟨fun h => (t.le 0).prop_of_iso (eD.unitIso.app Y).symm h,
    fun h => (t.le 0).prop_of_iso (eD.unitIso.app Y) h⟩

end Preferred

/-! ### The glued `t`-structure -/

section Glued

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

/-- **Replacing the outer `t`-structures of a recollement by equivalent ones changes the glued
`t`-structure only up to equivalence** [LP26, proof of Proposition 5.8]: by the description of its
aisles (Lemma 4.2), with the maximum of the two bounds. -/
theorem tStructureEquivalent_gluedTStructure (R : Recollement DZ D DU) {tZ tZ' : TStructure DZ}
    {tU tU' : TStructure DU} (hZ : TStructureEquivalent tZ tZ')
    (hU : TStructureEquivalent tU tU') :
    TStructureEquivalent (R.gluedTStructure tZ tU) (R.gluedTStructure tZ' tU') := by
  obtain ⟨n, hn, h₁, h₂⟩ := hZ
  obtain ⟨m, hm, h₃, h₄⟩ := hU
  refine ⟨max n m, by omega, fun E hE => ?_, fun E hE => ?_⟩
  · exact ⟨h₁ _ (tZ.le_monotone (by omega) _ hE.1), h₃ _ (tU.le_monotone (by omega) _ hE.2)⟩
  · exact ⟨tZ.le_monotone (le_max_left _ _) _ (h₂ _ hE.1),
      tU.le_monotone (le_max_right _ _) _ (h₄ _ hE.2)⟩

/-- **The gluing of two `t`-structures of the preferred classes is in the preferred class**
[LP26, proof of Proposition 5.8], for direct sums indexed by the common Hom universe.  The
`t`-structure of the weak approximation data of Theorem 1.1 is glued from `t`-structures of the
preferred classes (Setup 4.4), so `tStructureEquivalent_gluedTStructure` applies. -/
theorem inPreferredClass_gluedTStructure_of_hom {DZ : Type uZ} {D : Type uD} {DU : Type uU}
    [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
    [Preadditive DZ] [Preadditive D] [Preadditive DU]
    [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
    [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
    [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
    [∀ (n : ℤ), (shiftFunctor D n).Additive]
    [∀ (n : ℤ), (shiftFunctor DU n).Additive]
    [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
    [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
    [CategoryTheory.IsTriangulated DU]
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    (R : Recollement DZ D DU) (hZ : IsWeaklyApproximable.{v} DZ)
    (hU : IsWeaklyApproximable.{v} DU)
    (G' : D) (hG'c : IsCompactAb.{v} G') (hG'g : IsZeroDetecting G')
    (hG' : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0)
    {tZ : TStructure DZ} {tU : TStructure DU} (htZ : InPreferredClass.{v} tZ)
    (htU : InPreferredClass.{v} tU) : InPreferredClass.{v} (R.gluedTStructure tZ tU) := by
  have ⟨WU⟩ := hU
  obtain ⟨S, rfl, -, -⟩ := exists_gluingSetup R hZ hU G' hG'c hG'g hG'
    WU.G WU.G_compact WU.G_isZeroDetecting
  obtain ⟨W, hW, -, -⟩ := exists_weakApproximationData_of_setup S
  have hD : S.tD = S.R.gluedTStructure S.tZ S.tU :=
    FourierMukai.WeakApproximability.TStructure.ext_le_zero S.tD_glued
  obtain ⟨G, tG, hGc, hGg, htG, h⟩ := inPreferredClass_of_weakApproximationData W
  exact ⟨G, tG, hGc, hGg, htG, tStructureEquivalent_trans
    (tStructureEquivalent_gluedTStructure S.R
      (tStructureEquivalent_of_inPreferredClass_of_weakApproximationData S.dataZ htZ)
      (tStructureEquivalent_of_inPreferredClass_of_weakApproximationData S.dataU htU))
    (hD ▸ hW ▸ h)⟩

variable [LocallySmall.{w} DZ] [LocallySmall.{w} D] [LocallySmall.{w} DU]
  [HasCoproducts.{w} DZ] [HasCoproducts.{w} D] [HasCoproducts.{w} DU]

/-- **The gluing of two `t`-structures of the preferred classes is in the preferred class**
[LP26, proof of Proposition 5.8].  Let `D_Z → D → D_U` be a recollement of triangulated categories
with small direct sums, with `D_Z` and `D_U` weakly approximable, and `G'` a compact generator of
`D` with `Hom(G', G'[n]) = 0` for `n ≫ 0`.  If `t_Z` and `t_U` are in the preferred equivalence
classes of `D_Z` and `D_U`, their gluing is in that of `D`.  Direct sums are indexed by a universe
`w` independent of the Hom universes. -/
theorem inPreferredClass_gluedTStructure (R : Recollement DZ D DU)
    (hZ : IsWeaklyApproximable.{w} DZ) (hU : IsWeaklyApproximable.{w} DU)
    (G' : D) (hG'c : IsCompactAb.{w} G') (hG'g : IsZeroDetecting G')
    (hG' : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0)
    {tZ : TStructure DZ} {tU : TStructure DU} (htZ : InPreferredClass.{w} tZ)
    (htU : InPreferredClass.{w} tU) :
    InPreferredClass.{w} (R.gluedTStructure tZ tU) := by
  obtain ⟨DZ', _, _, _, _, _, _, eZ, _, _, _, _, _, _, hZ'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} DZ
  obtain ⟨D', _, _, _, _, _, _, eD, _, _, _, _, _, _, hD'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} D
  obtain ⟨DU', _, _, _, _, _, _, eU, _, _, _, _, _, _, hU'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} DU
  have := hZ' inferInstance
  have := hD' inferInstance
  have := hU' inferInstance
  have : HasCoproducts.{w} DZ' := hasCoproducts_of_equivalence eZ
  have : HasCoproducts.{w} D' := hasCoproducts_of_equivalence eD
  have : HasCoproducts.{w} DU' := hasCoproducts_of_equivalence eU
  have h := inPreferredClass_gluedTStructure_of_hom (Recollement.transport eZ eD eU R)
    ((isWeaklyApproximable_iff_of_equivalence eZ).1 hZ)
    ((isWeaklyApproximable_iff_of_equivalence eU).1 hU)
    (eD.functor.obj G')
    ((isCompactAb_functor_obj_iff eD G').2 hG'c)
    ((isZeroDetecting_functor_obj_iff eD G').2 hG'g)
    (by simpa only [homShift_vanishing_iff] using hG')
    (inPreferredClass_transport eZ htZ)
    (inPreferredClass_transport eU htU)
  have heq : transportTStructure eD (R.gluedTStructure tZ tU) =
      (Recollement.transport eZ eD eU R).gluedTStructure
        (transportTStructure eZ tZ) (transportTStructure eU tU) := by
    apply FourierMukai.WeakApproximability.TStructure.ext_le_zero
    funext Y
    exact propext
      ⟨fun h => ⟨(tZ.le 0).prop_of_iso (eZ.unitIso.app _) h.1,
        (tU.le 0).prop_of_iso (eU.unitIso.app _) h.2⟩,
      fun h => ⟨(tZ.le 0).prop_of_iso (eZ.unitIso.app _).symm h.1,
        (tU.le 0).prop_of_iso (eU.unitIso.app _).symm h.2⟩⟩
  exact inPreferredClass_of_transport eD (heq ▸ h)

end Glued

end FourierMukai.WeakApproximability

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.WeakApproximability.GluedTStructure
public import TriangulatedCategories.WeakApproximability.Gluing
public import TriangulatedCategories.WeakApproximability.PreferredClassTransport
public import TriangulatedCategories.WeakApproximability.TStructureExt

/-!
# The glued `t`-structure and the preferred equivalence class

Let `D_Z → D → D_U` be a recollement.  Replacing the `t`-structures on `D_Z` and `D_U` by
equivalent ones changes the glued `t`-structure only up to equivalence.  If `D_Z` and `D_U` are
weakly approximable and `D` has a compact generator `G'` with `Hom(G', G'[n]) = 0` for `n ≫ 0`,
then the gluing of two `t`-structures of the preferred classes of `D_Z` and `D_U` is in the
preferred class of `D` [LP26, proof of Proposition 5.8].

Every `t`-structure of the preferred class of a weakly approximable category is part of weak
approximation data [BNP23, Lemma 3.7].

## Main results

* `DCAG.WeakApproximability.tStructureEquivalent_of_inPreferredClass`,
  `DCAG.WeakApproximability.inPreferredClass_of_weakApproximationData_univ`: the preferred
  class is the equivalence class of the `t`-structure of any weak approximation data.
* `DCAG.WeakApproximability.exists_weakApproximationData_of_inPreferredClass`: every
  `t`-structure of the preferred class is part of weak approximation data.
* `DCAG.WeakApproximability.tStructureEquivalent_gluedTStructure`: gluing respects
  equivalence.
* `DCAG.WeakApproximability.tStructureEquivalent_gluedTStructure_of_le`: a `t`-structure
  on `D` compatible with `i^*` and `j_!`, and with `i_*` up to a bound, is equivalent to the glued
  one.
* `DCAG.WeakApproximability.transportTStructure_gluedTStructure`: transport along
  triangulated equivalences commutes with gluing.
* `DCAG.WeakApproximability.inPreferredClass_gluedTStructure`: the glued `t`-structure of
  two preferred ones is preferred.
* `DCAG.WeakApproximability.exists_weakApproximationData_of_recollement_of_le`: a
  `t`-structure compatible with a recollement up to a bound is that of weak approximation data.

## Implementation notes

Direct sums are indexed by a universe `w` independent of the Hom universes, as is needed for the
derived category `D(𝒪_X)` of an algebraic space.  The statements are first proved for categories
with morphisms in `Type w` and carried over by triangulated models
(`exists_triangulatedEquivalence_of_locallySmall`).

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
* [BNP23] J. Burke, A. Neeman, B. Pauwels, *Gluing approximable
  triangulated categories*, Forum Math. Sigma (2023).
* [Nee26] A. Neeman, *Triangulated categories with a single compact generator, and two Brown
  representability theorems*, Invent. Math. (2026).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open DCAG.PreferredEquivalence

namespace DCAG.WeakApproximability

universe w v v' u u' uZ uD uU vZ vD vU uZ' uD' uU' vZ' vD' vU'

/-! ### Equivalence of `t`-structures -/

section Single

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The equivalence of `t`-structures ([Nee24, Definition 2.9]), in every degree: there is `N ≥ 0`
with `t₁^{≤ k} ⊆ t₂^{≤ k + N}` and `t₂^{≤ k} ⊆ t₁^{≤ k + N}` for all `k`. -/
theorem exists_le_le_of_tStructureEquivalent {t₁ t₂ : TStructure C}
    (h : TStructureEquivalent t₁ t₂) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ k : ℤ, t₁.le k ≤ t₂.le (k + N) ∧ t₂.le k ≤ t₁.le (k + N) := by
  obtain ⟨n, hn, h₁, h₂⟩ := tStructureEquivalent_iff.mp h
  refine ⟨n, hn.le, fun k ↦ ⟨?_, ?_⟩⟩
  · have := shift_aisle_inclusion h₁ (-(k + n))
    rwa [show -n - -(k + n) = k by ring, show (0 : ℤ) - -(k + n) = k + n by ring] at this
  · have := shift_aisle_inclusion h₂ (-k)
    rwa [show (0 : ℤ) - -k = k by ring, show n - -k = k + n by ring] at this

/-- A `t`-structure equivalent to one of the preferred class is in the preferred class. -/
theorem inPreferredClass_of_tStructureEquivalent {t t' : TStructure C}
    (h : InPreferredClass.{w} t) (h' : TStructureEquivalent t' t) :
    InPreferredClass.{w} t' := by
  obtain ⟨G, tG, hGc, hGg, htG, heq⟩ := inPreferredClass_iff.mp h
  exact inPreferredClass_iff.mpr ⟨G, tG, hGc, hGg, htG, tStructureEquivalent_trans h' heq⟩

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
    apply DCAG.WeakApproximability.TStructure.ext_le_zero
    funext Y
    rw [transportTStructure_le, transportTStructure_le]
    exact propext ⟨fun h ↦ (t.le 0).prop_of_iso (e.unitIso.app Y).symm h,
      fun h ↦ (t.le 0).prop_of_iso (e.unitIso.app Y) h⟩
  exact heq ▸ inPreferredClass_transport_symm e h

omit [e.inverse.IsTriangulated] in
/-- `t`-structures whose transports along a triangulated equivalence are equivalent are
equivalent. -/
theorem tStructureEquivalent_of_transport {t₁ t₂ : TStructure C}
    (h : TStructureEquivalent (transportTStructure e t₁)
      (transportTStructure e t₂)) : TStructureEquivalent t₁ t₂ := by
  obtain ⟨n, hn, hle, hge⟩ := tStructureEquivalent_iff.mp h
  refine tStructureEquivalent_iff.mpr ⟨n, hn,
    fun X hX ↦ (t₂.le 0).prop_of_iso (e.unitIso.app X).symm ?_,
    fun X hX ↦ (t₁.le n).prop_of_iso (e.unitIso.app X).symm ?_⟩
  · exact (transportTStructure_le e t₂ _ _).mp (hle (e.functor.obj X)
      ((transportTStructure_le e t₁ _ _).mpr ((t₁.le (-n)).prop_of_iso (e.unitIso.app X) hX)))
  · exact (transportTStructure_le e t₁ _ _).mp (hge (e.functor.obj X)
      ((transportTStructure_le e t₂ _ _).mpr ((t₂.le 0).prop_of_iso (e.unitIso.app X) hX)))

end Single

/-! ### The preferred class of a weakly approximable category -/

section Preferred

/-- **The preferred class consists of the `t`-structures equivalent to that of any weak
approximation data** ([Nee26, Facts 1.26(i)]; [Nee24, Reminder 2.11]), for
direct sums indexed by the Hom universe.  The `t`-structures compactly generated by two compact
generators are equivalent, since each of the two is finitely built from the other
(`CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting`). -/
theorem tStructureEquivalent_of_inPreferredClass_of_weakApproximationData {C : Type u}
    [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [CategoryTheory.IsTriangulated C] [HasCoproducts.{v} C]
    (W : WeakApproximationData.{v} C) {t : TStructure C}
    (ht : InPreferredClass.{v} t) :
    TStructureEquivalent t W.t := by
  obtain ⟨G, tG, hGc, hGg, htG, heq⟩ := inPreferredClass_iff.mp ht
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
approximation data** ([Nee26, Facts 1.26(i)]; [Nee24, Reminder 2.11]), for
a coproduct universe `w` independent of the Hom universe. -/
theorem tStructureEquivalent_of_inPreferredClass
    (W : WeakApproximationData.{w} C) {t : TStructure C}
    (ht : InPreferredClass.{w} t) : TStructureEquivalent t W.t := by
  obtain ⟨D', _, _, _, _, _, _, eD, _, _, _, _, _, _, hD'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} C
  have := hD' inferInstance
  have : HasCoproducts.{w} D' := hasCoproducts_of_equivalence eD
  have h := tStructureEquivalent_of_inPreferredClass_of_weakApproximationData
    (W.transport eD) (inPreferredClass_transport eD ht)
  rw [WeakApproximationData.transport_t] at h
  exact tStructureEquivalent_of_transport eD h

/-- **The `t`-structure of weak approximation data is in the preferred class**
([Nee26, Facts 1.26(i)]), for a coproduct universe `w`. -/
theorem inPreferredClass_of_weakApproximationData_univ (W : WeakApproximationData.{w} C) :
    InPreferredClass.{w} W.t := by
  obtain ⟨D', _, _, _, _, _, _, eD, _, _, _, _, _, _, hD'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} C
  have := hD' inferInstance
  have : HasCoproducts.{w} D' := hasCoproducts_of_equivalence eD
  have h := inPreferredClass_of_weakApproximationData (W.transport eD)
  rw [WeakApproximationData.transport_t] at h
  exact inPreferredClass_of_transport eD h

/-- **Every `t`-structure of the preferred class of a weakly approximable category is part of weak
approximation data** [BNP23, Lemma 3.7]. -/
theorem exists_weakApproximationData_of_inPreferredClass (h : IsWeaklyApproximable.{w} C)
    {t : TStructure C} (ht : InPreferredClass.{w} t) :
    ∃ W : WeakApproximationData.{w} C, W.t = t := by
  obtain ⟨W⟩ := (isWeaklyApproximable_iff C).mp h
  obtain ⟨D', _, _, _, _, _, _, eD, _, _, _, _, _, _, hD'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} C
  have := hD' inferInstance
  let W' := (W.transport eD).rebaseTStructure
    (transportTStructure eD t) (tStructureEquivalent_symm (by
      rw [WeakApproximationData.transport_t]
      exact tStructureEquivalent_transport eD (tStructureEquivalent_of_inPreferredClass W ht)))
  -- back along `eD⁻¹`
  refine ⟨W'.transport eD.symm, ?_⟩
  apply DCAG.WeakApproximability.TStructure.ext_le_zero
  funext Y
  rw [WeakApproximationData.transport_t, transportTStructure_le,
    WeakApproximationData.rebaseTStructure_t, transportTStructure_le]
  exact propext ⟨fun h ↦ (t.le 0).prop_of_iso (eD.unitIso.app Y).symm h,
    fun h ↦ (t.le 0).prop_of_iso (eD.unitIso.app Y) h⟩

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
`t`-structure only up to equivalence** [LP26, proof of Proposition 5.8]: `E` lies in the glued aisle
of degree `n` if and only if `i^*E ∈ D_Z^{≤ n}` and `j^*E ∈ D_U^{≤ n}`, so the maximum of the two
bounds is one for the glued `t`-structures. -/
theorem tStructureEquivalent_gluedTStructure (R : Recollement DZ D DU) {tZ tZ' : TStructure DZ}
    {tU tU' : TStructure DU} (hZ : TStructureEquivalent tZ tZ')
    (hU : TStructureEquivalent tU tU') :
    TStructureEquivalent (R.gluedTStructure tZ tU) (R.gluedTStructure tZ' tU') := by
  obtain ⟨n, hn, h₁, h₂⟩ := tStructureEquivalent_iff.mp hZ
  obtain ⟨m, hm, h₃, h₄⟩ := tStructureEquivalent_iff.mp hU
  refine tStructureEquivalent_iff.mpr ⟨max n m, by lia, fun E hE ↦ ?_, fun E hE ↦ ?_⟩ <;>
    rw [Recollement.gluedTStructure_le, gluedLe_iff] at hE ⊢
  · exact ⟨h₁ _ (tZ.le_monotone (by lia) _ hE.1), h₃ _ (tU.le_monotone (by lia) _ hE.2)⟩
  · exact ⟨tZ.le_monotone (le_max_left _ _) _ (h₂ _ hE.1),
      tU.le_monotone (le_max_right _ _) _ (h₄ _ hE.2)⟩

/-- **The gluing of two `t`-structures of the preferred classes is in the preferred class**
[LP26, proof of Proposition 5.8], for direct sums indexed by the common Hom universe.  The category
`D` has weak approximation data whose `t`-structure is glued from `t`-structures of the preferred
classes (`exists_gluingSetup`, `exists_weakApproximationData_of_setup`), so
`tStructureEquivalent_gluedTStructure` applies. -/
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
  have ⟨WU⟩ := (isWeaklyApproximable_iff DU).mp hU
  obtain ⟨S, rfl, -, -⟩ := exists_gluingSetup R hZ hU G' hG'c hG'g hG'
    WU.G WU.G_compact WU.G_isZeroDetecting
  obtain ⟨W, hW, -, -⟩ := exists_weakApproximationData_of_setup S
  have hD : S.tD = S.R.gluedTStructure S.tZ S.tU :=
    DCAG.WeakApproximability.TStructure.ext_le_zero
      (S.tD_glued.trans (S.R.gluedTStructure_le S.tZ S.tU 0).symm)
  obtain ⟨G, tG, hGc, hGg, htG, h⟩ :=
    inPreferredClass_iff.mp (inPreferredClass_of_weakApproximationData W)
  have hZ' := tStructureEquivalent_of_inPreferredClass_of_weakApproximationData S.dataZ htZ
  have hU' := tStructureEquivalent_of_inPreferredClass_of_weakApproximationData S.dataU htU
  rw [S.dataZ_t] at hZ'
  rw [S.dataU_t] at hU'
  exact inPreferredClass_iff.mpr ⟨G, tG, hGc, hGg, htG, tStructureEquivalent_trans
    (tStructureEquivalent_gluedTStructure S.R hZ' hU')
    (hD ▸ hW ▸ h)⟩

/-- Let `R` be a recollement `D_Z → D → D_U` with `t`-structures on its three categories.  Suppose
that `i^*` maps `D^{≤ 0}` into `D_Z^{≤ 0}`, that `i_*` maps `D_Z^{≤ 0}` into `D^{≤ r}` for some
`r ≥ 0`, and that `j_!` preserves and reflects the aisles.  Then the `t`-structure of `D` is
equivalent to the glued one [LP26, proof of Proposition 5.8]. -/
theorem tStructureEquivalent_gluedTStructure_of_le (R : Recollement DZ D DU) (tZ : TStructure DZ)
    (tD : TStructure D) (tU : TStructure DU) {r : ℤ} (hr : 0 ≤ r)
    (hI : ∀ E : D, tD.le 0 E → tZ.le 0 (R.iStar.obj E))
    (hL : ∀ M : DZ, tZ.le 0 M → tD.le r (R.iLower.obj M))
    (hJ : ∀ (M : DU) (n : ℤ), tD.le n (R.jShriek.obj M) ↔ tU.le n M) :
    TStructureEquivalent (R.gluedTStructure tZ tU) tD := by
  -- the glued aisle lies in `D^{≤ r}`
  have h₁ : (R.gluedTStructure tZ tU).le 0 ≤ tD.le r := by
    intro E hE
    obtain ⟨hi, hj⟩ := gluedLe_iff.mp (R.gluedTStructure_le tZ tU 0 ▸ hE)
    have h1 : tD.le r (R.jShriek.obj (R.jStar.obj E)) := tD.le_monotone hr _ ((hJ _ 0).2 hj)
    exact (tD.le_iff_isLE _ _).2 (tD.isLE₂ _ (R.first_distinguished E) _
      ((tD.le_iff_isLE _ _).1 h1) ((tD.le_iff_isLE _ _).1 (hL _ hi)))
  -- `D^{≤ 0}` lies in the glued aisle of degree `r + 1`
  have h₂ : tD.le 0 ≤ (R.gluedTStructure tZ tU).le (r + 1) := by
    intro E hE
    have hi := hI E hE
    rw [Recollement.gluedTStructure_le, gluedLe_iff]
    refine ⟨tZ.le_monotone (by lia) _ hi, ?_⟩
    have h3 : tD.le (r + 1) ((R.iLower.obj (R.iStar.obj E))⟦(-1 : ℤ)⟧) :=
      tD.le_shift r (-1) (r + 1) (by lia) (R.iLower.obj (R.iStar.obj E)) (hL _ hi)
    have h2 := tD.isLE₂ _ (inv_rot_of_distTriang _ (R.first_distinguished E))
      (r + 1) ((tD.le_iff_isLE _ _).1 h3)
      ((tD.le_iff_isLE _ _).1 (tD.le_monotone (by lia) _ hE))
    exact (hJ _ _).1 ((tD.le_iff_isLE _ _).2 h2)
  exact tStructureEquivalent_iff.mpr ⟨r + 1, by lia, fun E hE ↦ by
    have h := shift_aisle_inclusion h₁ (r + 1)
    exact tD.le_monotone (by lia) _ (h E (by simpa using hE)), h₂⟩

/-- The gluing of two `t`-structures commutes with transport along triangulated equivalences: the
transport of the glued `t`-structure is glued, along the transported recollement, from the
transports of the two `t`-structures. -/
theorem transportTStructure_gluedTStructure
    {DZ' : Type uZ'} {D' : Type uD'} {DU' : Type uU'}
    [Category.{vZ'} DZ'] [Category.{vD'} D'] [Category.{vU'} DU']
    [Preadditive DZ'] [Preadditive D'] [Preadditive DU']
    [HasZeroObject DZ'] [HasZeroObject D'] [HasZeroObject DU']
    [HasShift DZ' ℤ] [HasShift D' ℤ] [HasShift DU' ℤ]
    [∀ (n : ℤ), (shiftFunctor DZ' n).Additive]
    [∀ (n : ℤ), (shiftFunctor D' n).Additive]
    [∀ (n : ℤ), (shiftFunctor DU' n).Additive]
    [Pretriangulated DZ'] [Pretriangulated D'] [Pretriangulated DU']
    [CategoryTheory.IsTriangulated DZ'] [CategoryTheory.IsTriangulated D']
    [CategoryTheory.IsTriangulated DU']
    (eZ : DZ ≌ DZ') (eD : D ≌ D') (eU : DU ≌ DU')
    [eZ.functor.Additive] [eD.functor.Additive] [eU.functor.Additive]
    [eZ.functor.CommShift ℤ] [eD.functor.CommShift ℤ] [eU.functor.CommShift ℤ]
    [eZ.inverse.CommShift ℤ] [eD.inverse.CommShift ℤ] [eU.inverse.CommShift ℤ]
    [eZ.functor.IsTriangulated] [eD.functor.IsTriangulated] [eU.functor.IsTriangulated]
    [eZ.inverse.IsTriangulated] [eD.inverse.IsTriangulated] [eU.inverse.IsTriangulated]
    (R : Recollement DZ D DU) (tZ : TStructure DZ) (tU : TStructure DU) :
    transportTStructure eD (R.gluedTStructure tZ tU) =
      (Recollement.transport eZ eD eU R).gluedTStructure
        (transportTStructure eZ tZ) (transportTStructure eU tU) := by
  apply DCAG.WeakApproximability.TStructure.ext_le_zero
  funext Y
  rw [transportTStructure_le, Recollement.gluedTStructure_le, Recollement.gluedTStructure_le,
    gluedLe_iff, gluedLe_iff, transportTStructure_le, transportTStructure_le,
    Recollement.transport_iStar, Recollement.transport_jStar]
  exact propext
    ⟨fun h ↦ ⟨(tZ.le 0).prop_of_iso (eZ.unitIso.app _) h.1,
      (tU.le 0).prop_of_iso (eU.unitIso.app _) h.2⟩,
    fun h ↦ ⟨(tZ.le 0).prop_of_iso (eZ.unitIso.app _).symm h.1,
      (tU.le 0).prop_of_iso (eU.unitIso.app _).symm h.2⟩⟩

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
  exact inPreferredClass_of_transport eD
    (transportTStructure_gluedTStructure eZ eD eU R tZ tU ▸ h)

/-- **Weak approximation data for a given `t`-structure along a recollement**
[LP26, proof of Proposition 5.8].  Let `D_Z → D → D_U` be a recollement with weak approximation
data on `D_Z` and `D_U`, and `G'` a compact generator of `D` with `Hom(G', G'[n]) = 0` for
`n ≫ 0`.  A `t`-structure of `D` is that of weak approximation data if `i^*` maps `D^{≤ 0}` into
`D_Z^{≤ 0}`, `i_*` maps `D_Z^{≤ 0}` into `D^{≤ r}` for some `r ≥ 0`, and `j_!` preserves and
reflects the aisles. -/
theorem exists_weakApproximationData_of_recollement_of_le (R : Recollement DZ D DU)
    (WZ : WeakApproximationData.{w} DZ) (WU : WeakApproximationData.{w} DU) (tD : TStructure D)
    (G' : D) (hG'c : IsCompactAb.{w} G') (hG'g : IsZeroDetecting G')
    (hG' : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0) {r : ℤ} (hr : 0 ≤ r)
    (hI : ∀ E : D, tD.le 0 E → WZ.t.le 0 (R.iStar.obj E))
    (hL : ∀ M : DZ, WZ.t.le 0 M → tD.le r (R.iLower.obj M))
    (hJ : ∀ (M : DU) (n : ℤ), tD.le n (R.jShriek.obj M) ↔ WU.t.le n M) :
    ∃ W : WeakApproximationData.{w} D, W.t = tD := by
  have hZ := (isWeaklyApproximable_iff.{w} DZ).mpr ⟨WZ⟩
  have hU := (isWeaklyApproximable_iff.{w} DU).mpr ⟨WU⟩
  exact exists_weakApproximationData_of_inPreferredClass
    ((isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ.{w} R hZ hU G' hG'c
      hG'g).2 hG')
    (inPreferredClass_of_tStructureEquivalent
      (inPreferredClass_gluedTStructure.{w} R hZ hU G' hG'c hG'g hG'
        (inPreferredClass_of_weakApproximationData_univ WZ)
        (inPreferredClass_of_weakApproximationData_univ WU))
      (tStructureEquivalent_symm
        (tStructureEquivalent_gluedTStructure_of_le R WZ.t tD WU.t hr hI hL hJ)))

end Glued

end DCAG.WeakApproximability

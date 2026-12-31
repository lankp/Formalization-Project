/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RegularBoundedCoherentPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularCoherentPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Bounded coherent complexes on a regular scheme are perfect

## Main results

* `AlgebraicGeometry.isIso_homologyMap_truncLTι`, `AlgebraicGeometry.isIso_homologyMap_truncGEπ`:
  the cohomology of the canonical truncations.
* `DCAG.AlgebraicGeometry.PerfectCohomology.isPerfect_of_isBoundedCoherent_of_isRegular`: on a
  regular scheme every object of `Dᵇ_Coh(𝒪_X)` is perfect.

## References

* [Stacks Project, Tag 0FDC](https://stacks.math.columbia.edu/tag/0FDC)
* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open StrictlyPerfect

universe w v z u d

namespace AlgebraicGeometry

/-! ### Cohomology of the canonical truncations

The cohomology sheaves of an object and of its truncations agree in the range where the
truncation is an isomorphism on cohomology. Both statements are read off from the long exact
cohomology sequence of the truncation triangle. -/

/-- For `i < c` the map `Hⁱ(τ_{<c}K) ⟶ Hⁱ(K)` is an isomorphism. -/
theorem isIso_homologyMap_truncLTι {C : Type w} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{z} C] (c i : ℤ) (hi : i < c) (K : DerivedCategory C) :
    IsIso ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncLTι c).app K)) := by
  let T := (DerivedCategory.TStructure.t.triangleLTGE c).obj K
  have hT := DerivedCategory.TStructure.t.triangleLTGE_distinguished c K
  have : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i]
    exact (DerivedCategory.isZero_of_isGE _ c i hi).eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor C i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by lia)]
    exact (DerivedCategory.isZero_of_isGE _ c (i - 1) (by lia)).eq_of_src _ _
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor C i).map T.mor₁)

/-- For `c ≤ i` the map `Hⁱ(K) ⟶ Hⁱ(τ_{≥c}K)` is an isomorphism. -/
theorem isIso_homologyMap_truncGEπ {C : Type w} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{z} C] (c i : ℤ) (hi : c ≤ i) (K : DerivedCategory C) :
    IsIso ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncGEπ c).app K)) := by
  let T := (DerivedCategory.TStructure.t.triangleLTGE c).obj K
  have hT := DerivedCategory.TStructure.t.triangleLTGE_distinguished c K
  have : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₂) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl]
    exact (DerivedCategory.isZero_of_isLE T.obj₁ (c - 1) (i + 1) (by lia)).eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor C i).map T.mor₂) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT i]
    exact (DerivedCategory.isZero_of_isLE T.obj₁ (c - 1) i (by lia)).eq_of_src _ _
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor C i).map T.mor₂)

/-! ### Perfectness by induction on the length of the cohomological interval -/

/-- Coherence of modules is invariant under isomorphism. -/
private theorem isCoherent_of_iso_oxMod {X : Scheme.{u}} {M N : OXMod.{u, u} X.toRingedSpace}
    (e : M ≅ N) (h : M.IsCoherent) : N.IsCoherent :=
  ObjectProperty.prop_of_iso (fun M : OXMod.{u, u} X.toRingedSpace ↦ M.IsCoherent) e h

/-- Let `X` be a regular scheme and `K` an object of `D(𝒪_X)` with cohomology in the single degree
`c`. If `Hᶜ(K)` is coherent, then `K` is perfect. -/
theorem isPerfect_of_isCoherentHomology_of_isGE_of_isLE_self {X : Scheme.{u}} (hX : IsRegular X)
    [i : HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
    (K : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) (c : ℤ) [K.IsGE c] [K.IsLE c]
    (hcoh : ((DerivedCategory.homologyFunctor
      (OXMod.{u, u} X.toRingedSpace) c).obj K).IsCoherent) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) K := by
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K c
  have hY : Y.IsCoherent :=
    isCoherent_of_iso_oxMod
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) c).mapIso e ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso
          (OXMod.{u, u} X.toRingedSpace) c).app Y) hcoh
  have hbase : RingedSpace.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj Y) :=
    @isPerfect_single_of_isCoherent_of_isRegular.{u, d} X hX i Y hY
  exact RingedSpace.IsPerfect.of_iso (X := X.toRingedSpace)
    (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_shift hbase (-c))
    (((DerivedCategory.singleFunctors (OXMod.{u, u} X.toRingedSpace)).shiftIso
      (-c) c 0 (by lia)).app Y ≪≫ e.symm)

/-- If the cohomology sheaves of `K` are coherent, so are those of `τ_{<d}K`. -/
private theorem isCoherent_homology_truncLT {X : Scheme.{u}}
    [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)] (d : ℤ)
    (K : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (OXMod.{u, u} X.toRingedSpace) j).obj K).IsCoherent) (j : ℤ) :
    ((DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) j).obj
      ((DerivedCategory.TStructure.t.truncLT d).obj K)).IsCoherent := by
  by_cases hj : j < d
  · have := isIso_homologyMap_truncLTι d j hj K
    exact isCoherent_of_iso_oxMod
      (asIso ((DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) j).map
        ((DerivedCategory.TStructure.t.truncLTι d).app K))).symm (hcoh j)
  · have : ((DerivedCategory.TStructure.t.truncLT d).obj K).IsLE (d - 1) := inferInstance
    exact ObjectProperty.prop_of_isZero (fun M : OXMod.{u, u} X.toRingedSpace ↦ M.IsCoherent)
      (DerivedCategory.isZero_of_isLE _ (d - 1) j (by lia))

/-- Let `X` be a regular scheme and `K` an object of `D(𝒪_X)` with cohomology in the degrees from
`c` to `c + n`. If its cohomology sheaves are coherent, then `K` is perfect. -/
theorem isPerfect_of_isCoherentHomology_of_isGE_of_isLE_add_natCast {X : Scheme.{u}}
    (hX : IsRegular X) [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)] (c : ℤ)
    (n : ℕ) (K : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    [K.IsGE c] [hle : K.IsLE (c + n)]
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (OXMod.{u, u} X.toRingedSpace) j).obj K).IsCoherent) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) K := by
  induction n generalizing K with
  | zero =>
      have : K.IsLE c := by simpa only [Nat.cast_zero, add_zero] using hle
      exact isPerfect_of_isCoherentHomology_of_isGE_of_isLE_self hX K c (hcoh c)
  | succ n ih =>
      set d : ℤ := c + n + 1
      have hLT : RingedSpace.IsPerfect (X := X.toRingedSpace)
          ((DerivedCategory.TStructure.t.truncLT d).obj K) := by
        have : ((DerivedCategory.TStructure.t.truncLT d).obj K).IsLE (c + (n : ℤ)) :=
          DerivedCategory.TStructure.t.isLE_of_le _ (d - 1) _ (by lia)
        exact ih _ (isCoherent_homology_truncLT d K hcoh)
      have : K.IsLE d :=
        DerivedCategory.TStructure.t.isLE_of_le _ (c + ((n + 1 : ℕ) : ℤ)) d (by push_cast; lia)
      have hGE : RingedSpace.IsPerfect (X := X.toRingedSpace)
          ((DerivedCategory.TStructure.t.truncGE d).obj K) := by
        have := isIso_homologyMap_truncGEπ d d (le_refl d) K
        exact isPerfect_of_isCoherentHomology_of_isGE_of_isLE_self hX _ d
          (isCoherent_of_iso_oxMod
            (asIso ((DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) d).map
              ((DerivedCategory.TStructure.t.truncGEπ d).app K))) (hcoh d))
      exact DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₂_of_distinguished
        ((DerivedCategory.TStructure.t.triangleLTGE d).obj K)
        (DerivedCategory.TStructure.t.triangleLTGE_distinguished d K) hLT hGE

/-- Let `X` be a regular scheme and `K` an object of `D(𝒪_X)` with cohomology in the degrees from
`a` to `b`. If its cohomology sheaves are coherent, then `K` is perfect. -/
theorem isPerfect_of_isCoherentHomology_of_isGE_of_isLE {X : Scheme.{u}} (hX : IsRegular X)
    [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
    (K : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) (a b : ℤ) [K.IsGE a] [K.IsLE b]
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (OXMod.{u, u} X.toRingedSpace) j).obj K).IsCoherent) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) K := by
  by_cases hab : a ≤ b
  · have : K.IsLE (a + ((b - a).toNat : ℤ)) :=
      DerivedCategory.TStructure.t.isLE_of_le _ b _ (by lia)
    exact isPerfect_of_isCoherentHomology_of_isGE_of_isLE_add_natCast hX a (b - a).toNat K hcoh
  · exact RingedSpace.isPerfect_of_isZero
      (DerivedCategory.TStructure.t.isZero K b a (by lia))

end AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.PerfectCohomology

/-- **[Stacks, Tag 0FDC].** On a regular scheme `X` every object of `Dᵇ_Coh(𝒪_X)` is perfect. The
source assumes `X` quasi-compact. -/
@[stacks 0FDC "forward direction: D^b_Coh of a regular scheme consists of perfect objects"]
theorem isPerfect_of_isBoundedCoherent_of_isRegular {X : Scheme.{u}} (hX : IsRegular X)
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)]
    (K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace))
    (hK : DerivedCategoryB.derivedCategoryBBounded
      (fun M : StrictlyPerfect.OXMod.{u, u} X.toRingedSpace ↦ M.IsCoherent) K) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) K := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hcoh⟩ := hK
  have : K.IsGE a := (DerivedCategory.isGE_iff K a).2 ha
  have : K.IsLE b := (DerivedCategory.isLE_iff K b).2 hb
  exact isPerfect_of_isCoherentHomology_of_isGE_of_isLE hX K a b hcoh

end DCAG.AlgebraicGeometry.PerfectCohomology

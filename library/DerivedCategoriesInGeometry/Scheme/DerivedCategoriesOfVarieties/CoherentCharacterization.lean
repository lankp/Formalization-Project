/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/CoherentCharacterizationFiniteExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectHomVanishingWindow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.BeilinsonCoherentCharacterization
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualAtTheSpaceHypothesis
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SetTheory.CardinalSumFinite
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom

/-!
# Ext groups from perfect to bounded coherent complexes

Let `X` be a scheme proper over a field `k` and `K` an object of `D^b_Coh(𝒪_X)`.  For every perfect
object `E` of `D(𝒪_X)` the space `⨁ᵢ Extⁱ_X(E, K)` is finite-dimensional over `k`.

## Main results

* `isLE_derivedSheafHom_of_isPerfect`: `R𝓗om(E, K)` is bounded above for `E` perfect and `K` bounded
  above.
* `finite_setOf_not_subsingleton_ext_of_isPerfect`: on a Noetherian scheme only finitely many
  `Extⁿ_X(E, K)` are nonzero.
* `hasFiniteTotalExt_of_derivedCategoryBBounded`: the finiteness above.

## References

* [Stacks Project, Tag 0FYD](https://stacks.math.columbia.edu/tag/0FYD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology (sectionsFunctor)

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.CoherentCharacterization

attribute [local instance 100000] HasDerivedCategory.standard

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-! ### The derived internal Hom out of a perfect object -/

/-- The derived tensor product of an object in degrees `≤ a` and an object in degrees `≤ b` is in
degrees `≤ a + b`. -/
private theorem isLE_derivedTensor (X : Scheme.{u}) (K L : DerivedCategory X.Modules) (a b : ℤ)
    (hK : K.IsLE a) (hL : L.IsLE b) :
    (((DCAG.SheafOfModules.derivedTensor X.sheaf).obj K).obj L).IsLE (a + b) := by
  have h (K' L' : DCAG.DerivedTensor.RingedSite.DerivedModules X.sheaf) (hK' : K'.IsLE a)
      (hL' : L'.IsLE b) :
      (((DCAG.SheafOfModules.derivedTensor X.sheaf).obj K').obj L').IsLE (a + b) :=
    DCAG.DerivedTensor.RingedSite.isLE_derivedTensorProduct X.sheaf
      (_root_.AlgebraicGeometry.RingedSite.derivedTensorProductDatumOfSite
        (DCAG.SheafOfModules.ringedSite X.sheaf)
        (DCAG.SheafOfModules.canonicalDerivedTensorProduct
          (DCAG.SheafOfModules.ringedSite X.sheaf)))
      K' L' a b
  exact h K L hK hL

/-- On a Noetherian scheme `R𝓗om(E, K)` is bounded above for `E` perfect and `K` bounded above. -/
theorem isLE_derivedSheafHom_of_isPerfect (X : Scheme.{u}) [_root_.AlgebraicGeometry.IsNoetherian X]
    (E K : DerivedCategory X.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E)
    (d : ℤ) (hK : K.IsLE d) :
    ∃ q : ℤ, (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj K).IsLE q := by
  obtain ⟨u, hu⟩ := (DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect X _
    (DCAG.SheafOfModules.isPerfect_derivedDual_of_isPerfectSpace X.toRingedSpace E hE)).1.2
  have := isLE_derivedTensor X K (DCAG.SheafOfModules.derivedDual X.sheaf E) d u hK
    ((DerivedCategory.isLE_iff _ u).mpr hu)
  have := DCAG.SheafOfModules.isIso_derivedTensorDualToSheafHom_of_isPerfectSpace
    X.toRingedSpace E K hE
  exact ⟨d + u, DerivedCategory.TStructure.t.isLE_of_iso
    (asIso (DCAG.SheafOfModules.derivedTensorDualToSheafHom X.sheaf E K)) (d + u)⟩

/-! ### Hypercohomology of complexes with quasi-coherent cohomology -/

section Bridge

open DCAG.Cohomology.ModuleSections DCAG.AlgebraicGeometry.ProperSupportCoherent

variable (X : Scheme.{u})

/-- Global sections of modules on the ringed site of `X`, with values in modules over `Γ(X, 𝒪_X)`.
-/
private abbrev siteTopSections :
    _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        (DCAG.SheafOfModules.ringedSite X.sheaf).O) ⥤ ModuleCat.{u} Γ(X, ⊤) :=
  sectionsFunctor X ⊤

private instance : (siteTopSections X).Additive where
  map_add := rfl

/-- Global sections with the scalars forgotten are the abelian global sections of the ringed site.
-/
private def topSectionsForgetIso :
    siteTopSections X ⋙ forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u} ≅
      moduleGlobalSections (DCAG.SheafOfModules.ringedSite X.sheaf) :=
  DCAG.Cohomology.ModuleComparison.evaluationCompForgetIso
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O) ⊤ ≪≫
    Functor.isoWhiskerLeft
      (_root_.SheafOfModules.toSheaf (DCAG.SheafOfModules.Tensor.ringSheaf
          (DCAG.SheafOfModules.ringedSite X.sheaf).O))
      (abelianGlobalSectionsTopIso X.sheaf).symm

/-- If the derived global sections of `W`, as a complex of `Γ(X, 𝒪_X)`-modules, have no cohomology
in degree `n`, neither have those with values in abelian groups. -/
private theorem isZero_homology_derivedModuleGlobalSections (n : ℤ)
    (W : DerivedCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O)))
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) n).obj
      ((derivedLinearSections (Z := DCAG.SheafOfModules.ringedSite X.sheaf)
        (siteTopSections X)).obj W))) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      ((derivedModuleGlobalSections (DCAG.SheafOfModules.ringedSite X.sheaf)).obj W)) := by
  let T := forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}
  exact (Functor.map_isZero T h).of_iso
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).mapIso
        ((derivedLinearSectionsForgetIso (Z := DCAG.SheafOfModules.ringedSite X.sheaf)
          (siteTopSections X) (topSectionsForgetIso X)).app W).symm ≪≫
      (DCAG.Homology.derivedHomologyIso T n).app _)

/-- `Hom(E, K⟦n⟧) = 0` if `RΓ(X, R𝓗om(E, K))` has no cohomology in degree `n`. -/
private theorem subsingleton_hom_shift_of_isZero (n : ℤ)
    (E K : DerivedCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O)))
    (h : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      (((_root_.AlgebraicGeometry.RingedSite.globalDerivedHom
        (DCAG.SheafOfModules.ringedSite X.sheaf)).obj (op E)).obj K))) :
    Subsingleton (E ⟶ K⟦n⟧) :=
  have := AddCommGrpCat.subsingleton_of_isZero h
  (_root_.AlgebraicGeometry.RingedSite.globalDerivedHomDegreeEquiv
    (DCAG.SheafOfModules.ringedSite X.sheaf) E K n).toEquiv.symm.subsingleton

end Bridge

/-! ### Finiteness -/

variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
  {E K : DerivedCategory X.Modules}

/-- For `E` perfect and `K` in `D^b_Coh(𝒪_X)` the cohomology of `R𝓗om(E, K)` is quasi-coherent. -/
private theorem isQuasicoherent_homology_derivedSheafHom
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E)
    (hK : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) K) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj K)).IsQuasicoherent := by
  have hE' := DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect X E hE
  have h := _root_.AlgebraicGeometry.derivedCategoryBPlus_isCoherent_derivedSheafHom X E K
    ⟨hE'.1.2, hE'.2⟩
    ⟨hK.1.1, hK.2⟩
  have : _root_.SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules i).obj
      (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj K)) :=
    h.2 i
  exact SheafOfModules.isQuasicoherent_of_isCoherent _

/-- For `E` perfect and `K` in `D^b_Coh(𝒪_X)`, `Extⁿ_X(E, K) = 0` for all large `n`. -/
private theorem exists_forall_subsingleton_ext_of_isPerfect
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E)
    (hK : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) K) :
    ∃ m : ℤ, ∀ n : ℤ, m < n → Subsingleton (DerivedCategory.Ext E K n) := by
  obtain ⟨d, hd⟩ := hK.1.2
  obtain ⟨q, hq⟩ := isLE_derivedSheafHom_of_isPerfect X E K hE d ((K.isLE_iff d).mpr hd)
  let RΓ := ProperSupportCoherent.derivedLinearSections
    (Z := DCAG.SheafOfModules.ringedSite X.sheaf) (siteTopSections X)
  let α := ProperSupportCoherent.derivedLinearSectionsUnit
    (Z := DCAG.SheafOfModules.ringedSite X.sheaf) (siteTopSections X)
  have hα : RΓ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso (_root_.SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O))
      (ComplexShape.up ℤ)) := inferInstance
  obtain ⟨N, hN⟩ :=
    @_root_.AlgebraicGeometry.isLE_rightDerivedSections_obj_of_isQuasicoherent X _ _ RΓ α hα
  have := hN _ q (isQuasicoherent_homology_derivedSheafHom hE hK) hq
  exact ⟨q + N - 1, fun n hn ↦ subsingleton_hom_shift_of_isZero X n E K
    (isZero_homology_derivedModuleGlobalSections X n _
      (DerivedCategory.isZero_of_isLE _ (q + N - 1) n hn (hX := this)))⟩

/-- On a Noetherian scheme, for `E` perfect and `K` in `D^b_Coh(𝒪_X)`, `Extⁿ_X(E, K) = 0` for all
but finitely many `n`. -/
theorem finite_setOf_not_subsingleton_ext_of_isPerfect
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E)
    (hK : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) K) :
    {n : ℤ | ¬ Subsingleton (DerivedCategory.Ext E K n)}.Finite := by
  obtain ⟨m, hm⟩ := exists_forall_subsingleton_ext_of_isPerfect hE hK
  obtain ⟨b, hb⟩ :=
    (DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect X E hE).1.2
  obtain ⟨c, hc⟩ := hK.1.1
  have hEb : E.IsLE b := (E.isLE_iff b).mpr hb
  have hKc : K.IsGE c := (K.isGE_iff c).mpr hc
  refine (Set.finite_Icc (c - b) m).subset fun n hn ↦ ⟨?_, not_lt.1 fun h ↦ hn (hm n h)⟩
  refine not_lt.1 fun h ↦ hn ?_
  have hKn : (K⟦n⟧).IsGE (c - n) := DerivedCategory.TStructure.t.isGE_shift K c n (c - n) (by lia)
  exact subsingleton_of_forall_eq 0 fun f ↦
    DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f b (c - n) (by lia) hEb hKn

/-- **[Stacks, Tag 0FYD], (1) ⇒ (2).** Let `X` be a scheme proper over a field `k` and `K` an object
of `D^b_Coh(𝒪_X)`. For every perfect object `E` of `D(𝒪_X)` each `Extⁿ_X(E, K)` is
finite-dimensional over `k`, and all but finitely many are zero. -/
theorem hasFiniteTotalExt_of_derivedCategoryBBounded {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (K : DerivedCategory X.left.Modules)
    (hK : DerivedCategoryB.derivedCategoryBBounded (fun M : X.left.Modules ↦ M.IsCoherent) K)
    (E : DerivedCategory X.left.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.left.toRingedSpace) E) :
    BeilinsonCoherentCharacterization.HasFiniteTotalExt k X E K :=
  have := ComponentDegrees.isNoetherian_of_isProper_over_field k X.hom
  have hE' := DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect X.left E hE
  ⟨ProperSupportCoherent.moduleFinite_ext_of_proper X E K ⟨hE'.1.2, hE'.2⟩ ⟨hK.1.1, hK.2⟩,
    finite_setOf_not_subsingleton_ext_of_isPerfect hE hK⟩

end DCAG.AlgebraicGeometry.DerivedVarieties.CoherentCharacterization

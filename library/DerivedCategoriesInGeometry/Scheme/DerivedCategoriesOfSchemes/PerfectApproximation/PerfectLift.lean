/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/PerfectLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OpenCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.QcqsPerfectIsCompact

/-!
# Lifting perfect complexes from a quasi-compact open

Let `S` be a quasi-compact and quasi-separated scheme, `U ⊆ S` a quasi-compact open and `E` an
object of `D(𝒪_S)` with quasi-coherent cohomology.

## Main results

* `DCAG.Duality.OpenImmersion.exists_isPerfect_lift`: for a morphism `α : P ⟶ E|_U` from a perfect
  object there are a perfect object `Q` of `D(𝒪_S)` with `Q|_U ≅ P ⊕ P[1]` and a morphism `Q ⟶ E`
  that restricts to `α` on `P` and to zero on `P[1]`.

## References

* [Stacks, Tag 08EH](https://stacks.math.columbia.edu/tag/08EH)
* [Stacks, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK)
* [Stacks, Tag 08ER](https://stacks.math.columbia.edu/tag/08ER)
* [Stacks, Tag 09IM](https://stacks.math.columbia.edu/tag/09IM)
-/

-- The locally small models of the derived categories.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty
open DCAG.Duality.QcqsGeneration DCAG.Duality.SupportedGeneration ZeroObject

universe u

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

namespace DCAG.Duality.OpenImmersion

/-- The derived category of quasi-coherent sheaves on a quasi-compact and quasi-separated scheme has
a nonempty family of compact generators. -/
private theorem exists_nonempty_compact_generators (S : Scheme.{u}) [CompactSpace S]
    [QuasiSeparatedSpace S] :
    ∃ (ι : Type u) (_ : Nonempty ι) (G : ι → DCAG.Duality.quasiCoherentDerivedCategory S),
      (∀ i, IsCompactObject.{u} (G i)) ∧ (ofObj G).IsWeakTriangulatedGenerator := by
  obtain ⟨ι₀, G, hG, hGgen⟩ :=
    DCAG.Duality.QcqsGeneration.isCompactlyGenerated_quasiCoherentDerivedCategory S
  refine ⟨Option ι₀, ⟨none⟩, fun o ↦ o.elim 0 G, fun o ↦ ?_, fun F hF ↦ hGgen F ?_⟩
  · cases o with
    | none => exact isCompactObject_zero' (T := DCAG.Duality.quasiCoherentDerivedCategory S)
    | some k => exact hG k
  · rw [rightOrthogonal_shiftClosure_ofObj_iff] at hF ⊢
    exact fun k n g ↦ hF (some k) n g

/-- The statement of `exists_isPerfect_lift` in the categories `D_QCoh`, for compact objects. -/
private theorem exists_isCompactObject_lift {S U : Scheme.{u}} [CompactSpace S]
    [QuasiSeparatedSpace S] (j : U ⟶ S) [IsOpenImmersion j]
    [AlgebraicGeometry.QuasiCompact j] (P : DCAG.Duality.quasiCoherentDerivedCategory U)
    (hP : IsCompactObject.{u} P) (E : DCAG.Duality.quasiCoherentDerivedCategory S)
    (α : P ⟶ (restrictedDerivedRestrict j).obj E) :
    ∃ (Q : DCAG.Duality.quasiCoherentDerivedCategory S)
      (e : (restrictedDerivedRestrict j).obj Q ≅ P ⊞ P⟦(1 : ℤ)⟧) (β : Q ⟶ E),
      IsCompactObject.{u} Q ∧ (restrictedDerivedRestrict j).map β = e.hom ≫ biprod.fst ≫ α := by
  obtain ⟨ι₁, K, hKc, hK0, hKdet⟩ := kernelDetected j
  let adj := restrictedDerivedRestrictAdjunction j
  have : (DCAG.Duality.quasiCoherentDerivedPushforward j
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)).Additive :=
    adj.right_adjoint_additive
  have : ∀ α : Type u, PreservesColimitsOfShape (Discrete α)
      (DCAG.Duality.quasiCoherentDerivedPushforward j
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)) :=
    preservesColimitsOfShape_discrete_restrictedDerivedPushforward j
  obtain ⟨ι₀, _, G, hG, hGgen⟩ := exists_nonempty_compact_generators S
  obtain ⟨c, hc, ⟨e₀⟩⟩ :=
    exists_isCompactObject_iso_biprod_shift adj K hKc hK0 hKdet G hG hGgen P hP
  have : IsCompactObject.{u} c := hc
  obtain ⟨Q, s, β, hQ, hs, hβ⟩ :=
    exists_roof adj K hKc hK0 hKdet (c₁ := c) (c₂ := E) (e₀.hom ≫ biprod.fst ≫ α)
  have := hs
  exact ⟨Q, asIso ((restrictedDerivedRestrict j).map s) ≪≫ e₀, β, hQ, by rw [hβ]; simp⟩

/-- Let `S` be a quasi-compact and quasi-separated scheme, `j : U ⟶ S` a quasi-compact open
immersion, `E` an object of `D(𝒪_S)` with quasi-coherent cohomology and `α : P ⟶ E|_U` a morphism
from a perfect object. Then there are a perfect object `Q` of `D(𝒪_S)`, an isomorphism
`Q|_U ≅ P ⊕ P[1]` and a morphism `Q ⟶ E` whose restriction to `U` is `α` on the first summand and
zero on the second. -/
theorem exists_isPerfect_lift {S U : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    [CompactSpace U] [QuasiSeparatedSpace U] (j : U ⟶ S) [IsOpenImmersion j]
    [AlgebraicGeometry.QuasiCompact j] (P : DerivedCategory U.Modules)
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := U.toRingedSpace) P)
    (E : DerivedCategory S.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor S.Modules i).obj E).IsQuasicoherent)
    (α : P ⟶ (derivedRestrict j).obj E) :
    ∃ (Q : DerivedCategory S.Modules) (e : (derivedRestrict j).obj Q ≅ P ⊞ P⟦(1 : ℤ)⟧)
      (β : Q ⟶ E), DCAG.Cohomology.PerfectComplexes.IsPerfect (X := S.toRingedSpace) Q ∧
        (derivedRestrict j).map β = e.hom ≫ biprod.fst ≫ α := by
  let ιU := (DerivedCategoryB.derivedCategoryB (A := U.Modules)
    (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι
  let P' : DCAG.Duality.quasiCoherentDerivedCategory U :=
    ⟨P, isQuasicoherentDerived_of_isPseudoCoherent U P
      (show AlgebraicGeometry.RingedSpace.IsPerfect (X := U.toRingedSpace) P from
        hP).isPseudoCoherent⟩
  obtain ⟨Q, e', β, hQ, hβ⟩ := exists_isCompactObject_lift j P'
    (DCAG.Duality.QcqsPerfect.isCompactObject_of_isPerfect _ P' hP) ⟨E, hE⟩
    (ObjectProperty.homMk α)
  have : ιU.Additive := inferInstance
  let e : (derivedRestrict j).obj Q.obj ≅ P ⊞ P⟦(1 : ℤ)⟧ :=
    ιU.mapIso e' ≪≫ ιU.mapBiprod _ _ ≪≫ biprod.mapIso (Iso.refl _) ((ιU.commShiftIso 1).app P')
  refine ⟨Q.obj, e, β.hom, DCAG.Duality.isPerfect_of_isCompactObject Q hQ, ?_⟩
  rw [show (derivedRestrict j).map β.hom = ιU.map ((restrictedDerivedRestrict j).map β) from rfl,
    hβ, ιU.map_comp, ιU.map_comp]
  simp only [e, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, biprod.mapIso_hom,
    Functor.mapBiprod_hom, biprod.lift_map_assoc, biprod.lift_fst_assoc, Iso.refl_hom,
    Category.comp_id]
  rfl

/-- If the stalks of all cohomology sheaves of `K` vanish at the points of `U`, then `K|_U = 0`. -/
theorem isZero_derivedRestrict_of_isZero_stalk {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (K : DerivedCategory Y.Modules)
    (hK : ∀ (i : ℤ) (x : U), IsZero (TopCat.Presheaf.stalk (X := Y)
      (((DerivedCategory.homologyFunctor Y.Modules i).obj K).val.presheaf) (j x))) :
    IsZero ((derivedRestrict j).obj K) :=
  (DerivedCategory.isZero_iff_forall_isZero_homology _).2 fun i ↦
    (isZero_homology_iff_forall_isZero_stalk _ i).2 fun x ↦
      (hK i x).of_iso (stalkHomologyDerivedRestrictIso j K i x)

/-- If `K|_U = 0`, then the stalks of all cohomology sheaves of `K` vanish at the points of `U`. -/
theorem isZero_stalk_of_isZero_derivedRestrict {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (K : DerivedCategory Y.Modules) (hK : IsZero ((derivedRestrict j).obj K))
    (i : ℤ) (x : U) :
    IsZero (TopCat.Presheaf.stalk (X := Y)
      (((DerivedCategory.homologyFunctor Y.Modules i).obj K).val.presheaf) (j x)) :=
  ((isZero_homology_iff_forall_isZero_stalk _ i).1
    ((DerivedCategory.homologyFunctor U.Modules i).map_isZero hK) x).of_iso
      (stalkHomologyDerivedRestrictIso j K i x).symm

end DCAG.Duality.OpenImmersion

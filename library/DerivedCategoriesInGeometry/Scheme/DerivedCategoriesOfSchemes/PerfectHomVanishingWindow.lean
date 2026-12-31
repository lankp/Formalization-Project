/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/PerfectHomVanishingWindow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DualOfAPerfectComplex
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.HomFromAPerfectComplex
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.DerivedSectionsUnbounded
import Preliminaries.Tags.StacksAttribute

/-!
# Vanishing of morphisms from a perfect complex into a quasi-coherent complex

Let `X` be a quasi-compact and quasi-separated scheme and let `K` be a perfect object of
`D(𝒪_X)`. There is a finite window `[a, b]` of cohomological degrees, depending only on `X` and
`K`, such that an object of `D_{QCoh}(𝒪_X)` whose cohomology sheaves vanish in the window admits
no nonzero morphism from `K` ([Stacks, Tag 09M4], part (1)).

## Main results

* `DCAG.DerivedQCoh.exists_window_subsingleton_hom_of_isPerfect`: the window.

## References

* [Stacks Project, Tag 09M4](https://stacks.math.columbia.edu/tag/09M4)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 071L](https://stacks.math.columbia.edu/tag/071L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.TorAmplitude (derTensor)

universe u

namespace DCAG.DerivedQCoh

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Truncating a complex with a window of vanishing cohomology -/

/-- If the cohomology objects of `L` vanish in the degrees `a, a + 1, …, b`, then `τ_{≤b}L`
lies in cohomological degrees `≤ a - 1`. -/
theorem isLE_truncLE_obj_of_isZero_homology {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] (L : DerivedCategory A) (a b : ℤ)
    (hL : ∀ i : ℤ, a ≤ i → i ≤ b → IsZero ((DerivedCategory.homologyFunctor A i).obj L)) :
    ((DerivedCategory.TStructure.t.truncLE b).obj L).IsLE (a - 1) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  rcases le_or_gt i b with hib | hib
  · have := DerivedCategory.isIso_homologyMap_truncLEι_app b i hib L
    exact IsZero.of_iso (hL i (by lia) hib)
      (asIso ((DerivedCategory.homologyFunctor A i).map
        ((DerivedCategory.TStructure.t.truncLEι b).app L)))
  · exact DerivedCategory.isZero_of_isLE _ b i hib

/-- If `K` lies in cohomological degrees `≤ b` and has no nonzero morphism into `τ_{≤b}L`, then it
has none into `L`. -/
theorem subsingleton_hom_of_subsingleton_hom_truncLE {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] (K L : DerivedCategory A) (b : ℤ) [K.IsLE b]
    (h : Subsingleton (K ⟶ (DerivedCategory.TStructure.t.truncLE b).obj L)) :
    Subsingleton (K ⟶ L) := by
  let T := (DerivedCategory.TStructure.t.triangleLEGE b (b + 1) rfl).obj L
  have hT : T ∈ distTriang (DerivedCategory A) :=
    DerivedCategory.TStructure.t.triangleLEGE_distinguished b (b + 1) rfl L
  have hGE : T.obj₃.IsGE (b + 1) :=
    DerivedCategory.TStructure.t.isGE_truncGE_obj L (b + 1) (b + 1) le_rfl
  have hzero : ∀ f : K ⟶ T.obj₃, f = 0 := fun f ↦
    DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f b (b + 1) (by lia) inferInstance hGE
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨f', hf'⟩ := Pretriangulated.Triangle.coyoneda_exact₂ T hT f (hzero (f ≫ T.mor₂))
  obtain ⟨g', hg'⟩ := Pretriangulated.Triangle.coyoneda_exact₂ T hT g (hzero (g ≫ T.mor₂))
  rw [hf', hg', h.elim f' g']

/-! ### The window of a perfect complex -/

section Main

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (K : DerivedCategory X.Modules)

/-- Let `X` be a quasi-compact and quasi-separated scheme and let `K` be a perfect object of
`D(𝒪_X)`. Then there are integers `a ≤ b` such that every `L ∈ D_{QCoh}(𝒪_X)` whose cohomology
sheaves vanish in the degrees `a, a + 1, …, b` admits no nonzero morphism from `K`
([Stacks, Tag 09M4], part (1)). -/
@[stacks 09M4 "part (1)"]
theorem exists_window_subsingleton_hom_of_isPerfect
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) :
    ∃ a b : ℤ, a ≤ b ∧
      ∀ L : DerivedCategory X.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsQuasicoherent) →
        (∀ i : ℤ, a ≤ i → i ≤ b → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj L)) →
        Subsingleton (K ⟶ L) := by
  obtain ⟨b, hKLE⟩ := DCAG.AlgebraicGeometry.PerfectCohomology.exists_isLE_of_isPerfect X K hK
  have : K.IsLE b := hKLE
  obtain ⟨c, hDLE⟩ := exists_isLE_derivedDual X K hK
  obtain ⟨N, hN⟩ := AlgebraicGeometry.isLE_rightDerivedSections_obj_of_isQuasicoherent X
    (derivedSectionsUnbounded X ⊤) (derivedSectionsUnboundedUnit X ⊤)
  obtain ⟨a, hac, hab⟩ : ∃ a : ℤ, a ≤ -c - N ∧ a ≤ b :=
    ⟨min (-c - N) b, min_le_left _ _, min_le_right _ _⟩
  refine ⟨a, b, hab, fun L hLqc hL ↦ subsingleton_hom_of_subsingleton_hom_truncLE K L b ?_⟩
  let L' := (DerivedCategory.TStructure.t.truncLE b).obj L
  have hL'LE : L'.IsLE (a - 1) := isLE_truncLE_obj_of_isZero_homology L a b hL
  have hL'qc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor X.Modules i).obj L').IsQuasicoherent :=
    AlgebraicGeometry.isQuasicoherent_homology_truncLE X L hLqc b
  let W := ((derTensor X.toRingedSpace).tensor.obj
    (DCAG.SheafOfModules.derivedDual X.sheaf K)).obj L'
  have hWLE : W.IsLE (c + (a - 1)) :=
    @DCAG.DerivedTensor.RingedSite.isLE_derivedTensorProduct _ _ _ X.sheaf _ _ _ _ _ _ _
      _ L' c (a - 1) hDLE hL'LE
  have hRΓ := hN W (c + (a - 1))
    (AlgebraicGeometry.TorFormula.isQuasicoherent_homology_derivedTensor X _ L'
      (isQuasicoherent_homology_derivedDual X K hK) hL'qc) hWLE
  exact subsingleton_hom_of_isZero_homology_derivedTensorDual X (derivedSectionsUnbounded X ⊤)
    (derivedSectionsUnboundedUnit X ⊤) K L' hK
    (DerivedCategory.isZero_of_isLE _ (c + (a - 1) + N - 1) 0 (by lia) (hX := hRΓ))

end Main

end DCAG.DerivedQCoh

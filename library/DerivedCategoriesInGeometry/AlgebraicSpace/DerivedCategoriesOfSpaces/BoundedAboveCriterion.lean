/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/BoundedAboveCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsUnitCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedGlobalSectionsAtModel
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BoundedBelowCriterion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DetectingBoundedAbove
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedTensorClosed
import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedFibreBettiRepresented

/-!
# Boundedness above and a perfect generator

Let `X` be a quasi-compact quasi-separated algebraic space and `G` a perfect generator of
`D_QCoh(𝒪_X)`. An object `E` of `D_QCoh(𝒪_X)` is bounded above if and only if `Ext^i(G, E) = 0` for
large `i`.

## Main results

* `AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator`: equivalent conditions for `E` to be
  bounded above.

## References

* [Stacks Project, Tag 0GFH](https://stacks.math.columbia.edu/tag/0GFH)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] ModuleCat.hasDerivedCategory

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A complex is bounded above if and only if its cohomology vanishes in large degrees. -/
theorem exists_isLE_iff_exists_isZero_homology {R : Type (u + 1)} [Ring R]
    (K : DerivedCategory (ModuleCat.{u + 1} R)) :
    (∃ a : ℤ, K.IsLE a) ↔
      ∃ N : ℤ, ∀ i : ℤ, N ≤ i → IsZero ((DerivedCategory.homologyFunctor _ i).obj K) := by
  simp only [DerivedCategory.isLE_iff]
  exact ⟨fun ⟨a, ha⟩ => ⟨a + 1, fun i hi => ha i (by lia)⟩,
    fun ⟨N, hN⟩ => ⟨N - 1, fun i hi => hN i (by lia)⟩⟩

/-- The complex `RHom(P, E)` is bounded above if and only if `Ext^i(P, E) = 0` for large `i`. -/
theorem exists_isLE_globalDerivedHom_iff (X : AlgebraicSpaces B S hS)
    (P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    (∃ a : ℤ, ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
        (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E)).IsLE a) ↔
      ∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (P ⟶ E⟦i⟧) := by
  rw [exists_isLE_iff_exists_isZero_homology]
  exact exists_congr fun _ => forall_congr' fun i => imp_congr_right fun _ =>
    isZero_homology_globalDerivedHom_iff X P E i

/-- If `M` is in degrees `≤ a` and `a + N ≤ i`, then the shift `M[i]` is in degrees `≤ -N`. -/
private theorem isLE_shift_neg_of_isLE (X : AlgebraicSpaces B S hS)
    (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (a i N : ℤ) [M.IsLE a]
    (h : a + N ≤ i) : (M⟦i⟧).IsLE (-N) :=
  have : (M⟦i⟧).IsLE (a - i) := DerivedCategory.TStructure.t.isLE_shift M a i (a - i) (by lia)
  DerivedCategory.TStructure.t.isLE_of_le _ (a - i) (-N) (by lia)

/-- Let `X` be quasi-compact and quasi-separated. There is an `N` such that `H^i(X, M) = 0` for `i ≥
a + N` and every `M` in `D_QCoh(𝒪_X)` in degrees `≤ a`. -/
theorem exists_isZero_homology_derivedModuleGlobalSectionsSmallEtale_of_isLE
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1) :
    ∃ N : ℤ, ∀ (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)), QcohDerived B S hS X M →
      ∀ a : ℤ, M.IsLE a → ∀ i : ℤ, a + N ≤ i →
        IsZero ((DerivedCategory.homologyFunctor
          (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) i).obj
            ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj M)) := by
  obtain ⟨N, hN⟩ := exists_hom_eq_zero_of_isCompactObject X hqc hqs _
    (isCompactObject_unitQuasicoherent_of_qcqs X hqc hqs)
  refine ⟨N, fun M hM a ha i hi => ?_⟩
  refine (isZero_homology_derivedModuleGlobalSectionsSmallEtale_iff X M i).2 fun g => ?_
  have := isLE_shift_neg_of_isLE X M a i N hi
  exact hN _ (qcohDerived_shift M i hM) this g

/-- `Hom(P[-i], E)` vanishes for large `i` if and only if `Hom(P, E[i])` does. -/
private theorem exists_subsingleton_hom_shift_neg_iff {X : AlgebraicSpaces B S hS}
    (P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    (∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (P⟦-i⟧ ⟶ E)) ↔
      ∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (P ⟶ E⟦i⟧) :=
  exists_congr fun _ => forall_congr' fun i => imp_congr_right fun _ =>
    subsingleton_hom_shift_neg_iff P E i

/-- Let `X` be a quasi-compact quasi-separated algebraic space, `E` in `D_QCoh(𝒪_X)` bounded above
and `P` perfect. Then `Hom(P[-i], E)`, `Ext^i(P, E)` and `H^i(X, P ⊗ E)` vanish for large `i`, and
`RHom(P, E)` and `RΓ(X, P ⊗ E)` are bounded above. -/
theorem exists_vanishing_of_isPerfect_of_isLE (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (a : ℤ) (ha : E.obj.IsLE a)
    (P : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hP : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect P) :
    (∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (P⟦-i⟧ ⟶ E.obj)) ∧
    (∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (P ⟶ E.obj⟦i⟧)) ∧
    (∃ a : ℤ, ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
      (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E.obj)).IsLE a) ∧
    (∃ N : ℤ, ∀ i : ℤ, N ≤ i → IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) i).obj
        ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
          (((smallEtaleDerivedTensor B S hS X).obj P).obj E.obj)))) ∧
    ∃ a : ℤ, ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
      (((smallEtaleDerivedTensor B S hS X).obj P).obj E.obj)).IsLE a := by
  have hPq := derivedCategoryB_of_isPerfect B S hS X P hP
  obtain ⟨NP, hNP⟩ := exists_hom_eq_zero_of_isCompactObject X hqc hqs ⟨P, hPq⟩
    (isCompactObject_of_isPerfect X hqc hqs ⟨P, hPq⟩ hP)
  have h3 : ∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (P ⟶ E.obj⟦i⟧) :=
    ⟨a + NP, fun i hi => ⟨fun f g => by
      have := isLE_shift_neg_of_isLE X E.obj a i NP hi
      exact (hNP _ (qcohDerived_shift _ i E.property) this f).trans
        (hNP _ (qcohDerived_shift _ i E.property) this g).symm⟩⟩
  obtain ⟨m, hm'⟩ := exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE hqc P hP E.obj a ha
  obtain ⟨N₀, hN₀⟩ := exists_isZero_homology_derivedModuleGlobalSectionsSmallEtale_of_isLE
    X hqc hqs
  have h5 : ∃ N : ℤ, ∀ i : ℤ, N ≤ i → IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) i).obj
        ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
          (((smallEtaleDerivedTensor B S hS X).obj P).obj E.obj))) :=
    ⟨m + N₀, hN₀ _ (qcohDerived_smallEtaleDerivedTensor X _ _ hPq E.property) m hm'⟩
  exact ⟨(exists_subsingleton_hom_shift_neg_iff P E.obj).2 h3, h3,
    (exists_isLE_globalDerivedHom_iff X P E.obj).2 h3, h5,
    (exists_isLE_iff_exists_isZero_homology _).2 h5⟩

/-- Let `X` be a quasi-compact quasi-separated algebraic space, `G` a perfect generator of
`D_QCoh(𝒪_X)` and `E` in `D_QCoh(𝒪_X)`. The following are equivalent: 1. `E` is bounded above; 2.
`Hom(G[-i], E) = 0` for large `i`; 3. `Ext^i(G, E) = 0` for large `i`; 4. `RHom(G, E)` is bounded
above; 5. `H^i(X, G^∨ ⊗ E) = 0` for large `i`; 6. `RΓ(X, G^∨ ⊗ E)` is bounded above; 7. for every
perfect `P`, conditions 2, 3 and 4 hold for `P` in place of `G`, `H^i(X, P ⊗ E) = 0` for large `i`,
and `RΓ(X, P ⊗ E)` is bounded above. -/
@[stacks 0GFH]
theorem tfae_isLE_of_isPerfect_generator (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (G : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hG : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect G)
    (hgen : ∀ E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      (∀ n : ℤ, Subsingleton (G⟦n⟧ ⟶ E.obj)) → IsZero E.obj)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    List.TFAE [
      ∃ a : ℤ, E.obj.IsLE a,
      ∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (G⟦-i⟧ ⟶ E.obj),
      ∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (G ⟶ E.obj⟦i⟧),
      ∃ a : ℤ, ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
        (((smallEtaleDerivedSheafHom B S hS X).obj (op G)).obj E.obj)).IsLE a,
      ∃ N : ℤ, ∀ i : ℤ, N ≤ i → IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) i).obj
          ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
            (((smallEtaleDerivedTensor B S hS X).obj
              (smallEtaleDerivedDual B S hS X G)).obj E.obj))),
      ∃ a : ℤ, ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
          (((smallEtaleDerivedTensor B S hS X).obj
            (smallEtaleDerivedDual B S hS X G)).obj E.obj)).IsLE a,
      ∀ P : DerivedCategory (Modules.{u, u} B S hS X.1 X.2),
        (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect P →
          (∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (P⟦-i⟧ ⟶ E.obj)) ∧
          (∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (P ⟶ E.obj⟦i⟧)) ∧
          (∃ a : ℤ, ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
            (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E.obj)).IsLE a) ∧
          (∃ N : ℤ, ∀ i : ℤ, N ≤ i → IsZero ((DerivedCategory.homologyFunctor
            (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) i).obj
              ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
                (((smallEtaleDerivedTensor B S hS X).obj P).obj E.obj)))) ∧
          (∃ a : ℤ, ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
              (((smallEtaleDerivedTensor B S hS X).obj P).obj E.obj)).IsLE a)] := by
  tfae_have 1 → 7 := fun ⟨a, ha⟩ P hP => exists_vanishing_of_isPerfect_of_isLE X hqc hqs E a ha P hP
  tfae_have 7 → 2 := fun h => (h G hG).1
  tfae_have 2 → 1 := by
    rintro ⟨N, hN⟩
    obtain ⟨hGc, hGg⟩ := isCompactObject_and_isWeakTriangulatedGenerator_of_isPerfect
      X hqc hqs G hG hgen
    exact exists_isLE_of_highHomVanishingOnCompact X hqc hqs E
      (highHomVanishingOnCompact_of_generator _ hGc hGg E.obj ⟨N, hN⟩)
  tfae_have 2 ↔ 3 := exists_subsingleton_hom_shift_neg_iff G E.obj
  tfae_have 3 ↔ 4 := (exists_isLE_globalDerivedHom_iff X G E.obj).symm
  tfae_have 3 ↔ 5 := exists_congr fun _ => forall_congr' fun i => imp_congr_right fun _ =>
    subsingleton_hom_shift_iff_isZero_homology_tensorDual X G hG E.obj i
  tfae_have 5 ↔ 6 := (exists_isLE_iff_exists_isZero_homology _).symm
  tfae_finish

end AlgebraicGeometry.Space

end

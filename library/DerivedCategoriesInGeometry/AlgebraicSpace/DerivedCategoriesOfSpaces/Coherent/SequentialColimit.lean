/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import Preliminaries.DerivedCategories.DerivedCategory.SerreNatTransDevissage
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CountablyGenerated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardSheafHomHomotopyColimit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SpaceDerivedCategory
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.StandardTStructure
public import Preliminaries.DerivedCategories.SequentialColimit
public import TriangulatedCategories.Generation.HomotopyColimitCompact
import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.PerfVanishing

/-!
# Bounded complexes with countably generated cohomology

On a Noetherian algebraic space, an object of the derived category with bounded, quasi-coherent and
countably generated cohomology is the homotopy colimit of a sequence of bounded coherent complexes
in the same degrees, whose cohomology injects into its own.

## Main results

* `DCAG.AlgebraicSpace.exists_comp_eq_and_exists_comp_map_eq_zero_of_isCoherent`: the
  morphisms from a complex with coherent cohomology to a homotopy colimit.
* `DCAG.AlgebraicSpace.homCommutesWithSequentialColimits_isCoherent`: the morphisms from a
  coherent module commute with sequential colimits of bounded coherent complexes.
* `DCAG.AlgebraicSpace.exists_isHomotopyColimitWith_of_isCountablyGenerated`: the statement
  above.

## References

* [Lan26c, Lemma A.3]
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08HP, 0949, 094A.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] isGrothendieckAbelian_modules

/-- Colimits of sequences of modules on an algebraic space are exact. -/
theorem hasExactColimitsOfShape_nat_modules (X : AlgebraicSpaces B S hS) :
    HasExactColimitsOfShape ℕ (Space.Modules.{u, u} B S hS X.1 X.2) :=
  (AB5OfSize_of_univLE.{0, 0, u, u} (Space.Modules.{u, u} B S hS X.1 X.2)).ofShape ℕ

attribute [local instance] hasExactColimitsOfShape_nat_modules

/-- **Morphisms from a complex with coherent cohomology to a homotopy colimit.**  Let `X` be a
Noetherian algebraic space, and `L` the homotopy colimit of a sequence of objects `Fₛ` with
quasi-coherent cohomology, `L` and the `Fₛ` being in degrees `≥ a`.  If `A` is bounded above with
coherent cohomology, a morphism from `A` to `L` factors through the sequence, and a morphism from
`A` to some `Fᵣ` which vanishes in `L` vanishes in the sequence.  Such an `A` is approximated by
perfect complexes ([Stacks, Tag 08HP]), which are compact in $D_{qc}(X)$. -/
theorem exists_comp_eq_and_exists_comp_map_eq_zero_of_isCoherent
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    [HasColimitsOfShape (Discrete ℕ) (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))]
    {F : ℕ ⥤ DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)}
    {L : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)} {j : ∀ s, F.obj s ⟶ L}
    (h : IsHomotopyColimitWith F L j) {a n : ℤ} (hL : L.IsGE a) (hF : ∀ s, (F.obj s).IsGE a)
    (hFq : ∀ s, Dqc X (F.obj s)) {A : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)}
    (hAn : A.IsLE n) (hA : ∀ k, isCoherent.{u, u} B S hS X.1 X.2
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) k).obj A)) (r : ℕ) :
    (∀ z : A ⟶ L, ∃ (r' : ℕ) (_ : r ≤ r') (w : A ⟶ F.obj r'), w ≫ j r' = z) ∧
      ∀ w : A ⟶ F.obj r, w ≫ j r = 0 →
        ∃ (r' : ℕ) (h : r ≤ r'), w ≫ F.map (homOfLE h) = 0 := by
  have := hasCoproducts X Set.univ isClosed_univ
  let G := quasicoherentDerivedSupportedOnι X Set.univ
  let t := WeakApproximability.standardTStructure X Set.univ
  let F' : ℕ ⥤ DqcZ X Set.univ := ObjectProperty.lift _ (ObjectProperty.lift _ F hFq)
    fun _ _ ↦ Set.subset_univ _
  have hd : HasColimitsOfShape (Discrete ℕ) (DqcZ X Set.univ) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (Equiv.ulift.{u} (α := ℕ)))
  have hp : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) G := by
    have := isClosedUnderColimitsOfShape_quasicoherentDerivedSupportedOn X Set.univ isClosed_univ
      (ULift.{u} ℕ)
    infer_instance
  have hp' : PreservesColimitsOfShape (Discrete ℕ) G :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence (Equiv.ulift.{u} (α := ℕ))) G
  -- `A` as an object of `D_qc(X)`, and its approximation by a compact object
  let A' : DqcZ X Set.univ := ⟨⟨A, fun k ↦ (hA k).toIsQuasicoherentOnSite⟩,
    fun _ ↦ Set.subset_univ _⟩
  have hAm : WeakApproximability.standardMinusC X Set.univ A' :=
    (WeakApproximability.standardMinusC_iff_of_isNoetherian X hX Set.univ isClosed_univ
      (by simp) A').2
      ⟨⟨n, (DerivedCategory.isLE_iff A n).1 hAn⟩, fun k ↦ (hA k).toIsCoherentOnSite⟩
  obtain ⟨P, C, f, g, k, hT, hP, hC⟩ := hAm (max 1 (2 - a)) (by lia)
  have hC' : t.IsLE C (a - 2) :=
    have : t.IsLE C (-max 1 (2 - a)) := ⟨hC⟩
    t.isLE_of_le C (-max 1 (2 - a)) (a - 2) (by lia)
  have : IsCompactObject.{u} P := hP
  have hG (K₀ : DqcZ X Set.univ) (φ : L ≅ G.obj K₀) : (G.obj K₀).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso φ a
  exact IsHomotopyColimitWith.exists_comp_eq_and_exists_comp_map_eq_zero.{u} G t (F := F') h
    (fun s ↦ (WeakApproximability.standardTStructure_isGE_iff X Set.univ _ a).2 (hF s))
    (fun K₀ ⟨φ⟩ ↦ (WeakApproximability.standardTStructure_isGE_iff X Set.univ _ a).2 (hG K₀ φ)) hT r

/-- The derived category of an algebraic space has countable direct sums. -/
theorem hasColimitsOfShape_discrete_nat (X : AlgebraicSpaces B S hS) :
    HasColimitsOfShape (Discrete ℕ) (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) :=
  have := DerivedCategory.hasCountableCoproducts (A := Space.Modules.{u, u} B S hS X.1 X.2)
  inferInstance

/-- **The morphisms from a coherent module commute with sequential colimits**, on a Noetherian
algebraic space: a morphism from a shift of a coherent module to the colimit of a sequence of
complexes with coherent cohomology in a bounded range of degrees factors through the sequence, and
it vanishes in the sequence if it vanishes in the colimit. -/
theorem homCommutesWithSequentialColimits_isCoherent
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) :
    DerivedCategory.HomCommutesWithSequentialColimits (isCoherent.{u, u} B S hS X.1 X.2) := by
  intro K a b hK M hM n r
  have := hasColimitsOfShape_discrete_nat X
  let A : D B S hS X := DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ n).obj M)
  have hA : A.IsLE n := DerivedCategory.TStructure.t.isLE_of_iso
    ((DerivedCategory.singleFunctorIsoCompQ _ n).app M) n
  exact exists_comp_eq_and_exists_comp_map_eq_zero_of_isCoherent hX (F := K ⋙ DerivedCategory.Q)
    (DerivedCategory.isHomotopyColimitWith_Q_obj_colimit K)
    (DerivedCategory.isGE_Q_obj_colimit K a fun s ↦ (hK s).1) (fun s ↦ (hK s).1)
    (fun s k ↦ ((hK s).2.2 k).toIsQuasicoherentOnSite) hA
    (DerivedCategory.prop_homologyFunctor_single (isCoherent.{u, u} B S hS X.1 X.2) hM n) r

/-- A countably generated quasi-coherent module on a Noetherian algebraic space is the union of a
sequence of coherent submodules. -/
theorem sequentialUnions_isCoherent_of_isCountablyGenerated
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    {F : Space.Modules.{u, u} B S hS X.1 X.2} (hF : IsCountablyGenerated F) :
    (isCoherent.{u, u} B S hS X.1 X.2).sequentialUnions F := by
  obtain ⟨P, hP, hPc, h⟩ := exists_monotone_isCoherent_forall_le_imp_eq_top hX hF
  exact ObjectProperty.sequentialUnions_of_monotone hP hPc h

/-- **Bounded complexes with countably generated cohomology are homotopy colimits of bounded
coherent complexes** ([Lan26c, Lemma A.3]).  Let `X` be a Noetherian algebraic space and `E` an
object of `D(𝒪_X)` with cohomology in degrees `[a, b]`, each cohomology module being quasi-coherent
with countably generated sections over the affine schemes étale over `X`.  Then `E` is the homotopy
colimit of a sequence of objects with coherent cohomology in degrees `[a, b]`, whose cohomology
modules inject into those of `E`. -/
theorem exists_isHomotopyColimitWith_of_isCountablyGenerated
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (E : D B S hS X) (a b : ℤ) [E.IsGE a] [E.IsLE b]
    (hE : ∀ i, IsCountablyGenerated
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)) :
    ∃ (L : ℕ ⥤ CochainComplex (Space.Modules.{u, u} B S hS X.1 X.2) ℤ)
      (c : ∀ s, DerivedCategory.Q.obj (L.obj s) ⟶ E),
      IsHomotopyColimitWith (L ⋙ DerivedCategory.Q) E c ∧
        ∀ s, (DerivedCategory.Q.obj (L.obj s)).IsGE a ∧ (DerivedCategory.Q.obj (L.obj s)).IsLE b ∧
          ∀ i, isCoherent.{u, u} B S hS X.1 X.2
            ((DerivedCategory.homologyFunctor _ i).obj (DerivedCategory.Q.obj (L.obj s))) ∧
              Mono ((DerivedCategory.homologyFunctor _ i).map (c s)) := by
  have h := @DerivedCategory.isSequentialColimit_of_sequentialUnions.{u} _ _ _ _ _ _ _ _ _ _
    (homCommutesWithSequentialColimits_isCoherent hX) E a b ‹_› ‹_› fun i ↦
      sequentialUnions_isCoherent_of_isCountablyGenerated hX (hE i)
  exact h.exists_isHomotopyColimitWith

end DCAG.AlgebraicSpace

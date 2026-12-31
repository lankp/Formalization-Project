/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalConnectingHom.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalAction.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChange.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SectionsRestriction.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtGradedModule.Defs
import SchemeTheory.Schemes.SectionsAlgebra.Defs
import TriangulatedCategories.Linear.ExtGrowth.Defs
import Preliminaries.CommutativeAlgebra.PolynomialGrowth.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumber.Defs
import Preliminaries.ModulesOnSites.DoubleDegrees.Defs
import SchemeTheory.Schemes.Modules.GradedModuleOfOperators.Defs
import Preliminaries.ModulesOnSites.Sheaf.GradedFiniteType
import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalarEquivalence
import Preliminaries.DerivedCategories.DerivedGlobalSections
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
import SchemeTheory.Varieties.EulerChar.CohomologyLinear
import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Preliminaries.SitesAndSheaves.CechComplex
import Preliminaries.Tags.StacksAttribute
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.SectionsOnASubsingletonSpace
import Preliminaries.CohomologyOfSheaves.InternalHom.ExtSheaves
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Criterion
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedInvariance
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtFiniteType
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Syntomic
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCohomologyGrowth
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.CompleteIntersectionFiniteAcyclicClosure

/-!
# The solution of the third-tier comparator for [Lan26l]

Each statement of `preprints/Full/Lan26l.lean`, proved from the library's tagged
theorems: the solution module of `comparator/Full/Lan26l.json`.
-/

namespace Lan26l

section

open CategoryTheory AlgebraicGeometry Filter Asymptotics
open DCAG.CompleteIntersection

universe u

attribute [local instance 10000] HasDerivedCategory.standard
-- AxiomMath has several proofs of these properties of sheaves of modules; one is chosen here, so
-- that the statements are the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000] DCAG.SheafOfModules.coefficientSheafification
  DCAG.SheafOfModules.coefficientLocallyBijective
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.hasMapBifunctor_sheafTensor
-- The solution imports more than the challenge.  Without this line Lean takes these two instances
-- in the statements, and the challenge does not import them.
attribute [-instance] DCAG.DerivedModel.shiftFunctor_additive_standard
  DCAG.SheafOfModules.PullbackIsoTensor.abelianModules

variable (k : Type u) [Field k]

variable {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁]
  [IsProper f₂]

/-- **Theorem 1.2**, by
`DCAG.CompleteIntersection.isLocalCompleteIntersection_iff_of_isEquivalence`. -/
theorem thm_lci (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂) [Φ.CommShift ℤ]
    [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₁.IsLocalCompleteIntersection ↔ Y₂.IsLocalCompleteIntersection :=
  isLocalCompleteIntersection_iff_of_isEquivalence k f₁ f₂ Φ hΦ

/-- **Proposition 1.3**, by
`DCAG.CompleteIntersection.isLocalCompleteIntersection_tfae`. -/
theorem prop_criterion {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f
    letI := modulesLinearOverField k f
    List.TFAE [X.IsLocalCompleteIntersection,
      ∀ E : DerivedCategory X.Modules, boundedCoherentDerived X E → HasPolynomialExtGrowth k E E,
      ∀ x : X, IsClosed {x} →
        HasPolynomialExtGrowth k (DCAG.CompleteIntersection.skyscraperObj X x)
          (DCAG.CompleteIntersection.skyscraperObj X x)] :=
  isLocalCompleteIntersection_tfae k f

/-- **Corollary 1.4**, by
`DCAG.CompleteIntersection.isLocalCompleteIntersection_of_fullyFaithful`. -/
theorem cor_lci_visitor (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Full] [Φ.Faithful]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
      Y₂.IsLocalCompleteIntersection) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    Y₁.IsLocalCompleteIntersection :=
  isLocalCompleteIntersection_of_fullyFaithful k f₁ f₂ Φ hΦ h

/-- **Corollary 1.5**, by
`DCAG.CompleteIntersection.syntomic_iff_of_areFourierMukaiPartners`. -/
theorem cor_syntomic {S Y₁ Y₂ : Scheme.{u}} [IsNoetherian S] (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
    [IsProper f₁] [Flat f₁] [IsProper f₂] [Flat f₂]
    (h : DCAG.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
    Syntomic f₁ ↔ Syntomic f₂ :=
  syntomic_iff_of_areFourierMukaiPartners f₁ f₂ h

/-- **Lemma 2.1**, by
`LocalCompleteIntersection.isCompleteIntersectionRing_iff_hasPolynomialGrowth_bettiNumber`. -/
theorem lem_gulliksen (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    LocalCompleteIntersection.IsCompleteIntersectionRing R ↔
      HasPolynomialGrowth (IsLocalRing.bettiNumber R (IsLocalRing.ResidueField R)) :=
  LocalCompleteIntersection.isCompleteIntersectionRing_iff_hasPolynomialGrowth_bettiNumber R

/-- **Lemma 3.1**, the isomorphism, by
`DCAG.CompleteIntersection.homSkyscraperObjLinearEquiv`, which is passing to the stalk by
`DCAG.CompleteIntersection.homSkyscraperObjLinearEquiv_apply`. -/
theorem lem_skyscraper_isomorphism {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (x : X) (hx : IsClosed ({x} : Set X)) (n : ℤ) :
    letI := modulesLinearOverField k f
    letI := Module.compHom
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧)
      (Scheme.stalkStructureMap k f x)
    let O : X.Modules := (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
      (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf)
    let T := DCAG.ModuleSkyscraper.modulesStalkFunctor X x
    ∃ (σ : DCAG.CompleteIntersection.skyscraperObj X x ≅
        (DerivedCategory.singleFunctor X.Modules 0).obj O)
      (ε : T.obj O ≅
        ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x)))
      (φ : (DCAG.CompleteIntersection.skyscraperObj X x ⟶
          (DCAG.CompleteIntersection.skyscraperObj X x)⟦n⟧) ≃ₗ[k]
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
            (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
          ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
            (ModuleCat.of (X.presheaf.stalk x)
              (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧)),
      ε.hom (O.presheaf.germ ⊤ x trivial (1 : Γ(Spec (X.residueField x), ⊤))) = 1 ∧
      let e := T.mapDerivedCategory.mapIso σ ≪≫ (T.mapDerivedCategorySingleFunctor 0).app O ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso ε
      ∀ u, φ u = e.inv ≫ T.mapDerivedCategory.map u ≫
        (T.mapDerivedCategory.commShiftIso n).hom.app _ ≫ e.hom⟦n⟧' :=
  ⟨skyscraperObjIsoSingle x hx, stalkResidueFieldSheafIso x hx,
    homSkyscraperObjLinearEquiv k f x hx n, stalkResidueFieldSheafIso_hom_germ_one x hx,
    homSkyscraperObjLinearEquiv_apply k f x hx n⟩

/-- **Lemma 3.1**, the dimension, by
`DCAG.CompleteIntersection.finite_and_finrank_hom_skyscraperObj`. -/
theorem lem_skyscraper_dimension {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (x : X) (hx : IsClosed ({x} : Set X)) (n : ℕ) :
    letI := modulesLinearOverField k f
    letI := Scheme.residueFieldAlgebraOfStalkStructureMap k f x
    Module.Finite k (DCAG.CompleteIntersection.skyscraperObj X x ⟶
        (DCAG.CompleteIntersection.skyscraperObj X x)⟦(n : ℤ)⟧) ∧
      Module.finrank k (DCAG.CompleteIntersection.skyscraperObj X x ⟶
          (DCAG.CompleteIntersection.skyscraperObj X x)⟦(n : ℤ)⟧) =
        Module.finrank k (X.residueField x) *
          IsLocalRing.bettiNumber (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x)) n :=
  finite_and_finrank_hom_skyscraperObj k f x hx n

/-- **Lemma 5.2**, the first claim, by
`DCAG.CompleteIntersection.isCoherent_hochschildSheaf`,
`isIso_unit_app_derivedSheafExt_derivedPushforwardStructureSheaf` and
`derivedPushforwardHochschildSheafIso` of the same namespace. -/
theorem lem_global_hoch_coherent_module {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    (DCAG.CompleteIntersection.hochschildSheaf f).IsCoherent ∧
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (Limits.pullback.diagonal f)).unit.app
      (DCAG.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
        (DCAG.CompleteIntersection.derivedPushforwardStructureSheaf
          (Limits.pullback.diagonal f))
        (DCAG.CompleteIntersection.derivedPushforwardStructureSheaf
          (Limits.pullback.diagonal f)) 2)) ∧
    Nonempty ((derivedPushforwardModules (Limits.pullback.diagonal f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          (DCAG.CompleteIntersection.hochschildSheaf f)) ≅
      (DerivedCategory.singleFunctor (Limits.pullback f f).Modules 0).obj
        (DCAG.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
          (DCAG.CompleteIntersection.derivedPushforwardStructureSheaf
            (Limits.pullback.diagonal f))
          (DCAG.CompleteIntersection.derivedPushforwardStructureSheaf
            (Limits.pullback.diagonal f)) 2)) :=
  have := LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.fst f f ≫ f)
  ⟨isCoherent_hochschildSheaf f,
    isIso_unit_app_derivedSheafExt_derivedPushforwardStructureSheaf (Limits.pullback.diagonal f) 2,
    ⟨derivedPushforwardHochschildSheafIso f⟩⟩

section Global

open Opposite DCAG.CompleteIntersection ModuleCat.Algebra

-- the instances that the challenge and its solution must choose in the same way
attribute [local instance 10000] SheafOfModules.instAbelian
  DCAG.Cohomology.SubsingletonSections.preservesFiniteLimits_restrictScalars
  DCAG.Cohomology.SubsingletonSections.preservesFiniteColimits_restrictScalars

/-- **Lemma 5.2**, by `hochschildSheafAffineEquiv_restrict`. -/
theorem lem_global_hoch_sections {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    ∃ e : ∀ {U : X.Opens}, IsAffineOpen U →
        letI := Scheme.sectionsAlgebra k f U
        Γ(hochschildSheaf f, U) ≃ₗ[Γ(X, U)]
          Abelian.Ext (DCAG.CompleteIntersection.diagonalModule k Γ(X, U))
            (DCAG.CompleteIntersection.diagonalModule k Γ(X, U)) 2,
      ∀ {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U)) (v : Γ(hochschildSheaf f, U)),
        letI := Scheme.sectionsAlgebra k f U
        letI := Scheme.sectionsAlgebra k f (X.basicOpen s)
        letI := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
        haveI := Scheme.isScalarTower_sectionsAlgebra k f (X.basicOpen_le s)
        (e hU v).hom ≫ (diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s))⟦(2 : ℤ)⟧' =
          diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s) ≫
            (tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.map
              (e (hU.basicOpen s) ((hochschildSheaf f).presheaf.map
                (homOfLE (X.basicOpen_le s)).op v)).hom ≫
              ((tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.commShiftIso
                (2 : ℤ)).hom.app _ :=
  ⟨fun hU ↦ hochschildSheafAffineEquiv f hU, fun hU s v ↦
    hochschildSheafAffineEquiv_restrict f hU (hU.basicOpen s) (X.basicOpen_le s) v⟩

/-- **Lemma 5.2**, by `sheafExtAffineEquiv_smul_gen`. -/
theorem lem_global_hoch_graded_module {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    ∃ e : ∀ {U : X.Opens}, IsAffineOpen U →
        letI := Scheme.sectionsAlgebra k f U
        Γ(hochschildSheaf f, U) ≃ₗ[Γ(X, U)]
          Abelian.Ext (DCAG.CompleteIntersection.diagonalModule k Γ(X, U))
            (DCAG.CompleteIntersection.diagonalModule k Γ(X, U)) 2,
      (∀ {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U)) (v : Γ(hochschildSheaf f, U)),
        letI := Scheme.sectionsAlgebra k f U
        letI := Scheme.sectionsAlgebra k f (X.basicOpen s)
        letI := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
        haveI := Scheme.isScalarTower_sectionsAlgebra k f (X.basicOpen_le s)
        (e hU v).hom ≫ (diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s))⟦(2 : ℤ)⟧' =
          diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s) ≫
            (tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.map
              (e (hU.basicOpen s) ((hochschildSheaf f).presheaf.map
                (homOfLE (X.basicOpen_le s)).op v)).hom ≫
              ((tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.commShiftIso
                (2 : ℤ)).hom.app _) ∧
      ∀ E F : DerivedCategory X.Modules, boundedCoherentDerived X E → boundedCoherentDerived X F →
        ∃ (ε : ∀ {U : X.Opens} (hU : IsAffineOpen U) (q : ℤ),
            Γ(sheafExtModule E F q, U) ≃ₗ[Γ(X, U)]
              ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj E ⟶
                ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj
                  F)⟦q⟧))
          (M : SheafOfModules.GradedModule.{u, u, u}
            (Scheme.Modules.symmetricAlgebra X (hochschildSheaf f)).doubleDegrees)
          (μ : ∀ q, M.piece q ≅ sheafExtModule E F q),
          (∀ (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U))
              (x : Γ(sheafExtModule E F q, U)),
            let r := restrictionHom (X.basicOpen_le s)
            have hr := hU.map_fromSpec (hU.basicOpen s) (homOfLE (X.basicOpen_le s)).op
            let G := (ModuleCat.restrictScalars.{u, u, u} r.hom).mapDerivedCategory
            ε hU q x ≫ (derivedSectionsChartRestrict
                (DCAG.CompleteIntersection.affineChart hU)
                  (DCAG.CompleteIntersection.affineChart (hU.basicOpen s)) r hr F)⟦q⟧' =
              derivedSectionsChartRestrict (DCAG.CompleteIntersection.affineChart hU)
                (DCAG.CompleteIntersection.affineChart (hU.basicOpen s)) r hr E ≫
                G.map (ε (hU.basicOpen s) q ((sheafExtModule E F q).presheaf.map
                  (homOfLE (X.basicOpen_le s)).op x)) ≫ (G.commShiftIso q).hom.app _) ∧
          ∀ (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U) (v : Γ(hochschildSheaf f, U))
              (x : (M.piece q).val.obj (op U)),
            letI := Scheme.sectionsAlgebra k f U
            ε hU (q + 2) ((μ (q + 2)).hom.val.app (op U) (M.smul q 2 (op U) x
                ((symmetricAlgebraGenTwo (hochschildSheaf f)).val.app (op U) v))) =
              diagonalExtOperator (e hU v)
                ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj E) ≫
                (ε hU q ((μ q).hom.val.app (op U) x))⟦(2 : ℤ)⟧' ≫
                  (shiftFunctorAdd' _ q 2 (q + 2) rfl).inv.app
                    ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj
                      F) := by
  refine ⟨fun hU ↦ hochschildSheafAffineEquiv f hU, fun hU s v ↦
    hochschildSheafAffineEquiv_restrict f hU (hU.basicOpen s) (X.basicOpen_le s) v,
    fun E F hE hF ↦ ?_⟩
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨fun hU q ↦ sheafExtAffineEquiv E F hE hF hU q, sheafExtGradedModule f E F hE hF,
    fun q ↦ Iso.refl _, fun q U hU s x ↦
      (sheafExtAffineEquiv_restrict E F hE hF hU (hU.basicOpen s) (X.basicOpen_le s) q x).symm,
    fun q U hU v x ↦ sheafExtAffineEquiv_smul_gen f E F hE hF q hU v x⟩

/-- **Proposition 5.3**, by `isFiniteType_sheafExtGradedModule`. -/
theorem prop_coherent_over_sym {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (E F : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hF : boundedCoherentDerived X F)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f
      ∀ x ∈ Scheme.Modules.derivedSupp E, IsClosed {x} →
      LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x)) :
    ∃ e : ∀ {U : X.Opens}, IsAffineOpen U →
        letI := Scheme.sectionsAlgebra k f U
        Γ(hochschildSheaf f, U) ≃ₗ[Γ(X, U)]
          Abelian.Ext (DCAG.CompleteIntersection.diagonalModule k Γ(X, U))
            (DCAG.CompleteIntersection.diagonalModule k Γ(X, U)) 2,
      (∀ {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U)) (v : Γ(hochschildSheaf f, U)),
        letI := Scheme.sectionsAlgebra k f U
        letI := Scheme.sectionsAlgebra k f (X.basicOpen s)
        letI := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
        haveI := Scheme.isScalarTower_sectionsAlgebra k f (X.basicOpen_le s)
        (e hU v).hom ≫ (diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s))⟦(2 : ℤ)⟧' =
          diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s) ≫
            (tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.map
              (e (hU.basicOpen s) ((hochschildSheaf f).presheaf.map
                (homOfLE (X.basicOpen_le s)).op v)).hom ≫
              ((tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.commShiftIso
                (2 : ℤ)).hom.app _) ∧
      ∃ (ε : ∀ {U : X.Opens} (hU : IsAffineOpen U) (q : ℤ),
          Γ(sheafExtModule E F q, U) ≃ₗ[Γ(X, U)]
            ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj E ⟶
              ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj F)⟦q⟧))
        (M : SheafOfModules.GradedModule.{u, u, u}
          (Scheme.Modules.symmetricAlgebra X (hochschildSheaf f)).doubleDegrees)
        (μ : ∀ q, M.piece q ≅ sheafExtModule E F q),
        M.IsFiniteType ∧
        (∀ (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U))
            (x : Γ(sheafExtModule E F q, U)),
          let r := restrictionHom (X.basicOpen_le s)
          have hr := hU.map_fromSpec (hU.basicOpen s) (homOfLE (X.basicOpen_le s)).op
          let G := (ModuleCat.restrictScalars.{u, u, u} r.hom).mapDerivedCategory
          ε hU q x ≫ (derivedSectionsChartRestrict
              (DCAG.CompleteIntersection.affineChart hU)
                (DCAG.CompleteIntersection.affineChart (hU.basicOpen s)) r hr F)⟦q⟧' =
            derivedSectionsChartRestrict (DCAG.CompleteIntersection.affineChart hU)
              (DCAG.CompleteIntersection.affineChart (hU.basicOpen s)) r hr E ≫
              G.map (ε (hU.basicOpen s) q ((sheafExtModule E F q).presheaf.map
                (homOfLE (X.basicOpen_le s)).op x)) ≫ (G.commShiftIso q).hom.app _) ∧
        ∀ (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U) (v : Γ(hochschildSheaf f, U))
            (x : (M.piece q).val.obj (op U)),
          letI := Scheme.sectionsAlgebra k f U
          ε hU (q + 2) ((μ (q + 2)).hom.val.app (op U) (M.smul q 2 (op U) x
              ((symmetricAlgebraGenTwo (hochschildSheaf f)).val.app (op U) v))) =
            diagonalExtOperator (e hU v)
              ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj E) ≫
              (ε hU q ((μ q).hom.val.app (op U) x))⟦(2 : ℤ)⟧' ≫
                (shiftFunctorAdd' _ q 2 (q + 2) rfl).inv.app
                  ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj
                    F) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨fun hU ↦ hochschildSheafAffineEquiv f hU, fun hU s v ↦
    hochschildSheafAffineEquiv_restrict f hU (hU.basicOpen s) (X.basicOpen_le s) v,
    fun hU q ↦ sheafExtAffineEquiv E F hE hF hU q, sheafExtGradedModule f E F hE hF,
    fun q ↦ Iso.refl _, isFiniteType_sheafExtGradedModule f E F hE hF h,
    fun q U hU s x ↦
      (sheafExtAffineEquiv_restrict E F hE hF hU (hU.basicOpen s) (X.basicOpen_le s) q x).symm,
    fun q U hU v x ↦ sheafExtAffineEquiv_smul_gen f E F hE hF q hU v x⟩

end Global

/-- **Lemma 5.4**, by
`AlgebraicGeometry.finite_and_isBigO_finrank_derivedCohomologyOverField_tensorPow`. -/
theorem lem_proper_field_estimates_cohomology {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L] (d : ℕ)
    (E : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hd : topologicalKrullDim (Scheme.Modules.derivedSupp E) ≤ (d : WithBot ℕ∞)) (i : ℤ) :
    (∀ m : ℕ, Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver f).obj
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (DCAG.Ample.tensorPowModule X L m)))))) ∧
    (fun m : ℕ ↦ (Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver f).obj
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (DCAG.Ample.tensorPowModule X L m))))) : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ d :=
  finite_and_isBigO_finrank_derivedCohomologyOverField_tensorPow k f L d E hE hd i

/-- **Theorem 5.5**, by
`DCAG.CompleteIntersection.hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk`. -/
theorem thm_global_growth {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (E F : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hF : boundedCoherentDerived X F)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f
      ∀ x ∈ Scheme.Modules.derivedSupp E, IsClosed {x} →
      LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x)) :
    letI := modulesLinearOverField k f
    HasPolynomialExtGrowth k E F :=
  hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk k f E F hE hF h

/-- **Remark 6.1**, the first sentence, by
`DCAG.CompleteIntersection.isTriangulated_and_linear_fourierMukaiOn`. -/
theorem rmk_general_equivalence {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
    (f₂ : Y₂ ⟶ Spec (.of k)) (E : DerivedCategory (Limits.pullback f₁ f₂).Modules)
    (_ : boundedCoherentDerived _ E)
    (hE : ∀ M : BoundedCoherentDerived Y₁,
      boundedCoherentDerived Y₂ ((fourierMukai f₁ f₂ E).obj M.obj))
    (_ : (fourierMukaiOn f₁ f₂ E (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
      hE).IsEquivalence) :
    (fourierMukaiOn f₁ f₂ E _ _ hE).IsTriangulated ∧
      (letI := modulesLinearOverField k f₁
       letI := modulesLinearOverField k f₂
       (fourierMukaiOn f₁ f₂ E _ _ hE).Linear k) :=
  isTriangulated_and_linear_fourierMukaiOn k f₁ f₂ E hE

/-- **Remark 6.1**, by
`DCAG.CompleteIntersection.isLocalCompleteIntersection_iff_of_areFourierMukaiPartners`. -/
theorem rmk_general (h : DCAG.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₁.IsLocalCompleteIntersection ↔ Y₂.IsLocalCompleteIntersection :=
  isLocalCompleteIntersection_iff_of_areFourierMukaiPartners k f₁ f₂ h

end

end Lan26l

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/Family.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; reduced to the
declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatGlobalSectionsBaseChange
public import Mathlib.CategoryTheory.Noetherian
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TwoTermComplex.Noetherian
public import SchemeTheory.CohomologyOfSchemes.Perfect.ProperFlatGlobalSections
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.CohomologyOfSchemes.TwoAffineCech.TwoAffineCover
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleBaseChange
public import SchemeTheory.Schemes.ModuleGlobalSections

/-!
# Schemes covered by two affine opens

Let `f : X ⟶ Spec A` be separated, `X = U₀ ∪ U₁` with affine opens, and `F` a quasi-coherent module.
Then `H⁰(X, F)` and `H¹(X, F)` are the kernel and the cokernel of
`Γ(U₀, F) × Γ(U₁, F) ⟶ Γ(U₀ ∩ U₁, F)`.  This map is compatible with base change, and for a proper
morphism and a coherent module over a Noetherian ring its kernel and cokernel are finite.

## Main definitions

* `cohomologyZeroIso`, `cohomologyOneIso`: the two isomorphisms.
* `baseChangeEquiv`: the base change of the Čech complex.

## Main results

* `baseChangeEquiv_comm`: the compatibility with the differential.
* `moduleFinite_cohomology`: the finiteness of cohomology.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01FM, 02O6
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

universe u

namespace DCAG.TwoAffineCech

/-- A family of at least three elements of a set with two elements is not injective. -/
theorem not_injective_of_two_le {p : ℕ} (hp : 2 ≤ p) (i : Fin (p + 1) → Cover.{u}) :
    ¬ Function.Injective i := by
  intro hi
  have := Fintype.card_le_of_injective i hi
  simp only [Fintype.card_fin, Fintype.card_ulift] at this
  lia

section Basic

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (U : Cover.{u} → X.Opens) (F : X.Modules)

/-- The alternating Čech complex of two opens is zero from the degree `2` on. -/
theorem isZero_X_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    IsZero ((DCAG.Cech.alternatingCechModuleComplex f U F).X p) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun s t ↦ ?_⟩
  apply Subtype.ext
  funext i
  rw [s.2.1 i (not_injective_of_two_le hp i), t.2.1 i (not_injective_of_two_le hp i)]

/-- The cohomology of the Čech complex in degree `0` is the kernel of its differential. -/
def homologyZeroIso :
    (DCAG.Cech.alternatingCechModuleComplex f U F).homology 0 ≅
      ModuleCat.of A (LinearMap.ker (cechD f U F)) :=
  (DCAG.Cech.alternatingCechModuleComplex f U F).isoHomologyπ₀.symm ≪≫
    IsLimit.conePointUniqueUpToIso
      ((DCAG.Cech.alternatingCechModuleComplex f U F).cyclesIsKernel 0 1 (by simp))
      (kernelIsKernel _) ≪≫
    ModuleCat.kernelIsoKer _

/-- The cohomology of the Čech complex in degree `1` is the cokernel of its differential. -/
def homologyOneIso :
    (DCAG.Cech.alternatingCechModuleComplex f U F).homology 1 ≅
      ModuleCat.of A ((DCAG.Cech.alternatingCechModuleComplex f U F).X 1 ⧸
        LinearMap.range (cechD f U F)) :=
  (DCAG.Cech.alternatingCechModuleComplex f U F).isoHomologyι 1 2 (by simp)
      ((isZero_X_of_two_le f U F (le_refl 2)).eq_of_tgt _ _) ≪≫
    IsColimit.coconePointUniqueUpToIso
      ((DCAG.Cech.alternatingCechModuleComplex f U F).opcyclesIsCokernel 0 1 (by simp))
      (cokernelIsCokernel _) ≪≫
    ModuleCat.cokernelIsoRangeQuotient _

variable [IsSeparated f] [F.IsQuasicoherent] (hU : (⊤ : X.Opens) = ⨆ i, U i)
  (hUaff : ∀ i, IsAffineOpen (U i))

/-- The Čech complex of two affine opens computes the cohomology of `F` as a module over `A`. -/
def homologyIsoCohomology (m : ℕ) :
    (DCAG.Cech.alternatingCechModuleComplex f U F).homology m ≅
      (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).obj
        ((((AlgebraicGeometry.moduleGlobalSections X)).rightDerived m).obj F) :=
  ((DCAG.Cech.alternatingCechModuleComplex f U F).extendHomologyIso
      ComplexShape.embeddingUpNat (j := m) (j' := (m : ℤ)) rfl).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ (m : ℤ)).mapIso
      (DCAG.AlgebraicGeometry.ProperFlatGlobalSections.baseAlternatingCechComplexIsoExtend
        f U hU F).symm ≪≫
    DCAG.AlgebraicGeometry.ProperFlatGlobalSections.homologyBaseAlternatingCechComplexIso
      f U hU F (fun _ s ↦ DCAG.Cech.inter_isAffineOpen f U hUaff s) m

/-- The group `H⁰(X, F)` is the kernel of the Čech differential. -/
def cohomologyZeroIso :
    (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).obj
        ((((AlgebraicGeometry.moduleGlobalSections X)).rightDerived 0).obj F) ≅
      ModuleCat.of A (LinearMap.ker (cechD f U F)) :=
  (homologyIsoCohomology f U F hU hUaff 0).symm ≪≫ homologyZeroIso f U F

/-- The group `H¹(X, F)` is the cokernel of the Čech differential. -/
def cohomologyOneIso :
    (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).obj
        ((((AlgebraicGeometry.moduleGlobalSections X)).rightDerived 1).obj F) ≅
      ModuleCat.of A ((DCAG.Cech.alternatingCechModuleComplex f U F).X 1 ⧸
        LinearMap.range (cechD f U F)) :=
  (homologyIsoCohomology f U F hU hUaff 1).symm ≪≫ homologyOneIso f U F

include hUaff in
/-- Both terms of the two-term Čech complex are flat over `A` when `F` is. -/
theorem flat_X (hflat : IsFlatOver f.toLRSHom.toShHom F) (n : ℕ) :
    Module.Flat A ((DCAG.Cech.alternatingCechModuleComplex f U F).X n) :=
  DCAG.Cech.alternatingCechModuleComplex_flat f U F hUaff hflat n

end Basic

/-! ### Base change -/

section BaseChange

variable {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
  {X X' : Scheme.{u}} (f : X ⟶ Spec (.of A)) (f' : X' ⟶ Spec (.of A')) (g : X' ⟶ X)
  (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
  (U : Cover.{u} → X.Opens) (F : X.Modules) [IsSeparated f] [F.IsQuasicoherent]
  (hUaff : ∀ i, IsAffineOpen (U i))

/-- The base change of a term of the Čech complex is the term of the Čech complex of the base
change. -/
def baseChangeEquiv (p : ℕ) :
    letI : Algebra A A' := φ.toAlgebra
    A' ⊗[A] (DCAG.Cech.alternatingCechModuleComplex f U F).X p ≃ₗ[A']
      (DCAG.Cech.alternatingCechModuleComplex f' (fun i ↦ g ⁻¹ᵁ U i)
        ((Scheme.Modules.pullback g).obj F)).X p :=
  letI : Algebra A A' := φ.toAlgebra
  (DCAG.Cech.alternatingCechModuleObjBaseChangeIso g U (fun i ↦ g ⁻¹ᵁ U i) (Equiv.refl _)
    F (fun _ ↦ rfl) φ f f' (DCAG.Cech.baseRingHom_comp_app φ f f' g hsq) hsq hUaff
    p).toLinearEquiv

/-- The Čech differential is compatible with base change. -/
theorem baseChangeEquiv_comm :
    letI : Algebra A A' := φ.toAlgebra
    (baseChangeEquiv φ f f' g hsq U F hUaff 1).toLinearMap ∘ₗ
        (cechD f U F).baseChange A' =
      cechD f' (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj F) ∘ₗ
        (baseChangeEquiv φ f f' g hsq U F hUaff 0).toLinearMap := by
  let : Algebra A A' := φ.toAlgebra
  have h := congrArg ModuleCat.Hom.hom
    (DCAG.Cech.alternatingCechModuleObjBaseChangeIso_comm g U (fun i ↦ g ⁻¹ᵁ U i)
      (Equiv.refl _) F (fun _ ↦ rfl) φ f f' (DCAG.Cech.baseRingHom_comp_app φ f f' g hsq) hsq
      hUaff 0)
  simp only [ModuleCat.hom_comp] at h
  exact LinearMap.ext fun x ↦ (LinearMap.congr_fun h x).symm

end BaseChange

/-! ### Finiteness over a Noetherian base -/

section Noetherian

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (U : Cover.{u} → X.Opens) (F : X.Modules) [IsSeparated f] [F.IsQuasicoherent]
  (hU : (⊤ : X.Opens) = ⨆ i, U i) (hUaff : ∀ i, IsAffineOpen (U i))

omit [IsSeparated f] [F.IsQuasicoherent] in
/-- For a proper scheme over a Noetherian ring the cohomology of a coherent module is finite. -/
theorem moduleFinite_cohomology [IsNoetherianRing A] [IsProper f] [F.IsCoherent] (i : ℕ) :
    Module.Finite A ((ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).obj
        ((((AlgebraicGeometry.moduleGlobalSections X)).rightDerived i).obj F)) := by
  have := AlgebraicGeometry.ProperCoherenceWitness.moduleFinite_cohomology f F i
  exact DCAG.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_compHom_of_surjective
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv).2
    ((ModuleCat.restrictScalars f.appTop.hom).obj
      (((AlgebraicGeometry.moduleGlobalSections X).rightDerived i).obj F))

include hU hUaff in
omit [IsSeparated f] in
/-- The kernel of the two-term Čech differential is finite over a Noetherian base. -/
theorem moduleFinite_ker [IsNoetherianRing A] [IsProper f] [F.IsCoherent] :
    Module.Finite A (LinearMap.ker (cechD f U F)) := by
  have := moduleFinite_cohomology f F 0
  exact Module.Finite.equiv (cohomologyZeroIso f U F hU hUaff).toLinearEquiv

include hU hUaff in
omit [IsSeparated f] in
/-- The cokernel of the two-term Čech differential is finite over a Noetherian base. -/
theorem moduleFinite_coker [IsNoetherianRing A] [IsProper f] [F.IsCoherent] :
    Module.Finite A ((DCAG.Cech.alternatingCechModuleComplex f U F).X 1 ⧸
      LinearMap.range (cechD f U F)) := by
  have := moduleFinite_cohomology f F 1
  exact Module.Finite.equiv (cohomologyOneIso f U F hU hUaff).toLinearEquiv

end Noetherian

end DCAG.TwoAffineCech

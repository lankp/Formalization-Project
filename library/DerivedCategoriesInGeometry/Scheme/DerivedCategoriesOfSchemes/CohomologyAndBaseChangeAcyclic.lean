/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/CohomologyAndBaseChangeAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyAndBaseChangeVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatGlobalSectionsBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.FlatComplexBaseChange
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.CohomologyOfSchemes.Perfect.ProperFlatGlobalSections
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleDegreeZero
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine

/-!
# Cohomology and base change for a flat module without higher cohomology

Let `f : X ⟶ Spec A` be proper and `ℱ` a quasi-coherent `𝒪_X`-module flat over `A` with
`Hⁱ(X, ℱ) = 0` for all `i > 0`. Then for every ring map `A ⟶ B` and every base change `X'` of `X`
to `Spec B`, the pullback `ℱ'` of `ℱ` has no higher cohomology either, and the canonical map
`Γ(X, ℱ) ⊗_A B ⟶ Γ(X', ℱ')` is an isomorphism. No Noetherian hypothesis is made.

## Main results

* `DCAG.AlgebraicGeometry.ProperFlatGlobalSections.baseChange_exact_of_exactAt`: a bounded
  complex of flat modules, exact in positive degrees, stays exact in positive degrees after every
  base change, and so does the inclusion of the kernel of its first differential.
* `DCAG.AlgebraicGeometry.ProperFlatGlobalSections.cohomologyBaseChange_of_vanishing`: the
  statement above.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
* [Stacks Project, Tag 07VK](https://stacks.math.columbia.edu/tag/07VK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.ProperFlatGlobalSections

attribute [local instance 10000] HasDerivedCategory.standard

section Acyclic

open DCAG.Cech

variable {A : Type u} [CommRing A]

/-- A bounded complex of flat modules, exact in positive degrees, stays exact in positive degrees
after every base change, and so does the inclusion of the kernel of its first differential. -/
theorem baseChange_exact_of_exactAt (L : CochainComplex (ModuleCat.{u} A) ℕ)
    [∀ n, Module.Flat A (L.X n)] (N : ℕ) (hN : ∀ m, N < m → Subsingleton (L.X m))
    (hex : ∀ n, L.ExactAt (n + 1)) {B : Type u} [CommRing B] (φ : A →+* B) :
    (∀ n, (((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj L).ExactAt (n + 1)) ∧
    ∀ {T : ModuleCat.{u} A} (ι : T ⟶ L.X 0), Function.Injective ι.hom →
      LinearMap.range ι.hom = LinearMap.ker (L.d 0 1).hom →
      letI : Algebra A B := φ.toAlgebra
      Function.Injective (ι.hom.baseChange B) ∧
        Function.Exact (ι.hom.baseChange B) ((L.d 0 1).hom.baseChange B) := by
  let d : ∀ n, L.X n →ₗ[A] L.X (n + 1) := fun n ↦ (L.d n (n + 1)).hom
  have hexA : ∀ m, Function.Exact (d m) (d (m + 1)) := fun m ↦ by
    have h := hex m
    rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff_range_eq_ker] at h
    exact LinearMap.exact_iff.2 h.symm
  let : Algebra A B := φ.toAlgebra
  obtain ⟨hPex, -, -⟩ :=
    (DCAG.FlatComplex.universallyExact.{u, u, u} d N hN 0 (fun m _ ↦ hexA m)).2 B
  refine ⟨fun n ↦ (exactAt_extendScalars_iff φ L n).2 ?_, fun ι hι hrange ↦ ?_⟩
  · simpa only [LinearMap.baseChange_eq_lTensor] using hPex n (Nat.zero_le _)
  · simpa only [LinearMap.baseChange_eq_lTensor] using
      DCAG.FlatComplex.lTensor_injective_and_exact_of_range_eq_ker d N hN hexA ι.hom hι
        hrange B

/-- The alternating Čech complex is exact in degree `n + 1` if and only if its extension to `ℤ` has
zero homology there. -/
private theorem exactAt_alternatingCechModuleComplex_iff {R : Type u} [CommRing R] {Y : Scheme.{u}}
    {g : Y ⟶ Spec (.of R)} {I : Type u} {V : I → Y.Opens} (hV : (⊤ : Y.Opens) = ⨆ i, V i)
    (G : Y.Modules) (n : ℕ) :
    (alternatingCechModuleComplex g V G).ExactAt (n + 1) ↔
      IsZero ((baseAlternatingCechComplex g V hV G).homology ((n + 1 : ℕ) : ℤ)) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact Iso.isZero_iff ((HomologicalComplex.homologyFunctor _ _ ((n + 1 : ℕ) : ℤ)).mapIso
      (baseAlternatingCechComplexIsoExtend g V hV G) ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat
      (j := n + 1) (j' := ((n + 1 : ℕ) : ℤ)) rfl).symm

end Acyclic

section Main

open DCAG.Cech

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (F : X.Modules)

/-- If the base change to `B` of the alternating Čech complex of `F` is exact in positive degrees,
then the pullback of `F` to the base change `X'` of `X` has no higher cohomology. -/
private theorem subsingleton_rightDerived_pullback_of_exactAt [IsSeparated f] [F.IsQuasicoherent]
    {I : Type u} [Finite I] [LinearOrder I] {U : I → X.Opens}
    (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (hUaff : ∀ i, IsAffineOpen (U i)) {B : Type u} [CommRing B] (φ : A →+* B)
    {X' : Scheme.{u}} {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ X}
    (hsq' : IsPullback g' f' f (Spec.map (CommRingCat.ofHom φ))) (n : ℕ)
    (hex : (((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (alternatingCechModuleComplex f U F)).ExactAt (n + 1)) :
    Subsingleton (((moduleGlobalSections X').rightDerived (n + 1)).obj
      ((Scheme.Modules.pullback g').obj F)) := by
  classical
  have := Fintype.ofFinite I
  let U' : I → X'.Opens := fun i ↦ g' ⁻¹ᵁ U i
  have : ((Scheme.Modules.pullback g').obj F).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g' F
  let D := cechBaseChangeData φ f f' g' hsq' F U hUaff U' (Equiv.refl I) fun _ ↦ rfl
  have hU' : (⊤ : X'.Opens) = ⨆ i, U' i := top_eq_iSup_preimage g' U hU
  have hz : IsZero ((alternatingCechModuleComplex f' U'
      ((Scheme.Modules.pullback g').obj F)).homology (n + 1)) :=
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 hex).of_iso
      ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso D.alternatingIso).symm
  have hz' := (exactAt_alternatingCechModuleComplex_iff hU' _ n).1
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hz)
  have h := ModuleCat.subsingleton_of_isZero (hz'.of_iso
    (homologyBaseAlternatingCechComplexIso f' U' hU' _ (iInf_preimage_isAffineOpen φ hsq' U hUaff)
      (n + 1)).symm)
  exact h

/-- If the augmented alternating Čech complex of `F` stays exact in degrees `-1` and `0` after the
base change to `B`, then the global sections of the pullback of `F` to the base change `X'` of `X`
are the base change of those of `F`. -/
private theorem isBaseChange_pullbackSections_of_exact_sectionsToAlternating [IsSeparated f]
    [F.IsQuasicoherent] {I : Type u} [Finite I] {U : I → X.Opens}
    (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (hUaff : ∀ i, IsAffineOpen (U i)) {B : Type u} [CommRing B] (φ : A →+* B)
    {X' : Scheme.{u}} {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ X}
    (hsq' : IsPullback g' f' f (Spec.map (CommRingCat.ofHom φ)))
    (hinj : letI : Algebra A B := φ.toAlgebra
      letI := sectionsModule f F ⊤
      letI (i : ℕ) := cochainModule f U F i
      Function.Injective ((sectionsToAlternatingₗ f U F fun _ ↦ le_top).baseChange B))
    (hexact : letI : Algebra A B := φ.toAlgebra
      letI := sectionsModule f F ⊤
      letI (i : ℕ) := cochainModule f U F i
      Function.Exact ((sectionsToAlternatingₗ f U F fun _ ↦ le_top).baseChange B)
        ((alternatingCechModuleD f U F 0).baseChange B)) :
    letI : Algebra A B := φ.toAlgebra
    letI := sectionsModule f F ⊤
    letI := sectionsModule f' ((Scheme.Modules.pullback g').obj F) (g' ⁻¹ᵁ ⊤)
    letI := baseSectionsModule g' F φ f' (g' ⁻¹ᵁ ⊤)
    letI := isScalarTowerBaseSections g' F φ f' (g' ⁻¹ᵁ ⊤)
    IsBaseChange B (pullbackSectionsBaseₗ g' F φ f f'
      (fun W ↦ baseRingHom_comp_app _ f f' g' hsq' W) ⊤) := by
  classical
  have := Fintype.ofFinite I
  let U' : I → X'.Opens := fun i ↦ g' ⁻¹ᵁ U i
  have hU'eq : ∀ i, U' i = g' ⁻¹ᵁ U ((Equiv.refl I) i) := fun _ ↦ rfl
  let : Algebra A B := φ.toAlgebra
  have hbase := baseRingHom_comp_app φ f f' g' hsq'
  have hUW' := preimage_le_of_le U (fun _ ↦ le_top (a := U _)) g' U' (Equiv.refl I) hU'eq
  have hcov' : g' ⁻¹ᵁ (⊤ : X.Opens) ≤ ⨆ i, U' i := le_top.trans (top_eq_iSup_preimage g' U hU).le
  let := sectionsModule f F ⊤
  let := sectionsModule f' ((Scheme.Modules.pullback g').obj F) (g' ⁻¹ᵁ ⊤)
  let := baseSectionsModule g' F φ f' (g' ⁻¹ᵁ ⊤)
  let := isScalarTowerBaseSections g' F φ f' (g' ⁻¹ᵁ ⊤)
  let (i : ℕ) := cochainModule f U F i
  let (i : ℕ) := cochainModule f' U' ((Scheme.Modules.pullback g').obj F) i
  let (i : ℕ) := baseAlternatingModule g' U' F φ f' i
  let (i : ℕ) := isScalarTowerBaseAlternating g' U' F φ f' i
  have hb := isBaseChange_alternatingCochainBaseChangeₗ g' U U' (Equiv.refl I) F hU'eq φ f f'
    hbase hsq' hUaff
  exact DCAG.FlatComplex.isBaseChange_of_left_exact_of_baseChange B
    (pullbackSectionsBaseₗ g' F φ f f' hbase ⊤) _ _
    (f' := sectionsToAlternatingₗ f' U' ((Scheme.Modules.pullback g').obj F) hUW')
    (g' := alternatingCechModuleD f' U' ((Scheme.Modules.pullback g').obj F) 0)
    (LinearMap.ext fun s ↦ alternatingCochainBaseChangeₗ_sectionsToAlternatingₗ
      f U F (fun _ ↦ le_top) g' U' (Equiv.refl I) hU'eq φ f' hbase s)
    (LinearMap.ext fun s ↦ Subtype.ext
      (cochainBaseChange_cechD g' U U' (Equiv.refl I) F hU'eq 0 s.1).symm)
    (hb 0) (hb 1) hexact hinj
    (LinearMap.exact_iff.2 (range_sectionsToAlternatingₗ f' U' _ hUW' hcov').symm)
    (sectionsToAlternatingₗ_injective f' U' _ hUW' hcov')

/-- If the inclusion of the kernel of the first differential of the alternating Čech complex of `F`
stays exact after the base change to `B`, then the global sections of the pullback of `F` to the
base change `X'` of `X` are the base change of those of `F`. -/
private theorem isBaseChange_pullbackSections_of_exact [IsSeparated f] [F.IsQuasicoherent]
    {I : Type u} [Finite I] [LinearOrder I] {U : I → X.Opens}
    (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (hUaff : ∀ i, IsAffineOpen (U i)) {B : Type u} [CommRing B] (φ : A →+* B)
    {X' : Scheme.{u}} {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ X}
    (hsq' : IsPullback g' f' f (Spec.map (CommRingCat.ofHom φ)))
    (hrow : ∀ {T : ModuleCat.{u} A} (ι : T ⟶ (alternatingCechModuleComplex f U F).X 0),
      Function.Injective ι.hom →
      LinearMap.range ι.hom = LinearMap.ker ((alternatingCechModuleComplex f U F).d 0 1).hom →
      letI : Algebra A B := φ.toAlgebra
      Function.Injective (ι.hom.baseChange B) ∧ Function.Exact (ι.hom.baseChange B)
        (((alternatingCechModuleComplex f U F).d 0 1).hom.baseChange B)) :
    letI : Algebra A B := φ.toAlgebra
    letI := sectionsModule f F ⊤
    letI := sectionsModule f' ((Scheme.Modules.pullback g').obj F) (g' ⁻¹ᵁ ⊤)
    letI := baseSectionsModule g' F φ f' (g' ⁻¹ᵁ ⊤)
    letI := isScalarTowerBaseSections g' F φ f' (g' ⁻¹ᵁ ⊤)
    IsBaseChange B (pullbackSectionsBaseₗ g' F φ f f'
      (fun W ↦ baseRingHom_comp_app _ f f' g' hsq' W) ⊤) := by
  let : Algebra A B := φ.toAlgebra
  have hcov : (⊤ : X.Opens) ≤ ⨆ i, U i := hU.le
  let := sectionsModule f F ⊤
  let (i : ℕ) := cochainModule f U F i
  have hd0 : ((alternatingCechModuleComplex f U F).d 0 1).hom = alternatingCechModuleD f U F 0 :=
    congrArg ModuleCat.Hom.hom (alternatingCechModuleComplex_d f U F 0)
  obtain ⟨inj₁, exact₁⟩ := hrow (T := ModuleCat.of A Γ(F, ⊤))
    (ModuleCat.ofHom (sectionsToAlternatingₗ f U F fun _ ↦ le_top))
    (sectionsToAlternatingₗ_injective f U F _ hcov)
    ((range_sectionsToAlternatingₗ f U F _ hcov).trans (congrArg LinearMap.ker hd0.symm))
  rw [hd0] at exact₁
  exact isBaseChange_pullbackSections_of_exact_sectionsToAlternating f F hU hUaff φ hsq' inj₁ exact₁

/-- Let `f : X ⟶ Spec A` be proper and `F` a quasi-coherent `𝒪_X`-module flat over `A` with
`Hⁱ(X, F) = 0` for `i > 0`. Then for every ring map `φ : A ⟶ B` and every base change `X'` of `X`
to `B`, the pullback of `F` to `X'` has no cohomology in positive degrees, and its global sections
are the base change of `Γ(X, F)` along `φ`, through the canonical pullback of sections. -/
theorem cohomologyBaseChange_of_vanishing [IsProper f] [F.IsQuasicoherent]
    (hflat : IsFlatOver f.toLRSHom.toShHom F)
    (hvan : ∀ i : ℕ, 0 < i → Subsingleton
      (((moduleGlobalSections X).rightDerived i).obj F))
    {B : Type u} [CommRing B] (φ : A →+* B)
    {X' : Scheme.{u}} {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ X}
    (hsq' : IsPullback g' f' f (Spec.map (CommRingCat.ofHom φ))) :
    (∀ i : ℕ, 0 < i → Subsingleton
      (((moduleGlobalSections X').rightDerived i).obj ((Scheme.Modules.pullback g').obj F))) ∧
    letI : Algebra A B := φ.toAlgebra
    letI := sectionsModule f F ⊤
    letI := sectionsModule f' ((Scheme.Modules.pullback g').obj F) (g' ⁻¹ᵁ ⊤)
    letI := baseSectionsModule g' F φ f' (g' ⁻¹ᵁ ⊤)
    letI := isScalarTowerBaseSections g' F φ f' (g' ⁻¹ᵁ ⊤)
    IsBaseChange B (pullbackSectionsBaseₗ g' F φ f f'
      (fun W ↦ baseRingHom_comp_app _ f f' g' hsq' W) ⊤) := by
  classical
  obtain ⟨I, hI, hlo, U, hU, hUaff, haff⟩ := exists_finiteAffineCover_of_isProper f
  let L := alternatingCechModuleComplex f U F
  have : ∀ n, Module.Flat A (L.X n) := alternatingCechModuleComplex_flat f U F hUaff hflat
  have hN : ∀ m, Fintype.card I < m → Subsingleton (L.X m) := fun m hm ↦
    subsingleton_alternatingSubmodule f U F hm.le
  have hex : ∀ n, L.ExactAt (n + 1) := fun n ↦ by
    refine (exactAt_alternatingCechModuleComplex_iff hU F n).2 ?_
    refine IsZero.of_iso ?_ (homologyBaseAlternatingCechComplexIso f U hU F haff (n + 1))
    exact @ModuleCat.isZero_of_subsingleton _ _ _ (hvan (n + 1) (Nat.succ_pos n))
  obtain ⟨hBex, hBrow⟩ := baseChange_exact_of_exactAt L (Fintype.card I) hN hex φ
  refine ⟨fun i hi ↦ ?_, isBaseChange_pullbackSections_of_exact f F hU hUaff φ hsq' hBrow⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by lia⟩
  exact subsingleton_rightDerived_pullback_of_exactAt f F hU hUaff φ hsq' n (hBex n)

end Main

end DCAG.AlgebraicGeometry.ProperFlatGlobalSections

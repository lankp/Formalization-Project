/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/QuasiIsoToDerivedCechCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.ExtendedHomologyDelta
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.MappingConePlusDelta
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.CechDerived.CechIsTheDerivedFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CohomologyOfSheaves.CechDerivedEffaceability.EffaceabilityInput
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.SitesAndSheaves.CechComplex
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian
public import Preliminaries.DerivedCategories.Resolution.NatHorseshoe
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The functorial quasi-isomorphism of Stacks 01EN

Let `(X, O)` be a ringed space and `𝒰` an open covering of an open `U ⊆ X`.  For a presheaf of
`O`-modules `F` and an injective resolution `F ⟶ J•`, the Čech bicomplex of `J•` has `(q, p)`
term the Čech `p`-cochains of `J^q`, and its total complex receives two augmentations:

* `α : Ȟ⁰(𝒰, J•) ⟶ Tot(Č•(𝒰, J•))`, the inclusion of degree-zero Čech cohomology into the
  degree-zero Čech cochains of each `J^q`, landing in the `(q, 0)` corner;
* `β : Č•(𝒰, F) ⟶ Tot(Č•(𝒰, J•))`, the Čech complex of the augmentation `F ⟶ J^0`, landing in
  the `(0, p)` corner.

Both are quasi-isomorphisms, each by [Stacks, Tag 0133] applied in one of the two directions of
the bicomplex.  For `α` the columns are the Čech complexes of the injective presheaves `J^q`,
whose higher Čech cohomology vanishes; for `β` the rows are the Čech cochains of the resolution
in a fixed degree, and the Čech cochain functors are exact, so each row resolves the
corresponding Čech cochains of `F`.

Consequently `Q(β) ≫ Q(α)⁻¹` is an isomorphism in the derived category, which composed with
`injectiveResolutionToRightDerived` lands in the total right derived functor `RȞ⁰(𝒰, F)`.
Both augmentations and that last comparison are natural in the resolution, so the composite is
natural in `F` and independent of the resolution chosen for each `F`; that is the functorial
quasi-isomorphism the source asserts.

## Main definitions

* `resolutionMap`: the comparison of two injective resolutions descending a morphism.

## Main results

* `isIso_kernelLift_of_quasiIso_single`: a quasi-isomorphism out of a complex concentrated in
  degree `0` identifies its object with the kernel of the first differential.
* `resolutionDerivedIso_naturality`, `derivedPlusResolutionIso_naturality` and
  `resolutionDerivedComparison_naturality`: the comparison of an object with its injective
  resolution, and the resulting comparison of the total right derived functor with the
  `Φ`-image of the resolution, are natural in the resolution. Stated for an arbitrary additive
  functor between abelian categories with enough injectives in the source.

## Implementation notes

The Čech complex is extended by zero from `ℕ` to `ℤ`, and the resolution is bounded below, so
the Čech bicomplex is supported in a quadrant and its antidiagonals are finite; this is what
makes the total complex exist (`hasTotal_cechBicomplex`) and what discharges two of the four
hypotheses of [Stacks, Tag 0133] outright.

For `β` the bicomplex has to be read in the other order, which is `HomologicalComplex₂.flip`
followed by `HomologicalComplex₂.totalFlipIso`.  The sign that flipping a total complex
introduces is `(-1)^{0 · p}` on the summand `β` lands in, hence trivial, so the prescribed
component formula holds with no sign (`cechBeta_f`).

Exactness of the rows and the kernel clause for `β` are transported between the extended and
the unextended Čech indexing along `cechEvalIso`, the identification of the Čech complex in a
degree in the range of the embedding with the Čech cochain functor of Stacks 01EJ.

`injectiveResolutionToRightDerived` and
`DCAG.Cohomology.HigherDirectImagePresheaf.resolutionDerivedComparison` are the same
composite written with two different spellings of the comparison of `F` with its resolution:
the first uses `DerivedCategory.Q` of the augmentation, the second builds the comparison in the
homotopy category.  `resolutionDerivedIso_hom_comp` identifies them, which is how iso-ness of
the first is obtained — the alternative, invoking the invertibility of the unit of the total
right derived functor directly, meets a spelling mismatch, Mathlib's instance being stated for
complexes presented through `CategoryTheory.InjectiveObject.ι`.

The naturality of `resolutionDerivedIso` is the mathematical content of the last square: its
three factors are two components of natural isomorphisms and the localization of the
augmentation, so it reduces to two naturality statements and
`DCAG.Cohomology.HigherDirectImagePresheaf.resolutionSingleHom_naturality`. Nothing here
needs the homotopy between two descents of a morphism to chosen resolutions:
`CategoryTheory.InjectiveResolution.desc_commutes` is an equality of morphisms of complexes.

The two augmentation naturality squares are proved componentwise and in term mode.  Their component
equations mix the two spellings `((cechBicomplex O 𝒰 K).X q).X p` and
`((cechComplexIntFunctor O 𝒰).obj (K.X q)).X p` — the prescribed component formulas of Stacks
01EN are stated across exactly that boundary — so `rw` and `simp only [Category.assoc]` cannot
reassociate inside them, and each step is an explicit `congrArg`, `Category.assoc` or
`Eq.trans`, which check up to full definitional equality.

## References

* [Stacks Project, Tag 01EN](https://stacks.math.columbia.edu/tag/01EN)
* [Stacks Project, Tag 0133](https://stacks.math.columbia.edu/tag/0133)
* [Stacks Project, Tag 01EJ](https://stacks.math.columbia.edu/tag/01EJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

open DCAG.Cohomology.HigherDirectImagePresheaf

universe u

namespace DCAG.Cohomology.CechTotalComparison

attribute [local instance] HasDerivedCategory.standard

variable {X : Type u} [TopologicalSpace X]
  (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
/-! ### The hypotheses of Stacks 0133 for the column augmentation -/

/-- **A monomorphism whose short complex is exact is a kernel of the next map.** The comparison
with the kernel is a monomorphism because the given map is, and an epimorphism because the
short complex is exact; an abelian category is balanced. -/
theorem isIso_kernelLift_of_mono_of_exact {B : Type*} [Category* B] [Abelian B]
    {T A A' : B} (f : T ⟶ A) (g : A ⟶ A') (hf : f ≫ g = 0) [Mono f]
    (hex : (ShortComplex.mk f g hf).Exact) :
    IsIso (kernel.lift g f hf) :=
  have : Mono (kernel.lift g f hf) := mono_of_mono_fac (kernel.lift_ι g f hf)
  have : Epi (kernel.lift g f hf) :=
    (ShortComplex.mk f g hf).exact_iff_epi_kernel_lift.1 hex
  isIso_of_mono_of_epi _

/-! ### Generic homological-algebra inputs -/

/-- **A quasi-isomorphism out of a complex concentrated in degree `0` identifies its object
with the kernel of the first differential.** If `ψ : F[0] ⟶ K` is a quasi-isomorphism and `K`
vanishes in degree `-1`, then degree-zero cohomology of `K` is both `F` and the kernel of
`d⁰`, and the two identifications agree. -/
lemma isIso_kernelLift_of_quasiIso_single {B : Type*} [Category* B] [Abelian B] {F : B}
    {K : CochainComplex B ℤ} (hK : IsZero (K.X (-1)))
    (ψ : (HomologicalComplex.single B (up ℤ) 0).obj F ⟶ K) [QuasiIso ψ] (ξ : F ⟶ K.X 0)
    (hξ : (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom ≫ ξ = ψ.f 0)
    (hz : ξ ≫ K.d 0 1 = 0) :
    IsIso (kernel.lift (K.d 0 1) ξ hz) := by
  have hS : IsIso (((HomologicalComplex.single B (up ℤ) 0).obj F).iCycles 0) :=
    ((HomologicalComplex.single B (up ℤ) 0).obj F).isIso_iCycles 0 1 (by simp)
      (HomologicalComplex.single_obj_d _ _ _ _ _)
  have hSπ : IsIso (((HomologicalComplex.single B (up ℤ) 0).obj F).homologyπ 0) :=
    ((HomologicalComplex.single B (up ℤ) 0).obj F).isIso_homologyπ (-1) 0 (by simp)
      (HomologicalComplex.single_obj_d _ _ _ _ _)
  have hKπ : IsIso (K.homologyπ 0) :=
    K.isIso_homologyπ (-1) 0 (by simp) (hK.eq_of_src _ _)
  have hψ : IsIso (HomologicalComplex.homologyMap ψ 0) :=
    (quasiIsoAt_iff_isIso_homologyMap ψ 0).1 inferInstance
  have hcyc : IsIso (HomologicalComplex.cyclesMap ψ 0) := by
    have hnat := HomologicalComplex.homologyπ_naturality ψ 0
    have : IsIso (HomologicalComplex.cyclesMap ψ 0 ≫ K.homologyπ 0) := by
      rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_right _ (K.homologyπ 0)
  let hker := K.cyclesIsKernel 0 1 (by simp)
  let e : K.cycles 0 ≅ kernel (K.d 0 1) :=
    IsLimit.conePointUniqueUpToIso hker (limit.isLimit _)
  have he : e.hom ≫ kernel.ι (K.d 0 1) = K.iCycles 0 :=
    IsLimit.conePointUniqueUpToIso_hom_comp hker (limit.isLimit _) WalkingParallelPair.zero
  have heq : HomologicalComplex.cyclesMap ψ 0 ≫ e.hom =
      ((HomologicalComplex.single B (up ℤ) 0).obj F).iCycles 0 ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom ≫
          kernel.lift (K.d 0 1) ξ hz := by
    apply (cancel_mono (kernel.ι (K.d 0 1))).mp
    simp only [Category.assoc, he, kernel.lift_ι, HomologicalComplex.cyclesMap_i]
    rw [hξ]
  have h₁ : IsIso (((HomologicalComplex.single B (up ℤ) 0).obj F).iCycles 0 ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom ≫
        kernel.lift (K.d 0 1) ξ hz) := by
    rw [← heq]; infer_instance
  have h₂ : IsIso ((HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom ≫
      kernel.lift (K.d 0 1) ξ hz) :=
    IsIso.of_isIso_comp_left (((HomologicalComplex.single B (up ℤ) 0).obj F).iCycles 0) _
  exact IsIso.of_isIso_comp_left (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom _

/-! ### The augmentation by the Čech complex of the resolved presheaf -/

/-- **Extension by zero is, in a degree in the range of the embedding, the original term**,
naturally in the complex. -/
lemma extendXIso_naturality {B : Type*} [Category* B] [Abelian B] {K L : CochainComplex B ℕ}
    (φ : K ⟶ L) {i : ℕ} {i' : ℤ} (h : embeddingUpNat.f i = i') :
    (HomologicalComplex.extendMap φ embeddingUpNat).f i' ≫
        (L.extendXIso embeddingUpNat h).hom =
      (K.extendXIso embeddingUpNat h).hom ≫ φ.f i := by
  rw [HomologicalComplex.extendMap_f φ embeddingUpNat h]
  simp

/-! ### The two augmentations into the total Čech complex -/

/-! #### Both augmentations are natural in the resolution -/

/-! ### The two augmentations at an injective resolution -/

/-- The augmentation `F ⟶ J⁰` of an injective resolution, read in integer degrees. This is the
morphism whose Čech cochains make up `β`. -/
def resolutionAug {B : Type*} [Category* B] [Abelian B] {F : B} (J : InjectiveResolution F) :
    F ⟶ J.cochainComplex.X 0 :=
  (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).inv ≫ J.ι'.f 0

/-- The augmentation of a resolution is killed by the first differential. -/
lemma resolutionAug_comp_d {B : Type*} [Category* B] [Abelian B] {F : B}
    (J : InjectiveResolution F) : resolutionAug J ≫ J.cochainComplex.d 0 1 = 0 := by
  have hd : ((CochainComplex.singleFunctor B 0).obj F).d 0 1 = 0 :=
    HomologicalComplex.single_obj_d (up ℤ) 0 F 0 1
  dsimp only [resolutionAug]
  rw [Category.assoc, J.ι'.comm 0 1, hd, zero_comp, comp_zero]

/-- **The augmentation of an injective resolution is a kernel of the first differential.** -/
lemma isIso_kernelLift_resolutionAug {B : Type*} [Category* B] [Abelian B] {F : B}
    (J : InjectiveResolution F) :
    IsIso (kernel.lift (J.cochainComplex.d 0 1) (resolutionAug J) (resolutionAug_comp_d J)) :=
  isIso_kernelLift_of_quasiIso_single
    (CochainComplex.isZero_of_isStrictlyGE J.cochainComplex 0 (-1) (by omega)) J.ι'
    (resolutionAug J) (by simp [resolutionAug]) (resolutionAug_comp_d J)

/-! ### Naturality of the comparison with the total right derived functor

The remaining input for the *moreover* clause of Stacks 01EN is that the comparison of the
Čech `Ȟ⁰` of an injective resolution with the total right derived functor is compatible with a
morphism of resolutions.  Via `injectiveResolutionToRightDerived_eq` that is naturality of
`DCAG.Cohomology.HigherDirectImagePresheaf.resolutionDerivedComparison`, which is proved
here for an arbitrary additive functor.
-/

/-- Applying a functor to an equation `a ≫ b = c ≫ d` gives an equation of the same shape. -/
private theorem map_comp_eq_map_comp {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {W Y Z T : C} {a : W ⟶ Y} {b : Y ⟶ T} {c : W ⟶ Z} {d : Z ⟶ T} (h : a ≫ b = c ≫ d) :
    G.map a ≫ G.map b = G.map c ≫ G.map d := by
  rw [← G.map_comp, ← G.map_comp, h]

/-- An isomorphism-conjugated square: from `a ≫ b = c ≫ d` with `a` and `d` invertible. -/
lemma comp_iso_inv_eq {C : Type*} [Category* C] {W Y Z T : C} (a : W ≅ Y) (b : Y ⟶ T)
    (c : W ⟶ Z) (d : Z ≅ T) (h : a.hom ≫ b = c ≫ d.hom) : b ≫ d.inv = a.inv ≫ c := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h]

/-- The same with invertibility given by instances rather than by isomorphisms. -/
lemma comp_inv_eq_inv_comp {C : Type*} [Category* C] {W Y Z T : C} (a : W ⟶ Y) (b : Y ⟶ T)
    (c : W ⟶ Z) (d : Z ⟶ T) [IsIso a] [IsIso d] (h : a ≫ b = c ≫ d) :
    b ≫ inv d = inv a ≫ c := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, h]

/-- **The comparison of an object with its injective resolution in `D⁺` is natural.** Its three
factors are two components of natural isomorphisms and the localization of the augmentation, so
the square is two naturality statements together with the naturality of the augmentation
(`DCAG.Cohomology.HigherDirectImagePresheaf.resolutionSingleHom_naturality`). -/
lemma resolutionDerivedIso_naturality {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] {M N : A} (f : M ⟶ N) (I : InjectiveResolution M)
    (J : InjectiveResolution N) (ψ : I.cocomplex ⟶ J.cocomplex)
    (hψ : (CochainComplex.single₀ A).map f ≫ J.ι = I.ι ≫ ψ) :
    (resolutionDerivedIso I).hom ≫ DerivedCategory.Plus.Qh.map
        ((HomotopyCategory.Plus.quotient A).map
          (⟨HomologicalComplex.extendMap ψ embeddingUpNat⟩ :
            resolutionCochainPlus I ⟶ resolutionCochainPlus J)) =
      (DerivedCategory.Plus.singleFunctor A 0).map f ≫ (resolutionDerivedIso J).hom := by
  have hnat : resolutionSinglePlusHom I ≫
      (⟨HomologicalComplex.extendMap ψ embeddingUpNat⟩ :
        resolutionCochainPlus I ⟶ resolutionCochainPlus J) =
      (singleCochainPlusFunctor (A := A)).map f ≫ resolutionSinglePlusHom J :=
    ObjectProperty.hom_ext _ (resolutionSingleHom_naturality I J f ψ hψ).symm
  have hC : DerivedCategory.Plus.Qh.map
        ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I)) ≫
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient A).map
        (⟨HomologicalComplex.extendMap ψ embeddingUpNat⟩ :
          resolutionCochainPlus I ⟶ resolutionCochainPlus J)) =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient A).map
          ((singleCochainPlusFunctor (A := A)).map f)) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom J)) :=
    map_comp_eq_map_comp (HomotopyCategory.Plus.quotient A ⋙ DerivedCategory.Plus.Qh) hnat
  have hB : DerivedCategory.Plus.Qh.map
        ((singlePlusToCochainQuotientIso (A := A)).hom.app M) ≫
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient A).map
        ((singleCochainPlusFunctor (A := A)).map f)) =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor A 0).map f) ≫
        DerivedCategory.Plus.Qh.map
          ((singlePlusToCochainQuotientIso (A := A)).hom.app N) :=
    map_comp_eq_map_comp DerivedCategory.Plus.Qh
      ((singlePlusToCochainQuotientIso (A := A)).hom.naturality f).symm
  have hA : (Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.app M ≫
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor A 0).map f) =
      (DerivedCategory.Plus.singleFunctor A 0).map f ≫
        (Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.app N :=
    ((Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.naturality f).symm
  rw [resolutionDerivedIso_hom_eq', resolutionDerivedIso_hom_eq']
  simp only [Category.assoc]
  rw [hC, reassoc_of% hB, reassoc_of% hA]

/-- **The inverse of the unit of the total right derived functor is natural** wherever the unit
is invertible. -/
lemma inv_unit_naturality {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (Φ : A ⥤ B) [Φ.Additive] [EnoughInjectives A]
    {Y Z : HomotopyCategory.Plus A} (g : Y ⟶ Z)
    [IsIso (Φ.rightDerivedFunctorPlusUnith.app Y)]
    [IsIso (Φ.rightDerivedFunctorPlusUnith.app Z)] :
    inv (Φ.rightDerivedFunctorPlusUnith.app Y) ≫
        (Φ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map g =
      Φ.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map g) ≫
        inv (Φ.rightDerivedFunctorPlusUnith.app Z) := by
  rw [← cancel_mono (Φ.rightDerivedFunctorPlusUnith.app Z), Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, Φ.rightDerivedFunctorPlusUnith.naturality g,
    IsIso.inv_hom_id_assoc]
  rfl

/-- **The derived-category comparison of `RΦ` at a resolution is natural**, in `D⁺`. -/
lemma derivedPlusResolutionIso_naturality {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (Φ : A ⥤ B) [Φ.Additive]
    [EnoughInjectives A] {M N : A} (f : M ⟶ N) (I : InjectiveResolution M)
    (J : InjectiveResolution N) (ψ : I.cocomplex ⟶ J.cocomplex)
    (hψ : (CochainComplex.single₀ A).map f ≫ J.ι = I.ι ≫ ψ) :
    (derivedPlusResolutionIso Φ I).hom ≫
        (Φ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map
          ((HomotopyCategory.Plus.quotient A).map
            (⟨HomologicalComplex.extendMap ψ embeddingUpNat⟩ :
              resolutionCochainPlus I ⟶ resolutionCochainPlus J)) =
      Φ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map f) ≫
        (derivedPlusResolutionIso Φ J).hom := by
  have hdI : (derivedPlusResolutionIso Φ I).hom =
      Φ.rightDerivedFunctorPlus.map (resolutionDerivedIso I).hom ≫
        inv (Φ.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I))) := rfl
  have hdJ : (derivedPlusResolutionIso Φ J).hom =
      Φ.rightDerivedFunctorPlus.map (resolutionDerivedIso J).hom ≫
        inv (Φ.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus J))) := rfl
  rw [hdI, hdJ, Category.assoc, inv_unit_naturality, ← Category.assoc, ← Functor.map_comp,
    resolutionDerivedIso_naturality f I J ψ hψ, Functor.map_comp, Category.assoc]

/-- **`resolutionDerivedComparison` is natural in the resolution**, read in the full derived
category. -/
lemma resolutionDerivedComparison_naturality {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (Φ : A ⥤ B)
    [Φ.Additive] [EnoughInjectives A] {M N : A} (f : M ⟶ N) (I : InjectiveResolution M)
    (J : InjectiveResolution N) (ψ : I.cocomplex ⟶ J.cocomplex)
    (hψ : (CochainComplex.single₀ A).map f ≫ J.ι = I.ι ≫ ψ) :
    (resolutionDerivedComparison Φ I).hom ≫ DerivedCategory.Q.map
        ((Φ.mapHomologicalComplex (up ℤ)).map
          (HomologicalComplex.extendMap ψ embeddingUpNat)) =
      DerivedCategory.Plus.ι.map
          (Φ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map f)) ≫
        (resolutionDerivedComparison Φ J).hom := by
  have hq : ((DerivedCategory.quotientCompQhIso B).app
          ((Φ.mapHomologicalComplex (up ℤ)).obj
            (HomologicalComplex.extend I.cocomplex embeddingUpNat))).hom ≫
        DerivedCategory.Q.map ((Φ.mapHomologicalComplex (up ℤ)).map
          (HomologicalComplex.extendMap ψ embeddingUpNat)) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient B (up ℤ)).map
          ((Φ.mapHomologicalComplex (up ℤ)).map
            (HomologicalComplex.extendMap ψ embeddingUpNat))) ≫
        ((DerivedCategory.quotientCompQhIso B).app
          ((Φ.mapHomologicalComplex (up ℤ)).obj
            (HomologicalComplex.extend J.cocomplex embeddingUpNat))).hom :=
    ((DerivedCategory.quotientCompQhIso B).hom.naturality
      ((Φ.mapHomologicalComplex (up ℤ)).map
        (HomologicalComplex.extendMap ψ embeddingUpNat))).symm
  have hbridge : DerivedCategory.Qh.map ((HomotopyCategory.quotient B (up ℤ)).map
        ((Φ.mapHomologicalComplex (up ℤ)).map
          (HomologicalComplex.extendMap ψ embeddingUpNat))) =
      DerivedCategory.Plus.ι.map
        ((Φ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map
          ((HomotopyCategory.Plus.quotient A).map
            (⟨HomologicalComplex.extendMap ψ embeddingUpNat⟩ :
              resolutionCochainPlus I ⟶ resolutionCochainPlus J))) := rfl
  have key : DerivedCategory.Plus.ι.map (derivedPlusResolutionIso Φ I).hom ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient B (up ℤ)).map
        ((Φ.mapHomologicalComplex (up ℤ)).map
          (HomologicalComplex.extendMap ψ embeddingUpNat))) =
      DerivedCategory.Plus.ι.map
          (Φ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map f)) ≫
        DerivedCategory.Plus.ι.map (derivedPlusResolutionIso Φ J).hom :=
    (congrArg
        (fun m => DerivedCategory.Plus.ι.map (derivedPlusResolutionIso Φ I).hom ≫ m)
        hbridge).trans
      (map_comp_eq_map_comp DerivedCategory.Plus.ι
        (derivedPlusResolutionIso_naturality Φ f I J ψ hψ))
  rw [resolutionDerivedComparison_hom, resolutionDerivedComparison_hom]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg
    (fun m => DerivedCategory.Plus.ι.map (derivedPlusResolutionIso Φ I).hom ≫ m) hq).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ ((DerivedCategory.quotientCompQhIso B).app
    ((Φ.mapHomologicalComplex (up ℤ)).obj
      (HomologicalComplex.extend J.cocomplex embeddingUpNat))).hom) key).trans ?_
  exact Category.assoc _ _ _

/-- The comparison of two injective resolutions induced by a morphism of objects. -/
noncomputable def resolutionMap {A : Type*} [Category* A] [Abelian A] {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    I.cochainComplex ⟶ J.cochainComplex :=
  HomologicalComplex.extendMap (InjectiveResolution.desc f J I) embeddingUpNat

/-- **The augmentations of two injective resolutions are compatible with `resolutionMap`.** The
descent of a morphism commutes with the augmentations on the nose, not merely up to homotopy. -/
@[sga "2 VIII 1.4" "special case"]
lemma ι'_comp_resolutionMap {A : Type*} [Category* A] [Abelian A] {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    (HomologicalComplex.single A (up ℤ) 0).map f ≫ J.ι' = I.ι' ≫ resolutionMap f I J :=
  resolutionSingleHom_naturality I J f (InjectiveResolution.desc f J I)
    (InjectiveResolution.desc_commutes f J I).symm

/-- **`resolutionAug` is natural**: in degree zero the square of `ι'_comp_resolutionMap`
descends to the augmentations themselves. -/
lemma resolutionAug_naturality {A : Type*} [Category* A] [Abelian A] {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    resolutionAug I ≫ (resolutionMap f I J).f 0 = f ≫ resolutionAug J := by
  have h := HomologicalComplex.congr_hom (ι'_comp_resolutionMap f I J) 0
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    Category.assoc] at h
  dsimp only [resolutionAug]
  rw [← cancel_epi (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact h.symm

end DCAG.Cohomology.CechTotalComparison

end

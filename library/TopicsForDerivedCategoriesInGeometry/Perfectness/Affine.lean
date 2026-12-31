/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineArtinian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.MorphismProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardUpperBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategoryOverField
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardShift
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.Duality.CompactGeneration.HomologyDirectSums
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.FieldObjectDivision
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# GL26 Lemmas 3.1 and 3.3 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §3
(`sec:perfectness`), for a representative `i : Spec k ⟶ X` of a point of a quasi-separated algebraic
space `X` (`AlgebraicSpace.Representative`).

## Main results

* `DCAG.Perfectness.dbqc_push_representative`: Lemma 3.1 (`lem:23`): let `X` be a
  quasi-separated algebraic space and `i : Spec k ⟶ X` a representative of a point of `X`; then
  `Ri_*E ∈ D^b_qc(X)` for every `E ∈ D^b_qc(Spec k)`. The case `E = 𝒪_{Spec k}` is
  `dbqc_push_representative_structureDerived`.
* `DCAG.Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push`: Lemma 3.3
  (`lem:34`): let `X` be a quasi-separated algebraic space and `i : Spec k ⟶ X` a representative
  of a point of `X`; if `E ∈ D_qc(X)` and `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`, then `Li^*E ∈
  D^b_qc(Spec k)`.

## Implementation notes

### Formal statements

* The field `k` of a representative is one whose spectrum lies in the site (AxiomMath's model of
  `|X|`, see
  `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Notions.lean`).

The proofs use AxiomMath's
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`,
`AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom`,
`AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`, and
`AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom`,
`AlgebraicGeometry.Space.isGE_obj_of_isRightDerivedFunctor_modulePushforward`.

## References

* [GL26] Lemmas 3.1, 3.2 and 3.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DL, 08D5, 08FA, 08FB, 08IN, 09TF.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

open DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Bounded objects -/

section Bounded

variable {X : AlgebraicSpaces B S hS}

/-- The truncation `τ^{≤ n}E` of `E ∈ D_qc(X)` lies in `D_qc(X)`. -/
theorem dqc_truncLE {E : D B S hS X} (hE : Dqc X E) (n : ℤ) :
    Dqc X ((DerivedCategory.TStructure.t.truncLE n).obj E) := fun i ↦
  DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj
    (SheafOfModules.isQuasicoherentOnSite _) E hE n i

/-- The truncation `τ^{≥ n}E` of `E ∈ D_qc(X)` lies in `D_qc(X)`. -/
theorem dqc_truncGE {E : D B S hS X} (hE : Dqc X E) (n : ℤ) :
    Dqc X ((DerivedCategory.TStructure.t.truncGE n).obj E) := fun i ↦
  DCAG.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj
    (SheafOfModules.isQuasicoherentOnSite _) E hE n i

end Bounded

/-! ### The derived direct image along an affine morphism -/

section Affine

variable {X Y : AlgebraicSpaces B S hS}

/-- `A ∈ D^{≤ b}` gives `A[1] ∈ D^{≤ b}`. -/
theorem isLE_shift_one {Z : AlgebraicSpaces B S hS} (A : D B S hS Z) (b : ℤ) (h : A.IsLE b) :
    (A⟦(1 : ℤ)⟧).IsLE b := by
  have : (A⟦(1 : ℤ)⟧).IsLE (b - 1) := DerivedCategory.TStructure.t.isLE_shift A b 1 (b - 1)
  exact DerivedCategory.TStructure.t.isLE_of_le _ (b - 1) b

/-- `A ∈ D^{≥ a}` gives `A[-1] ∈ D^{≥ a}`. -/
theorem isGE_shift_neg_one {Z : AlgebraicSpaces B S hS} (A : D B S hS Z) (a : ℤ)
    (h : A.IsGE a) : (A⟦(-1 : ℤ)⟧).IsGE a := by
  have : (A⟦(-1 : ℤ)⟧).IsGE (a + 1) := DerivedCategory.TStructure.t.isGE_shift A a (-1) (a + 1)
  exact DerivedCategory.TStructure.t.isGE_of_ge _ a (a + 1)

/-- An object of `D^{≤ b} ∩ D^{≥ b + 1}` is zero. -/
theorem isZero_of_isLE_of_isGE {Z : AlgebraicSpaces B S hS} (A : D B S hS Z) (b : ℤ)
    (h₁ : A.IsLE b) (h₂ : A.IsGE (b + 1)) : IsZero A :=
  DerivedCategory.TStructure.t.isZero A b (b + 1)

/-- **`Rf_*` reflects upper bounds on `D_qc` for `f` affine**: if `F ∈ D_qc(X)` and
`Rf_*F ∈ D^{≤ b}` then `F ∈ D^{≤ b}`. -/
theorem isLE_of_isLE_push (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {F : D B S hS X} (hF : Dqc X F) (b : ℤ)
    (h : ((push f).obj F).IsLE b) : F.IsLE b := by
  set F₁ := (DerivedCategory.TStructure.t.truncLE b).obj F
  set F₃ := (DerivedCategory.TStructure.t.truncGE (b + 1)).obj F
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished b (b + 1) rfl F
  have hT' := rot_of_distTriang _ ((push f).map_distinguished _ hT)
  have h₁ : ((push f).obj F₁).IsLE b :=
    isLE_push_of_isAffineHom f hf (dqc_truncLE hF b) b inferInstance
  have hle : ((push f).obj F₃).IsLE b :=
    DerivedCategory.TStructure.t.isLE₂ _ hT' b h (isLE_shift_one _ b h₁)
  have hz : IsZero ((push f).obj F₃) :=
    isZero_of_isLE_of_isGE _ b hle (isGE_push f F₃ (b + 1) inferInstance)
  exact (DerivedCategory.TStructure.t.isLE_iff_isZero_truncGE_obj b (b + 1) rfl F).2
    (AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom B S hS f hf F₃
      (dqc_truncGE hF (b + 1)) hz)

/-- Step of `isGE_of_isGE_push`: if `Rf_*F ∈ D^{≥ c + 1}` then `Rf_*τ^{≤ c}F ∈ D^{≥ c + 1}`
(the triangle `(Rf_*τ^{≥ c+1}F)[-1] → Rf_*τ^{≤ c}F → Rf_*F →`). -/
theorem isGE_push_truncLE (f : X ⟶ Y) {F : D B S hS X}
    (c : ℤ) (h : ((push f).obj F).IsGE (c + 1)) :
    ((push f).obj ((DerivedCategory.TStructure.t.truncLE c).obj F)).IsGE (c + 1) := by
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished c (c + 1) rfl F
  have hT' := inv_rot_of_distTriang _ ((push f).map_distinguished _ hT)
  have h₃ : ((push f).obj ((DerivedCategory.TStructure.t.truncGE (c + 1)).obj F)).IsGE (c + 1) :=
    isGE_push f _ (c + 1) inferInstance
  exact DerivedCategory.TStructure.t.isGE₂ _ hT' (c + 1) (isGE_shift_neg_one _ (c + 1) h₃) h

/-- Step of `isGE_of_isGE_push`: if `Rf_*τ^{≤ c}F ∈ D^{≥ c + 1}` then `τ^{≤ c}F = 0`, so
`F ∈ D^{≥ c + 1}`. -/
theorem isGE_succ_of_truncLE (f : X ⟶ Y) (hf : Space.IsAffineHom B S hS f.hom)
    {F : D B S hS X} (hF : Dqc X F) (c : ℤ)
    (hge : ((push f).obj ((DerivedCategory.TStructure.t.truncLE c).obj F)).IsGE (c + 1)) :
    F.IsGE (c + 1) := by
  have hle : ((push f).obj ((DerivedCategory.TStructure.t.truncLE c).obj F)).IsLE c :=
    isLE_push_of_isAffineHom f hf (dqc_truncLE hF c) c inferInstance
  have hz0 := isZero_of_isLE_of_isGE _ c hle hge
  have hz : IsZero ((DerivedCategory.TStructure.t.truncLE c).obj F) :=
    AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom B S hS f hf _
      (dqc_truncLE hF c) hz0
  exact (DerivedCategory.TStructure.t.isGE_iff_isZero_truncLE_obj c (c + 1) rfl F).2 hz

/-- **`Rf_*` reflects lower bounds on `D_qc` for `f` affine**: if `F ∈ D_qc(X)` and
`Rf_*F ∈ D^{≥ a}` then `F ∈ D^{≥ a}`. -/
theorem isGE_of_isGE_push (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {F : D B S hS X} (hF : Dqc X F) (a : ℤ)
    (h : ((push f).obj F).IsGE a) : F.IsGE a := by
  have e : a - 1 + 1 = a := by lia
  rw [← e] at h ⊢
  exact isGE_succ_of_truncLE f hf hF (a - 1) (isGE_push_truncLE f (a - 1) h)

/-- **`Rf_*` reflects `D^b_qc` for `f` affine**: if `F ∈ D_qc(X)` and `Rf_*F ∈ D^b_qc(Y)` then
`F ∈ D^b_qc(X)`. -/
theorem dbqc_of_dbqc_push (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {F : D B S hS X} (hF : Dqc X F)
    (h : Dbqc Y ((push f).obj F)) : Dbqc X F := by
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (dbqc_iff _).1 h
  exact (dbqc_iff F).2 ⟨⟨a, b, isGE_of_isGE_push f hf hF a ha,
    isLE_of_isLE_push f hf hF b hb⟩, hF⟩

end Affine

/-! ### Direct sums of copies of an object -/

section DirectSums

variable {X Y : AlgebraicSpaces B S hS}

attribute [local instance 20000] isGrothendieckAbelian_modules_ringUniverse
attribute [local instance] DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

/-- If `Hⁿ(E) = 0`, then `Hⁿ` vanishes on every direct sum of copies of `E`. -/
theorem isZero_homology_sigma {E : D B S hS X} {n : ℤ}
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E))
    (I : Type u) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj
      (∐ fun _ : I ↦ E)) := by
  have hF : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n) :=
    DCAG.Duality.preservesColimitsOfShape_derivedHomologyFunctor _ n
  obtain ⟨hc⟩ := hF.preservesColimit.preserves (coproductIsCoproduct fun _ : I ↦ E)
  exact (IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun _ ↦ h.eq_of_src _ _)

/-- `D^b_qc(X)` contains the direct sums of copies of each of its objects: cohomology commutes
with direct sums, and direct sums of quasi-coherent modules are quasi-coherent. -/
theorem dbqc_sigma {E : D B S hS X} (hE : Dbqc X E) (I : Type u) : Dbqc X (∐ fun _ : I ↦ E) := by
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS X I
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩ := hE
  exact ⟨⟨⟨a, fun n hn ↦ isZero_homology_sigma (ha n hn) I⟩,
    ⟨b, fun n hn ↦ isZero_homology_sigma (hb n hn) I⟩⟩,
    (QcohDerived B S hS X).prop_colimit (Discrete.functor fun _ : I ↦ E) fun _ ↦ hq⟩

/-- `Rf_*` maps a direct sum of copies of `E ∈ D_qc(X)` into `D^b_qc(Y)` if it does so with `E`,
for `f` affine: `Rf_*` commutes with direct sums on `D_qc(X)` (Stacks 08FB). -/
theorem dbqc_push_sigma (f : X ⟶ Y) (hf : Space.IsAffineHom B S hS f.hom) {E : D B S hS X}
    (hE : Dqc X E) (h : Dbqc Y ((push f).obj E)) (I : Type u) :
    Dbqc Y ((push f).obj (∐ fun _ : I ↦ E)) := by
  have : PreservesColimit (Discrete.functor fun _ : I ↦ E) (push f) :=
    preservesColimit_derivedModulePushforward B S hS f
      (isQuasiCompact_of_isAffineHom_hom f hf) (isQuasiSeparated_of_isAffineHom_hom f hf)
      (fun _ : I ↦ E) fun _ ↦ hE
  exact dbqc_of_iso (PreservesCoproduct.iso (push f) fun _ : I ↦ E).symm (dbqc_sigma h I)

/-- A direct sum of modules placed in degree `n` is the direct sum of the modules placed in degree
`n`. -/
theorem preservesCoproducts_singleFunctor (X : AlgebraicSpaces B S hS) (I : Type u) (n : ℤ) :
    PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n) := by
  have := DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts
    (Space.Modules.{u, u} B S hS X.1 X.2) I
  have : PreservesColimitsOfShape (Discrete I)
      (CochainComplex.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete I)
      (HomologicalComplex.single _ (ComplexShape.up ℤ) n))
  exact preservesColimitsOfShape_of_natIso
    (DerivedCategory.singleFunctorIsoCompQ (Space.Modules.{u, u} B S hS X.1 X.2) n).symm

/-- `Rf_*(𝒪_X^{(I)}[-n]) ∈ D^b_qc(Y)` for `f` affine: `𝒪_X^{(I)}[-n]` is a shift of a direct sum of
copies of `𝒪_X`, and `Rf_*𝒪_X ∈ D^b_qc(Y)`. -/
theorem dbqc_push_single_sigma_structureModule (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) (I : Type u) (n : ℤ) :
    Dbqc Y ((push f).obj ((DerivedCategory.singleFunctor _ n).obj
      (∐ fun _ : I ↦ structureModule X))) := by
  have := preservesCoproducts_singleFunctor X I 0
  have : (Dbqc Y).IsTriangulated :=
    DerivedCategoryB.derivedCategoryBBounded_isTriangulated _ (isWeakSerre_isQuasicoherentOnSite Y)
  let e : (DerivedCategory.singleFunctor _ n).obj (∐ fun _ : I ↦ structureModule X) ≅
      (∐ fun _ : I ↦ structureDerived X)⟦-n⟧ :=
    ((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by lia)).symm.app _ ≪≫
      (shiftFunctor _ (-n)).mapIso
        (PreservesCoproduct.iso (DerivedCategory.singleFunctor _ 0) fun _ : I ↦ structureModule X)
  exact dbqc_of_iso ((push f).mapIso e ≪≫ ((push f).commShiftIso (-n)).app _).symm
    ((Dbqc Y).le_shift (-n) _ (dbqc_push_sigma f hf
      (Space.qcohDerived_singleFunctor_structureModule (X := X.1) (hX := X.2))
      (dbqc_push_structureDerived_of_isAffineHom f hf) I))

end DirectSums

/-! ### Representatives of points are affine -/

section Representatives

variable {X : AlgebraicSpaces B S hS}

end Representatives

/-! ### Direct image along a representative of a point -/

section Lemma31

variable {X : AlgebraicSpaces B S hS}

/-- **Lemma 3.1** (`lem:23`): let `X` be a quasi-separated algebraic space and
`i : Spec k ⟶ X` a representative of a point of `X`.  Then `Ri_*E ∈ D^b_qc(X)` for every
`E ∈ D^b_qc(Spec k)`.

The morphism `i` is affine (Stacks 09TF), so `R^ji_*𝒪_{Spec k} = 0` for `j ≠ 0` and
`Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` (`dbqc_push_structureDerived_of_isAffineHom`).  Every
`E ∈ D^b_qc(Spec k)` is a finite direct sum of shifts of direct sums of copies of `𝒪_{Spec k}`
(`AlgebraicGeometry.Space.exists_iso_biproduct_single_sigma_structureModule_of_isField`), `Ri_*`
maps each summand into `D^b_qc(X)` (`dbqc_push_single_sigma_structureModule`), and `D^b_qc(X)` is
closed under finite direct sums.

Source statement: Let $X$ be a quasi-separated algebraic space. Then $\mathbf{R}i_\ast E\in
D^b_{\operatorname{qc}}(X)$ for all $E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ where
$i\colon \operatorname{Spec}(k) \to X$ represents some $p\in |X|$. -/
@[paper GL26 "lem:23"]
theorem dbqc_push_representative
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X)
    {E : D B S hS x.space} (hE : Dbqc x.space E) : Dbqc X ((push x.hom).obj E) := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (dbqc_iff E).1 hE
  have hk : IsField Γ((BigFppfOver.toScheme B S hS).obj (x.siteObject B S hS X.1), ⊤) :=
    AlgebraicGeometry.isField_sections_of_isoSpecField x.carrier (Iso.refl _)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (x.siteObject B S hS X.1)) :=
    isAffine_toScheme_obj_siteObject B S hS x
  have : (Dbqc X).IsTriangulated :=
    DerivedCategoryB.derivedCategoryBBounded_isTriangulated _ (isWeakSerre_isQuasicoherentOnSite X)
  have : (Dbqc X).IsClosedUnderIsomorphisms := ⟨dbqc_of_iso⟩
  have := instIsTriangulatedPush x.hom
  have hadd : (push x.hom).Additive := Functor.IsTriangulated.instAdditive _
  exact prop_obj_of_forall_prop_obj_single_sigma_structureModule_of_isField
    (x.siteObject B S hS X.1) hk (Dbqc X) (push x.hom) hadd
    (fun I n ↦ dbqc_push_single_sigma_structureModule x.hom (isAffineHom_representative hXqs x)
      I n)
    E hq a b ha hb

end Lemma31

/-! ### Boundedness of a derived fibre from that of a tensor product -/

section Lemma33

variable {X : AlgebraicSpaces B S hS}

/-- The projection formula for a representative: `E ⊗^L Ri_*𝒪_{Spec k} ≅ Ri_*Li^*E` for
`E ∈ D_qc(X)` (Stacks 08IN for the affine, hence quasi-compact and quasi-separated, `i`; the
braiding of `⊗^L`; `𝒪 ⊗^L K ≅ K`). -/
def projectionIso
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X) (E : D B S hS X)
    (hE : Dqc X E) :
    tensorObj E ((push x.hom).obj (structureDerived x.space)) ≅
      (push x.hom).obj ((pull x.hom).obj E) :=
  have hi := isAffineHom_representative hXqs x
  haveI := isIso_smallEtaleProjectionFormulaMap B S hS x.hom
    (isQuasiCompact_of_isAffineHom_hom x.hom hi)
    (isQuasiSeparated_of_isAffineHom_hom x.hom hi) (structureDerived x.space)
      (Space.qcohDerived_singleFunctor_structureModule (X := x.space.1)
      (hX := x.space.2)) E hE
  ((tensorBraiding X).app E).app _ ≪≫
    asIso (smallEtaleProjectionFormulaMap B S hS x.hom (structureDerived x.space) E) ≪≫
    (push x.hom).mapIso (leftUnitIso _)

/-- **Lemma 3.3** (`lem:34`): let `X` be a quasi-separated algebraic space and
`i : Spec k ⟶ X` a representative of a point of `X`.  If `E ∈ D_qc(X)` and
`E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`, then `Li^*E ∈ D^b_qc(Spec k)`.

Source statement: Let $X$ be a quasi-separated algebraic space. Suppose $i\colon
\operatorname{Spec}(k) \to X$ represents some $p\in |X|$. If $E\in D_{\operatorname{qc}}(X)$
satisfies $E\otimes^{\mathbf{L}} \mathbf{R} i_\ast \mathcal{O}_{\operatorname{Spec}(k)} \in
D^b_{\operatorname{qc}}(X)$, then $\mathbf{L}i^\ast E\in
D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$. -/
@[paper GL26 "lem:34"]
theorem dbqc_pull_representative_of_dbqc_tensorObj_push
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X) {E : D B S hS X}
    (hE : Dqc X E) (h : Dbqc X (tensorObj E ((push x.hom).obj (structureDerived x.space)))) :
    Dbqc x.space ((pull x.hom).obj E) :=
  dbqc_of_dbqc_push x.hom (isAffineHom_representative hXqs x)
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS x.hom E hE)
      (dbqc_of_iso (projectionIso hXqs x E hE) h)

end Lemma33

end DCAG.Perfectness

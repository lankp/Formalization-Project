/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/QuasiCoherentDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedDirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointBoundedBelow
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
import Preliminaries.Tags.StacksAttribute

/-!
# Derived pushforward commutes with direct sums

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes. Then
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_S)` commutes with direct sums. The statement is local on `S`. In
degree `q`, the truncations of the summands reduce it to objects in a bounded range of degrees,
because `Rf_*` has finite cohomological dimension on `D_QCoh`.

## Main definitions

* `DCAG.Duality.DerivedPushforward.derivedPullbackOpen`
* `DCAG.Duality.DerivedPushforward.derivedPushforwardPullback`
* `DCAG.Duality.DerivedPushforward.qcqsQuasiCoherentDerivedPushforward`

## Main results

* `DCAG.Duality.DerivedPushforward.isIso_sigmaComparison_of_isQuasicoherent`
*
  `DerivedPushforward.preservesColimitsOfShape_discrete_qcqsQuasiCoherentDerivedPushforward`

## References

* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace

universe u v₁ u₁ v₂ u₂

namespace DCAG.Duality.DerivedPushforward

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance]
  DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

attribute [local instance] AlgebraicGeometry.pullback_preservesFiniteLimits_of_isOpenImmersion

/-! ### Moving invertibility between the components of a morphism of triangles -/

section TriangleHom

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory A]

/-- Let `φ` be a morphism of distinguished triangles whose first objects have no cohomology in
degrees `q` and `q + 1`. If `φ` is an isomorphism on `H^q` of the third objects, then also on `H^q`
of the second. -/
theorem isIso_homologyMap_hom₂_of_isIso_hom₃
    {T T' : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _)
    (φ : T ⟶ T') (q : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor A q).obj T.obj₁))
    (hz' : IsZero ((DerivedCategory.homologyFunctor A (q + 1)).obj T.obj₁))
    (hw : IsZero ((DerivedCategory.homologyFunctor A q).obj T'.obj₁))
    (hw' : IsZero ((DerivedCategory.homologyFunctor A (q + 1)).obj T'.obj₁))
    (h : IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₃)) :
    IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₂) := by
  have e₁ : IsIso ((DerivedCategory.homologyFunctor A q).map T.mor₂) :=
    DerivedCategory.isIso_homologyMap_mor₂ T hT q hz hz'
  have e₂ : IsIso ((DerivedCategory.homologyFunctor A q).map T'.mor₂) :=
    DerivedCategory.isIso_homologyMap_mor₂ T' hT' q hw hw'
  have hsq : (DerivedCategory.homologyFunctor A q).map T.mor₂ ≫
      (DerivedCategory.homologyFunctor A q).map φ.hom₃
      = (DerivedCategory.homologyFunctor A q).map φ.hom₂ ≫
        (DerivedCategory.homologyFunctor A q).map T'.mor₂ := by
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₂]
  have hl : IsIso ((DerivedCategory.homologyFunctor A q).map T.mor₂ ≫
      (DerivedCategory.homologyFunctor A q).map φ.hom₃) := by
    have := h
    infer_instance
  rw [hsq] at hl
  exact IsIso.of_isIso_comp_right _ ((DerivedCategory.homologyFunctor A q).map T'.mor₂)

/-- Let `φ` be a morphism of distinguished triangles whose third objects have no cohomology in
degrees `q` and `q - 1`. If `φ` is an isomorphism on `H^q` of the first objects, then also on `H^q`
of the second. -/
theorem isIso_homologyMap_hom₂_of_isIso_hom₁
    {T T' : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _)
    (φ : T ⟶ T') (q : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor A q).obj T.obj₃))
    (hz' : IsZero ((DerivedCategory.homologyFunctor A (q - 1)).obj T.obj₃))
    (hw : IsZero ((DerivedCategory.homologyFunctor A q).obj T'.obj₃))
    (hw' : IsZero ((DerivedCategory.homologyFunctor A (q - 1)).obj T'.obj₃))
    (h : IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₁)) :
    IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₂) := by
  have e₁ : IsIso ((DerivedCategory.homologyFunctor A q).map T.mor₁) :=
    DerivedCategory.isIso_homologyMap_mor₁ T hT q hz hz'
  have e₂ : IsIso ((DerivedCategory.homologyFunctor A q).map T'.mor₁) :=
    DerivedCategory.isIso_homologyMap_mor₁ T' hT' q hw hw'
  have hsq : (DerivedCategory.homologyFunctor A q).map T.mor₁ ≫
      (DerivedCategory.homologyFunctor A q).map φ.hom₂
      = (DerivedCategory.homologyFunctor A q).map φ.hom₁ ≫
        (DerivedCategory.homologyFunctor A q).map T'.mor₁ := by
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₁]
  have hr : IsIso ((DerivedCategory.homologyFunctor A q).map φ.hom₁ ≫
      (DerivedCategory.homologyFunctor A q).map T'.mor₁) := by
    have := h
    infer_instance
  rw [← hsq] at hr
  exact IsIso.of_isIso_comp_left ((DerivedCategory.homologyFunctor A q).map T.mor₁) _

end TriangleHom

/-! ### Pullback to an open of the target, on the derived category -/

section Pullback

variable {S V : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]

/-- Pullback along an open immersion, on derived categories. -/
abbrev derivedPullbackOpen : DerivedCategory S.Modules ⥤ DerivedCategory V.Modules :=
  (Scheme.Modules.pullback j).mapDerivedCategory

/-- Pullback along an open immersion preserves direct sums. -/
theorem preservesColimitsOfShape_discrete_derivedPullbackOpen (α : Type u) :
    PreservesColimitsOfShape (Discrete α) (derivedPullbackOpen j) := by
  have h₁ : PreservesColimitsOfShape (Discrete α)
      ((Scheme.Modules.pullback j).mapHomologicalComplex (ComplexShape.up ℤ)) := inferInstance
  have h₂ : PreservesColimitsOfShape (Discrete α) (DerivedCategory.Q (C := V.Modules)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts V.Modules α
  have h₃ : PreservesColimitsOfShape (Discrete α)
      ((Scheme.Modules.pullback j).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) := comp_preservesColimitsOfShape _ _
  have h₄ : PreservesColimitsOfShape (Discrete α)
      (DerivedCategory.Q ⋙ (Scheme.Modules.pullback j).mapDerivedCategory) :=
    (preservesColimitsOfShape_iff_of_natIso
      (Scheme.Modules.pullback j).mapDerivedCategoryFactors).2 h₃
  exact CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp
    DerivedCategory.Q (Scheme.Modules.pullback j).mapDerivedCategory α

/-- If `E` has cohomology only in degrees `≥ n`, then so has its pullback along an open immersion.
-/
theorem isGE_derivedPullbackOpen_obj (E : DerivedCategory S.Modules) (n : ℤ) (hE : E.IsGE n) :
    ((derivedPullbackOpen j).obj E).IsGE n := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  have := hE
  exact ((Scheme.Modules.pullback j).map_isZero (E.isZero_of_isGE n i hi)).of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (Scheme.Modules.pullback j) i).app E)

end Pullback

/-! ### Cutting a family of distinguished triangles in a fixed degree -/

section Cut

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory B]
  (Ψ : C ⥤ DerivedCategory B) [Ψ.CommShift ℤ] [Ψ.IsTriangulated]
  {α : Type*} (T : α → Triangle C)
  [HasCoproduct fun k ↦ (T k).obj₁] [HasCoproduct fun k ↦ (T k).obj₂]
  [HasCoproduct fun k ↦ (T k).obj₃]
  [HasCoproduct fun k ↦ Ψ.obj ((T k).obj₁)] [HasCoproduct fun k ↦ Ψ.obj ((T k).obj₂)]
  [HasCoproduct fun k ↦ Ψ.obj ((T k).obj₃)]

/-- Let `T_k` be distinguished triangles such that `⨁ Ψ(T_k)₁` and `Ψ(⨁ (T_k)₁)` have no cohomology
in degrees `q` and `q + 1`. If `⨁ Ψ(-) ⟶ Ψ(⨁ -)` is an isomorphism on `H^q` for the third objects,
then also for the second. -/
theorem isIso_homologyMap_sigmaComparison_of_isIso_obj₃ (hT : ∀ k, T k ∈ distTriang C) (q : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor B q).obj (∐ fun k ↦ Ψ.obj ((T k).obj₁))))
    (hz' : IsZero ((DerivedCategory.homologyFunctor B (q + 1)).obj
      (∐ fun k ↦ Ψ.obj ((T k).obj₁))))
    (hw : IsZero ((DerivedCategory.homologyFunctor B q).obj (Ψ.obj (∐ fun k ↦ (T k).obj₁))))
    (hw' : IsZero ((DerivedCategory.homologyFunctor B (q + 1)).obj
      (Ψ.obj (∐ fun k ↦ (T k).obj₁))))
    (h : IsIso ((DerivedCategory.homologyFunctor B q).map
      (sigmaComparison Ψ fun k ↦ (T k).obj₃))) :
    IsIso ((DerivedCategory.homologyFunctor B q).map
      (sigmaComparison Ψ fun k ↦ (T k).obj₂)) :=
  isIso_homologyMap_hom₂_of_isIso_hom₃
    (coproductMapTriangle_mem_distTriang Ψ T hT)
    (Ψ.map_distinguished _ (coproductTriangle_distinguished T hT))
    (coproductMapTriangleHom Ψ T) q hz hz' hw hw' h

/-- Let `T_k` be distinguished triangles such that `⨁ Ψ(T_k)₃` and `Ψ(⨁ (T_k)₃)` have no cohomology
in degrees `q` and `q - 1`. If `⨁ Ψ(-) ⟶ Ψ(⨁ -)` is an isomorphism on `H^q` for the first objects,
then also for the second. -/
theorem isIso_homologyMap_sigmaComparison_of_isIso_obj₁ (hT : ∀ k, T k ∈ distTriang C) (q : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor B q).obj (∐ fun k ↦ Ψ.obj ((T k).obj₃))))
    (hz' : IsZero ((DerivedCategory.homologyFunctor B (q - 1)).obj
      (∐ fun k ↦ Ψ.obj ((T k).obj₃))))
    (hw : IsZero ((DerivedCategory.homologyFunctor B q).obj (Ψ.obj (∐ fun k ↦ (T k).obj₃))))
    (hw' : IsZero ((DerivedCategory.homologyFunctor B (q - 1)).obj
      (Ψ.obj (∐ fun k ↦ (T k).obj₃))))
    (h : IsIso ((DerivedCategory.homologyFunctor B q).map
      (sigmaComparison Ψ fun k ↦ (T k).obj₁))) :
    IsIso ((DerivedCategory.homologyFunctor B q).map
      (sigmaComparison Ψ fun k ↦ (T k).obj₂)) :=
  isIso_homologyMap_hom₂_of_isIso_hom₁
    (coproductMapTriangle_mem_distTriang Ψ T hT)
    (Ψ.map_distinguished _ (coproductTriangle_distinguished T hT))
    (coproductMapTriangleHom Ψ T) q hz hz' hw hw' h

end Cut

/-! ### The derived direct image followed by pullback to an open of the target -/

section Local

variable {X S : Scheme.{u}} (f : X ⟶ S) {V : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]

/-- The functor `Rf_*` followed by pullback to an open `V` of the target. -/
abbrev derivedPushforwardPullback : DerivedCategory X.Modules ⥤ DerivedCategory V.Modules :=
  DCAG.Duality.derivedPushforward f ⋙ derivedPullbackOpen j

/-- For `V` quasi-compact there is an integer `N` such that, for `E` with quasi-coherent cohomology
in degrees `≤ d`, `(Rf_*E)|_V` has cohomology only in degrees `≤ d + N - 1`. -/
theorem exists_isLE_derivedPushforwardPullback_obj [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.QuasiSeparated f] [CompactSpace V] :
    ∃ N : ℤ, ∀ (E : DerivedCategory X.Modules) (d : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) →
      E.IsLE d → ((derivedPushforwardPullback f j).obj E).IsLE (d + N - 1) :=
  AlgebraicGeometry.isLE_rightDerived_pullback_obj f j
    (DCAG.Duality.derivedPushforward f) (DCAG.Duality.derivedPushforwardUnit f)

/-- If `E` has cohomology only in degrees `≥ n`, then so has `(Rf_*E)|_V`. -/
theorem isGE_derivedPushforwardPullback_obj (E : DerivedCategory X.Modules) (n : ℤ)
    (hE : E.IsGE n) : ((derivedPushforwardPullback f j).obj E).IsGE n := by
  have := hE
  exact isGE_derivedPullbackOpen_obj j _ n
    (DCAG.DerivedFunctor.isGE_totalRightDerived_obj (Scheme.Modules.pushforward f) E n)

end Local

/-! ### Quasi-coherence of a direct sum -/

/-- A direct sum of objects with quasi-coherent cohomology has quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_sigmaObj {X : Scheme.{u}} {α : Type u}
    (E : α → DerivedCategory X.Modules)
    (hqc : ∀ k (i : ℤ), ((DerivedCategory.homologyFunctor X.Modules i).obj (E k)).IsQuasicoherent)
    (i : ℤ) : ((DerivedCategory.homologyFunctor X.Modules i).obj (∐ E)).IsQuasicoherent := by
  have hpres : PreservesColimit (Discrete.functor E)
      (DerivedCategory.homologyFunctor X.Modules i) :=
    (DCAG.Duality.preservesColimitsOfShape_derivedHomologyFunctor X.Modules i).preservesColimit
  refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (PreservesCoproduct.iso (DerivedCategory.homologyFunctor X.Modules i) E).symm ?_
  exact isQuasicoherent_sigmaObj X _ fun k ↦ hqc k i

/-- The comparison morphism of direct sums for a composite of functors is an isomorphism if those
for the two functors are. -/
private theorem isIso_sigmaComparison_comp_of_isIso {C : Type*} [Category C] {D : Type*}
    [Category D] {E : Type*} [Category E] {J : Type*} (R : C ⥤ D) (S : D ⥤ E) (X : J → C)
    [HasCoproduct X] [HasCoproduct fun j ↦ R.obj (X j)]
    [HasCoproduct fun j ↦ S.obj (R.obj (X j))] (hR : IsIso (sigmaComparison R X))
    (hS : IsIso (sigmaComparison S fun j ↦ R.obj (X j))) : IsIso (sigmaComparison (R ⋙ S) X) := by
  rw [sigmaComparison_comp]
  infer_instance

/-! ### Direct sums over an open of the target -/

variable {X S : Scheme.{u}} (f : X ⟶ S) [AlgebraicGeometry.QuasiCompact f]
  [AlgebraicGeometry.QuasiSeparated f]

section Open
variable {V : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]

/-- For a family of objects with cohomology in the degrees `≥ a`, the direct image commutes with the
direct sum of the truncations `τ_{≤ q}`, on `H^q`. -/
private theorem isIso_homologyMap_sigmaComparison_truncLE {α : Type u}
    (Z : α → DerivedCategory X.Modules) (a : ℤ) (hge : ∀ k, (Z k).IsGE a) (q : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor V.Modules q).map
      (sigmaComparison (derivedPushforwardPullback f j)
        fun k ↦ (DerivedCategory.TStructure.t.truncLE q).obj (Z k))) := by
  have hb : IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f)
      (fun k ↦ (DerivedCategory.TStructure.t.truncLE q).obj (Z k))) := by
    refine isIso_sigmaComparison_of_isGE_isLE f a q _ (fun k ↦ ?_) (fun _ ↦ ?_)
    · have := hge k
      infer_instance
    · infer_instance
  have hRj : IsIso (sigmaComparison (derivedPullbackOpen j)
      (fun k ↦ (DCAG.Duality.derivedPushforward f).obj
        ((DerivedCategory.TStructure.t.truncLE q).obj (Z k)))) :=
    isIso_sigmaComparison_of_preservesColimit _ _
      (preservesColimitsOfShape_discrete_derivedPullbackOpen j α).preservesColimit
  have := isIso_sigmaComparison_comp_of_isIso _ _ _ hb hRj
  infer_instance

/-- For objects with cohomology in degrees `≥ a`, the morphism `⨁ (Rf_*Z_k)|_V ⟶ (Rf_*(⨁ Z_k))|_V`
is an isomorphism on `H^q`. -/
theorem isIso_homologyMap_sigmaComparison_of_isGE {α : Type u}
    (Z : α → DerivedCategory X.Modules) (a : ℤ)
    (hge : ∀ k, (Z k).IsGE a) (q : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor V.Modules q).map
      (sigmaComparison (derivedPushforwardPullback f j) Z)) := by
  have hvan : ∀ (k : α) (m : ℤ), m < q + 1 →
      IsZero ((DerivedCategory.homologyFunctor V.Modules m).obj
        ((derivedPushforwardPullback f j).obj
          ((DerivedCategory.TStructure.t.truncGT q).obj (Z k)))) := fun k m hm ↦
    DerivedCategory.isZero_of_isGE _ (q + 1) m hm
      (hX := isGE_derivedPushforwardPullback_obj f j _ (q + 1) inferInstance)
  have hsum : ∀ m : ℤ, m < q + 1 → IsZero ((DerivedCategory.homologyFunctor V.Modules m).obj
      ((derivedPushforwardPullback f j).obj
        (∐ fun k ↦ (DerivedCategory.TStructure.t.truncGT q).obj (Z k)))) := fun m hm ↦
    DerivedCategory.isZero_of_isGE _ (q + 1) m hm
      (hX := isGE_derivedPushforwardPullback_obj f j _ (q + 1)
        (DCAG.Duality.isGE_sigmaObj X.Modules _ (q + 1) fun _ ↦ inferInstance))
  have hbase := isIso_homologyMap_sigmaComparison_truncLE f j Z a hge q
  exact isIso_homologyMap_sigmaComparison_of_isIso_obj₁ (derivedPushforwardPullback f j)
    (fun k ↦ Triangle.mk
      ((DerivedCategory.TStructure.t.truncLEι q).app (Z k))
      ((DerivedCategory.TStructure.t.truncGTπ q).app (Z k))
      ((DerivedCategory.TStructure.t.truncGTδLE q).app (Z k)))
    (fun k ↦ DerivedCategory.TStructure.t.triangleLEGT_distinguished q (Z k)) q
    (DCAG.Duality.isZero_homologyFunctor_sigmaObj V.Modules _ q fun k ↦ hvan k q (by lia))
    (DCAG.Duality.isZero_homologyFunctor_sigmaObj V.Modules _ (q - 1)
      fun k ↦ hvan k (q - 1) (by lia))
    (hsum q (by lia)) (hsum (q - 1) (by lia)) hbase

variable [CompactSpace V]

/-- For `V` quasi-compact and objects with quasi-coherent cohomology, the morphism
`⨁ (Rf_*E_k)|_V ⟶ (Rf_*(⨁ E_k))|_V` is an isomorphism on `H^q`. -/
theorem isIso_homologyMap_sigmaComparison_pullback {α : Type u}
    (E : α → DerivedCategory X.Modules)
    (hqc : ∀ (k : α) (i : ℤ),
      ((DerivedCategory.homologyFunctor X.Modules i).obj (E k)).IsQuasicoherent) (q : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor V.Modules q).map
      (sigmaComparison (derivedPushforwardPullback f j) E)) := by
  obtain ⟨N, hN⟩ := exists_isLE_derivedPushforwardPullback_obj f j
  have hqcW : ∀ (k : α) (i : ℤ), ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.TStructure.t.truncLE (q - N)).obj (E k))).IsQuasicoherent := fun k i ↦
    DCAG.Duality.isQuasicoherent_homology_truncLE (E k) (hqc k) (q - N) i
  have hvan : ∀ (k : α) (m : ℤ), q - 1 < m →
      IsZero ((DerivedCategory.homologyFunctor V.Modules m).obj
        ((derivedPushforwardPullback f j).obj
          ((DerivedCategory.TStructure.t.truncLE (q - N)).obj (E k)))) := fun k m hm ↦
    DerivedCategory.isZero_of_isLE _ (q - N + N - 1) m (by lia)
      (hX := hN _ (q - N) (hqcW k) inferInstance)
  have hsum : ∀ m : ℤ, q - 1 < m → IsZero ((DerivedCategory.homologyFunctor V.Modules m).obj
      ((derivedPushforwardPullback f j).obj
        (∐ fun k ↦ (DerivedCategory.TStructure.t.truncLE (q - N)).obj (E k)))) := fun m hm ↦
    DerivedCategory.isZero_of_isLE _ (q - N + N - 1) m (by lia)
      (hX := hN _ (q - N) (fun i ↦ isQuasicoherent_homology_sigmaObj _ hqcW i)
        (DCAG.Duality.isLE_sigmaObj X.Modules _ (q - N) fun _ ↦ inferInstance))
  exact isIso_homologyMap_sigmaComparison_of_isIso_obj₃ (derivedPushforwardPullback f j)
    (fun k ↦ Triangle.mk
      ((DerivedCategory.TStructure.t.truncLEι (q - N)).app (E k))
      ((DerivedCategory.TStructure.t.truncGTπ (q - N)).app (E k))
      ((DerivedCategory.TStructure.t.truncGTδLE (q - N)).app (E k)))
    (fun k ↦ DerivedCategory.TStructure.t.triangleLEGT_distinguished (q - N) (E k)) q
    (DCAG.Duality.isZero_homologyFunctor_sigmaObj V.Modules _ q fun k ↦ hvan k q (by lia))
    (DCAG.Duality.isZero_homologyFunctor_sigmaObj V.Modules _ (q + 1)
      fun k ↦ hvan k (q + 1) (by lia))
    (hsum q (by lia)) (hsum (q + 1) (by lia))
    (isIso_homologyMap_sigmaComparison_of_isGE f j
      (fun k ↦ (DerivedCategory.TStructure.t.truncGT (q - N)).obj (E k)) (q - N + 1)
      (fun _ ↦ inferInstance) q)

end Open

/-- Let `f` be quasi-compact and quasi-separated. For objects `E_k` with quasi-coherent cohomology,
the morphism `⨁ Rf_*E_k ⟶ Rf_*(⨁ E_k)` is an isomorphism. -/
theorem isIso_sigmaComparison_of_isQuasicoherent {α : Type u}
    (E : α → DerivedCategory X.Modules)
    (hqc : ∀ (k : α) (i : ℤ),
      ((DerivedCategory.homologyFunctor X.Modules i).obj (E k)).IsQuasicoherent) :
    IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f) E) := by
  rw [DerivedCategory.isIso_iff]
  intro q
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict _
    (fun U : S.affineOpens ↦ (U : S.Opens)) (IsOpenCover.mk (iSup_affineOpens_eq_top S))
    fun U ↦ ?_
  have hA : IsAffine (U : S.Opens).toScheme := U.2
  have hC : CompactSpace (U : S.Opens).toScheme :=
    Scheme.compactSpace_of_isAffine (U : S.Opens).toScheme
  have hloc := isIso_homologyMap_sigmaComparison_pullback f (U : S.Opens).ι E hqc q
  have hRj : IsIso (sigmaComparison (derivedPullbackOpen (U : S.Opens).ι)
      (fun k ↦ (DCAG.Duality.derivedPushforward f).obj (E k))) :=
    isIso_sigmaComparison_of_preservesColimit _ _
      (preservesColimitsOfShape_discrete_derivedPullbackOpen (U : S.Opens).ι α).preservesColimit
  have hstep : IsIso ((DerivedCategory.homologyFunctor (U : S.Opens).toScheme.Modules q).map
      ((derivedPullbackOpen (U : S.Opens).ι).map
        (sigmaComparison (DCAG.Duality.derivedPushforward f) E))) := by
    rw [sigmaComparison_comp, Functor.map_comp] at hloc
    have := hRj
    exact IsIso.of_isIso_comp_left
      ((DerivedCategory.homologyFunctor (U : S.Opens).toScheme.Modules q).map
        (sigmaComparison (derivedPullbackOpen (U : S.Opens).ι)
          (fun k ↦ (DCAG.Duality.derivedPushforward f).obj (E k)))) _
  have hpb := (NatIso.isIso_map_iff
    (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (Scheme.Modules.pullback (U : S.Opens).ι) q)
    (sigmaComparison (DCAG.Duality.derivedPushforward f) E)).1 hstep
  exact (NatIso.isIso_map_iff
    (Scheme.Modules.restrictFunctorIsoPullback (U : S.Opens).ι) _).2 hpb

/-! ### Direct sums in `D_QCoh` -/

section Qcoh

/-- The subcategory `D_QCoh(𝒪_Z)` is closed under direct sums ([Stacks, Tag 08DT]). -/
theorem isClosedUnderCoproducts_derivedQuasicoherent (Z : Scheme.{u}) (α : Type u) :
    (DerivedCategoryB.derivedCategoryB (A := Z.Modules)
      (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).IsClosedUnderColimitsOfShape
      (Discrete α) :=
  DCAG.Duality.derivedCategoryB_isClosedUnderCoproducts _ _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre Z)
    (isQuasicoherent_sigmaObj Z)

/-- The functor `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_S)`, for `f` quasi-compact and quasi-separated. -/
abbrev qcqsQuasiCoherentDerivedPushforward :
    DCAG.Duality.quasiCoherentDerivedCategory X ⥤
      DCAG.Duality.quasiCoherentDerivedCategory S :=
  DCAG.Duality.quasiCoherentDerivedPushforward f
    fun K i ↦ AlgebraicGeometry.isQuasicoherent_derivedPushforward f K i

/-- Let `f : X ⟶ S` be quasi-compact and quasi-separated. Then `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_S)`
commutes with direct sums. -/
@[stacks 08DZ]
theorem preservesColimitsOfShape_discrete_qcqsQuasiCoherentDerivedPushforward (α : Type u) :
    PreservesColimitsOfShape (Discrete α) (qcqsQuasiCoherentDerivedPushforward f) := by
  have hclX := isClosedUnderCoproducts_derivedQuasicoherent X α
  have hclS := isClosedUnderCoproducts_derivedQuasicoherent S α
  refine preservesColimitsOfShape_discrete_of_isIso_sigmaComparison _ fun Ê ↦ ?_
  have hiX : PreservesColimitsOfShape (Discrete α)
      (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf))) := inferInstance
  have hiS : PreservesColimitsOfShape (Discrete α)
      (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := S.Modules)
        (SheafOfModules.isQuasicoherent S.ringCatSheaf))) := inferInstance
  have hRf : IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f)
      (fun k ↦ (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf))).obj (Ê k))) :=
    isIso_sigmaComparison_of_isQuasicoherent f _ fun k i ↦ (Ê k).2 i
  have hiXc : IsIso (sigmaComparison (ObjectProperty.ι
      (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf))) Ê) :=
    isIso_sigmaComparison_of_preservesColimit _ Ê hiX.preservesColimit
  have hiSc : IsIso (sigmaComparison (ObjectProperty.ι
      (DerivedCategoryB.derivedCategoryB (A := S.Modules)
        (SheafOfModules.isQuasicoherent S.ringCatSheaf)))
      (fun k ↦ (qcqsQuasiCoherentDerivedPushforward f).obj (Ê k))) :=
    isIso_sigmaComparison_of_preservesColimit _ _ hiS.preservesColimit
  exact isIso_sigmaComparison_of_isIso_comp
    (qcqsQuasiCoherentDerivedPushforward f)
    (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := S.Modules)
      (SheafOfModules.isQuasicoherent S.ringCatSheaf))) Ê inferInstance
    (isIso_sigmaComparison_comp_of_isIso _ (DCAG.Duality.derivedPushforward f) _ hiXc hRf) hiSc

end Qcoh

end DCAG.Duality.DerivedPushforward

end

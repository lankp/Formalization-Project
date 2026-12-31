/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CartesianRelations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianImpliesQuasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.RelationsKernel

/-!
# A cartesian module on affine charts is quasi-coherent

## Main definitions

* `DCAG.Sites.familySectionsMap`: the map `(x_i) ↦ ∑ ι_i(x_i)` from finite families of sections of
  `E` to the sections of `P`, for morphisms `ι_i : E ⟶ P`.
* `AlgebraicGeometry.Space.chartGeneratorsCombination`: the map `(c_x) ↦ ∑ c_x x` from finite
  families of regular functions on `V`, indexed by `G(V)`, to `G(V)`.
* `AlgebraicGeometry.Space.chartRelations`: the morphism from `chartRelationsSource V G` to
  `chartGeneratorsSource V G` given by the relations.
* `AlgebraicGeometry.Space.chartGeneratorsCoeffMap`: the linear map from finite families of regular
  functions on `Z` to the sections of `chartGeneratorsSource V G` over `Z`.

## Main results

* `DCAG.Sites.bijective_familySectionsMap`: the sections of a coproduct of copies of `E` over a
  quasi-compact object are the finite families of sections of `E`.
* `AlgebraicGeometry.Space.ker_eq_span_image_mapRange_of_flat`: the relations between generators are
  compatible with flat base change.
* `AlgebraicGeometry.Space.mem_range_chartRelations_val_app`: for a module cartesian on affine
  charts, every relation over an affine chart lies in the image of `chartRelations V G`.
* `AlgebraicGeometry.Space.epi_kernelLift_chartRelations`: the morphism from `chartRelationsSource V
  G` to the kernel of `chartGenerators V G` is an epimorphism.
* `AlgebraicGeometry.Space.hasGlobalPresentation_over_of_isCartesianOnAffineCharts`: the restriction
  to an affine chart of a module cartesian on affine charts has a global presentation.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isCartesianOnAffineCharts`: a module
  cartesian on affine charts is quasi-coherent.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules
open scoped TensorProduct

universe s r v u m

namespace DCAG.Sites

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The map `(x_i) ↦ ∑ ι_i(x_i)` from finite families of sections of `E` to the sections of `P`, for
morphisms `ι_i : E ⟶ P`. -/
noncomputable def familySectionsMap {I : Type s} {E P : SheafOfModules.{s} R}
    (ι : ∀ _ : I, E ⟶ P) (X : Cᵒᵖ) :
    ModuleCat.of (R.obj.obj X) (I →₀ (E.val.obj X : Type s)) ⟶ P.val.obj X :=
  ModuleCat.ofHom (Finsupp.lsum ℕ (fun i ↦ ((ι i).val.app X).hom))

/-- The value of `familySectionsMap` on a family with one entry. -/
theorem familySectionsMap_single {I : Type s} {E P : SheafOfModules.{s} R}
    (ι : ∀ _ : I, E ⟶ P) (X : Cᵒᵖ) (i : I) (x : E.val.obj X) :
    (familySectionsMap ι X).hom (Finsupp.single i x) = ((ι i).val.app X).hom x :=
  Finsupp.lsum_single ℕ _ i x

/-- The value of `familySectionsMap` on a family. -/
theorem familySectionsMap_apply {I : Type s} {E P : SheafOfModules.{s} R}
    (ι : ∀ _ : I, E ⟶ P) (X : Cᵒᵖ) (t : I →₀ (E.val.obj X : Type s)) :
    (familySectionsMap ι X).hom t = t.sum fun i x ↦ ((ι i).val.app X).hom x :=
  Finsupp.lsum_apply ℕ _ t

/-- The finite families of elements of `M` are the coproduct of copies of `M`. -/
private theorem bijective_of_isColimit_cofan {I : Type s} {M N : AddCommGrpCat.{s}}
    {g : I → (M ⟶ N)} (h : IsColimit (Cofan.mk N g)) (φ : (I →₀ M) →+ N)
    (hφ : ∀ i x, φ (Finsupp.single i x) = g i x) : Function.Bijective φ := by
  classical
  let ψ : N ⟶ AddCommGrpCat.of (I →₀ M) :=
    Cofan.IsColimit.desc h fun i ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom i)
  have hψ (i : I) (x : M) : ψ (g i x) = Finsupp.single i x :=
    ConcreteCategory.congr_hom (Cofan.IsColimit.fac h _ i) x
  have h₁ : ψ ≫ AddCommGrpCat.ofHom φ = 𝟙 N :=
    Cofan.IsColimit.hom_ext h _ _ fun i ↦ by
      ext x
      exact (congrArg φ (hψ i x)).trans (hφ i x)
  have h₂ : ψ.hom.comp φ = AddMonoidHom.id _ :=
    Finsupp.addHom_ext fun i x ↦ (congrArg ψ (hφ i x)).trans (hψ i x)
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, DFunLike.congr_fun h₂, ConcreteCategory.congr_hom h₁⟩

/-- The sections of a coproduct of copies of `E` over a quasi-compact object are the finite families
of sections of `E`. -/
theorem bijective_familySectionsMap {I : Type s} {E P : SheafOfModules.{s} R}
    (ι : ∀ _ : I, E ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (W : C) (hW : J.IsQuasiCompactObject W) :
    Function.Bijective (familySectionsMap ι (op W)).hom := by
  have := sheafOfModules_sections_preserves_coproducts.{s, s} J R W hW I
  let G := SheafOfModules.toSheaf.{s} R ⋙ (sheafSections J AddCommGrpCat.{s}).obj (op W)
  exact bijective_of_isColimit_cofan
    (Cofan.isColimitMapCoconeEquiv G _ (Cofan.mk P ι) (isColimitOfPreserves G hP))
    (familySectionsMap ι (op W)).hom.toAddMonoidHom fun i x ↦
      familySectionsMap_single ι (op W) i x

end DCAG.Sites

namespace AlgebraicGeometry.Space

/-! ### The relations among a generating family base change along a flat ring map -/

/-- The isomorphism of `A' ⊗ (I →₀ A)` with `I →₀ A'` on a pure tensor. -/
private theorem finsuppScalarRight_tmul_eq_smul_mapRange {A A' I : Type*} [CommRing A]
    [CommRing A'] [Algebra A A'] [DecidableEq I] (b : A') (p : I →₀ A) :
    TensorProduct.finsuppScalarRight A A' A' I (TensorProduct.tmul A b p) =
      b • Finsupp.mapRange (algebraMap A A') (map_zero _) p := by
  refine Finsupp.ext fun i ↦ ?_
  rw [TensorProduct.finsuppScalarRight_apply_tmul_apply]
  exact (Algebra.smul_def _ _).trans (mul_comm _ _)

/-- The relations between generators are compatible with flat base change. -/
theorem ker_eq_span_image_mapRange_of_flat {A A' : Type*} [instA : CommRing A]
    [instA' : CommRing A'] [instAlg : Algebra A A'] [instFlat : Module.Flat A A']
    {I : Type*} {M₀ : Type*} [AddCommGroup M₀] [Module A M₀]
    {M₁ : Type*} [AddCommGroup M₁] [Module A' M₁]
    (φ₀ : (I →₀ A) →ₗ[A] M₀) (φ₁ : (I →₀ A') →ₗ[A'] M₁)
    (c : TensorProduct A A' M₀ →+ M₁) (hc : Function.Injective c)
    (hsq : ∀ (b : A') (p : I →₀ A),
      φ₁ (b • Finsupp.mapRange (algebraMap A A') (map_zero _) p) =
        c (TensorProduct.tmul A b (φ₀ p))) :
    LinearMap.ker φ₁ = Submodule.span A'
      ((fun p : I →₀ A ↦ Finsupp.mapRange (algebraMap A A') (map_zero _) p) ''
        (LinearMap.ker φ₀ : Set (I →₀ A))) := by
  classical
  let e := TensorProduct.finsuppScalarRight A A' A' I
  have hkey : ∀ t : TensorProduct A A' (I →₀ A), φ₁ (e t) = c (LinearMap.lTensor A' φ₀ t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul b p => rw [finsuppScalarRight_tmul_eq_smul_mapRange, hsq, LinearMap.lTensor_tmul]
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]
  refine le_antisymm (fun y hy ↦ ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact (R := A) (M := A')
      (LinearMap.exact_subtype_ker_map φ₀) (e.symm y)).mp
        (hc (by rw [← hkey, e.apply_symm_apply, LinearMap.mem_ker.1 hy, map_zero]))
    rw [← e.apply_symm_apply y, ← hz]
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul b p =>
      rw [LinearMap.lTensor_tmul, finsuppScalarRight_tmul_eq_smul_mapRange]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, p.2, rfl⟩)
    | add z z' hz hz' =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hz hz'
  · rintro _ ⟨p, hp, rfl⟩
    exact (congrArg φ₁ (one_smul A' _).symm).trans ((hsq 1 p).trans
      (by rw [LinearMap.mem_ker.1 hp, TensorProduct.tmul_zero, map_zero]))

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

section Relations

variable (V : (smallEtaleRingedSite B S hS F hF).C)

/-- A regular function on a chart `V`, as a global section of the structure sheaf on the
localization at `V`. -/
noncomputable def chartUnitSection (a : chartRing B S hS F hF V) :
    (_root_.SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V)).sections :=
  (DCAG.SheafOfModules.sectionsOverEquivFreeUniverse
    (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)))
    V).symm a

/-- The map `(c_x) ↦ ∑ c_x x` from finite families of regular functions on `V`, indexed by `G(V)`,
to `G(V)`. -/
noncomputable def chartGeneratorsCombination (G : Modules.{u, m} B S hS F hF) :
    (chartGeneratorsIndex V G →₀ chartRing B S hS F hF V) →ₗ[chartRing B S hS F hF V]
      (G.val.obj (op V) : Type m) :=
  Finsupp.linearCombination (chartRing B S hS F hF V)
    (fun i : chartGeneratorsIndex V G ↦ (i.down : (G.val.obj (op V) : Type m)))

/-- The value of `chartGeneratorsCombination` on a family. -/
theorem chartGeneratorsCombination_apply (G : Modules.{u, m} B S hS F hF)
    (p : chartGeneratorsIndex V G →₀ chartRing B S hS F hF V) :
    chartGeneratorsCombination V G p =
      ∑ i ∈ p.support, p i • (i.down : (G.val.obj (op V) : Type m)) :=
  Finsupp.linearCombination_apply _ _

/-- The index set of the canonical relations of `G` over `V`: the kernel of
`chartGeneratorsCombination V G`. -/
abbrev chartRelationsIndex (G : Modules.{u, m} B S hS F hF) : Type (max (u + 1) m) :=
  ↥(LinearMap.ker (chartGeneratorsCombination V G))

/-- The restriction of a linear combination is the linear combination of the restrictions. -/
theorem chartRestrictLinear_chartGeneratorsCombination (G : Modules.{u, m} B S hS F hF)
    (Z : Over V) (p : chartGeneratorsIndex V G →₀ chartRing B S hS F hF V) :
    chartRestrictLinear G Z.hom (chartGeneratorsCombination V G p) =
      ∑ i ∈ p.support, chartRestrict (hF := hF) Z.hom (p i) •
        chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m)) := by
  let _ := chartSectionsModule G Z.hom
  rw [chartGeneratorsCombination_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (chartRestrictLinear G Z.hom).map_smul (p i) (i.down : (G.val.obj (op V) : Type m))

variable
  [HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{max (u + 1) m}]
  [((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
    AddCommGrpCat.{max (u + 1) m}]

/-- The inclusions of the copies of the structure sheaf in `chartGeneratorsSource V G`. -/
noncomputable abbrev chartGeneratorsInj (G : Modules.{u, m} B S hS F hF) :
    ∀ _ : chartGeneratorsIndex V G,
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V) ⟶
      chartGeneratorsSource V G :=
  Sigma.ι (fun _ : chartGeneratorsIndex V G ↦
    _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V))

/-- The sections of `chartGeneratorsSource V G` over an affine chart are the finite families of
regular functions. -/
theorem bijective_chartGeneratorsSectionsMap (G : Modules.{u, m} B S hS F hF) (Z : Over V)
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z.left)) :
    Function.Bijective
      (DCAG.Sites.familySectionsMap (chartGeneratorsInj V G) (op Z)).hom :=
  DCAG.Sites.bijective_familySectionsMap _
    (coproductIsCoproduct (fun _ : chartGeneratorsIndex V G ↦
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)))
    Z (isQuasiCompactObject_over_of_isAffine V Z hZ)

/-- The value of `chartGenerators V G` on a regular function in a copy of the structure sheaf. -/
theorem chartGenerators_val_app_inj (G : Modules.{u, m} B S hS F hF) (Z : Over V)
    (i : chartGeneratorsIndex V G)
    (x : (_root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V)).val.obj (op Z)) :
    (chartGenerators V G).val.app (op Z) ((chartGeneratorsInj V G i).val.app (op Z) x) =
      ULift.up ((ULift.down x : chartRing B S hS F hF Z.left) •
        chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m))) := by
  rw [← _root_.SheafOfModules.comp_val_app_apply, iota_comp_chartGenerators]
  exact _root_.SheafOfModules.liftSectionHomPresentation_val_app_apply ..

/-- The value of `chartGenerators V G` on a finite sum. -/
private theorem chartGenerators_val_app_sum (G : Modules.{u, m} B S hS F hF) (Z : Over V)
    (s : Finset (chartGeneratorsIndex V G))
    (x : chartGeneratorsIndex V G →
      (_root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)).val.obj (op Z)) :
    (chartGenerators V G).val.app (op Z)
        (∑ i ∈ s, (chartGeneratorsInj V G i).val.app (op Z) (x i)) =
      ULift.up (∑ i ∈ s, (ULift.down (x i) : chartRing B S hS F hF Z.left) •
        chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m))) := by
  rw [map_sum, _root_.SheafOfModules.uliftForPresentation_up_sum.{u + 1, u, u, m, u + 1}]
  exact Finset.sum_congr rfl fun i _ ↦ chartGenerators_val_app_inj V G Z i (x i)

/-- The coproduct of copies of the structure sheaf over the relations of `G` over `V`. -/
noncomputable abbrev chartRelationsSource (G : Modules.{u, m} B S hS F hF) :
    SheafOfModules.{max (u + 1) m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V) :=
  ∐ (fun _ : chartRelationsIndex V G ↦
    _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V))

/-- The morphism from the structure sheaf to `chartGeneratorsSource V G` of a relation. -/
noncomputable def chartRelationsLeg (G : Modules.{u, m} B S hS F hF)
    (k : chartGeneratorsIndex V G →₀ chartRing B S hS F hF V) :
    _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V) ⟶
      chartGeneratorsSource V G :=
  ∑ i ∈ k.support,
    _root_.SheafOfModules.liftSectionHomPresentation.{u + 1, u, u, u, m}
      (chartUnitSection V (k i)) ≫ chartGeneratorsInj V G i

/-- The morphism from `chartRelationsSource V G` to `chartGeneratorsSource V G` given by the
relations. -/
noncomputable def chartRelations (G : Modules.{u, m} B S hS F hF) :
    chartRelationsSource V G ⟶ chartGeneratorsSource V G :=
  Cofan.IsColimit.desc
    (coproductIsCoproduct (fun _ : chartRelationsIndex V G ↦
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)))
    (fun k ↦ chartRelationsLeg V G k.1)

/-- The morphism `chartRelations V G` on the copy of a relation is `chartRelationsLeg` of it. -/
theorem inj_comp_chartRelations (G : Modules.{u, m} B S hS F hF)
    (k : chartRelationsIndex V G) :
    Sigma.ι (fun _ : chartRelationsIndex V G ↦
        _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
          (((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS F hF).O)).over V)) k ≫
      chartRelations V G = chartRelationsLeg V G k.1 :=
  Cofan.IsColimit.fac
    (coproductIsCoproduct (fun _ : chartRelationsIndex V G ↦
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V))) _ k

/-- The value of `chartRelationsLeg` on a section. -/
theorem chartRelationsLeg_val_app (G : Modules.{u, m} B S hS F hF)
    (k : chartGeneratorsIndex V G →₀ chartRing B S hS F hF V) (Z : Over V)
    (c : (_root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V)).val.obj (op Z)) :
    (chartRelationsLeg V G k).val.app (op Z) c =
      k.sum fun i a ↦ (chartGeneratorsInj V G i).val.app (op Z)
        (ULift.up ((ULift.down c : chartRing B S hS F hF Z.left) *
          chartRestrict (hF := hF) Z.hom a)) := by
  rw [chartRelationsLeg, _root_.SheafOfModules.sum_val_app_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.SheafOfModules.comp_val_app_apply]
  exact congrArg _ (_root_.SheafOfModules.liftSectionHomPresentation_val_app_apply ..)

end Relations

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

section Core

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
variable (V : (smallEtaleRingedSite B S hS F hF).C)

variable
  [HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{max (u + 1) m}]
  [((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
    AddCommGrpCat.{max (u + 1) m}]

/-- The composition of `chartRelationsLeg` and `chartGenerators` is zero. -/
theorem chartRelationsLeg_comp_chartGenerators (G : Modules.{u, m} B S hS F hF)
    (k : chartGeneratorsIndex V G →₀ chartRing B S hS F hF V)
    (hk : chartGeneratorsCombination V G k = 0) :
    chartRelationsLeg V G k ≫ chartGenerators V G = 0 := by
  classical
  ext X z
  obtain ⟨Z⟩ := X
  rw [_root_.SheafOfModules.zero_val_app_apply,
    _root_.SheafOfModules.comp_val_app_apply, chartRelationsLeg_val_app, Finsupp.sum]
  refine (chartGenerators_val_app_sum V G Z k.support fun i ↦
    ULift.up ((ULift.down z : chartRing B S hS F hF Z.left) *
      chartRestrict (hF := hF) Z.hom (k i))).trans ?_
  refine congrArg ULift.up (?_ : _ = (0 : (G.val.obj (op Z.left) : Type m)))
  have hzero : (∑ i ∈ k.support, chartRestrict (hF := hF) Z.hom (k i) •
      chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m))) = 0 :=
    (chartRestrictLinear_chartGeneratorsCombination V G Z k).symm.trans
      ((congrArg (fun w : (G.val.obj (op V) : Type m) ↦ chartRestrictLinear G Z.hom w)
        hk).trans (map_zero (chartRestrictLinear G Z.hom)))
  simp only [mul_smul, ← Finset.smul_sum, hzero, smul_zero]

/-- The composition of `chartRelations` and `chartGenerators` is zero. -/
theorem chartRelations_comp_chartGenerators (G : Modules.{u, m} B S hS F hF) :
    chartRelations V G ≫ chartGenerators V G = 0 := by
  refine Cofan.IsColimit.hom_ext
    (coproductIsCoproduct (fun _ : chartRelationsIndex V G ↦
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V))) _ _ (fun k ↦ ?_)
  rw [comp_zero, ← Category.assoc]
  exact (congrArg (· ≫ chartGenerators V G) (inj_comp_chartRelations V G k)).trans
    (chartRelationsLeg_comp_chartGenerators V G k.1 k.2)

end Core

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

section Core2

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
variable (V : (smallEtaleRingedSite B S hS F hF).C)

/-- For a module cartesian on affine charts, `chartGeneratorsCombination` is compatible with base
change to a smaller affine chart. -/
theorem chartGeneratorsCombination_baseChange_square (G : Modules.{u, m} B S hS F hF)
    (Z : Over V) (b : chartRing B S hS F hF Z.left)
    (q : chartGeneratorsIndex V G →₀ chartRing B S hS F hF V) :
    letI := instCommRingChartRing B S hS F hF V
    letI := instCommRingChartRing B S hS F hF Z.left
    letI := chartAlgebra (hF := hF) Z.hom
    letI := chartSectionsModule G Z.hom
    Finsupp.linearCombination (chartRing B S hS F hF Z.left)
        (fun i : chartGeneratorsIndex V G ↦
          chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m)))
        (b • Finsupp.mapRange
          (algebraMap (chartRing B S hS F hF V) (chartRing B S hS F hF Z.left))
          (map_zero _) q) =
      sectionsBaseChange G Z.hom
        (TensorProduct.tmul _ b (chartGeneratorsCombination V G q)) := by
  classical
  let _ := instCommRingChartRing B S hS F hF V
  let _ := instCommRingChartRing B S hS F hF Z.left
  let _ := chartAlgebra (hF := hF) Z.hom
  let _ := chartSectionsModule G Z.hom
  have _ := chartSections_isScalarTower G Z.hom
  have hsub : (b • Finsupp.mapRange
      (algebraMap (chartRing B S hS F hF V) (chartRing B S hS F hF Z.left))
      (map_zero (algebraMap (chartRing B S hS F hF V)
        (chartRing B S hS F hF Z.left))) q).support ⊆ q.support :=
    (Finsupp.support_smul).trans Finsupp.support_mapRange
  have hL := Finsupp.sum_of_support_subset _ hsub
    (fun (i : chartGeneratorsIndex V G) (a : chartRing B S hS F hF Z.left) ↦
      a • chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m)))
    (fun i _ ↦ zero_smul _ _)
  refine Eq.trans (Finsupp.linearCombination_apply _ _) (Eq.trans hL ?_)
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ mul_smul b
    (algebraMap (chartRing B S hS F hF V) (chartRing B S hS F hF Z.left) (q i))
    (chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m)))) ?_
  refine Eq.trans (Finset.smul_sum (r := b)
    (f := fun i : chartGeneratorsIndex V G ↦
      algebraMap (chartRing B S hS F hF V) (chartRing B S hS F hF Z.left) (q i) •
        chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m)))
    (s := q.support)).symm ?_
  refine Eq.trans (congrArg (fun w : (G.val.obj (op Z.left) : Type m) ↦ b • w)
    (chartRestrictLinear_chartGeneratorsCombination V G Z q).symm) ?_
  exact (sectionsBaseChange_tmul G Z.hom b (chartGeneratorsCombination V G q)).symm

end Core2

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

section Core3

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
variable (V : (smallEtaleRingedSite B S hS F hF).C)

/-- The relations over a smaller affine chart are generated by the restrictions of those over `V`.
-/
theorem mem_span_image_mapRange_ker_chartGeneratorsCombination
    (G : Modules.{u, m} B S hS F hF) (hG : IsCartesianOnAffineCharts G)
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (Z : Over V)
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z.left))
    (y : chartGeneratorsIndex V G →₀ chartRing B S hS F hF Z.left)
    (hy : Finsupp.linearCombination (chartRing B S hS F hF Z.left)
      (fun i : chartGeneratorsIndex V G ↦
        chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m))) y = 0) :
    y ∈ Submodule.span (chartRing B S hS F hF Z.left)
      ((fun q : chartGeneratorsIndex V G →₀ chartRing B S hS F hF V ↦
          Finsupp.mapRange (chartRestrict (hF := hF) Z.hom)
            (map_zero (chartRestrict (hF := hF) Z.hom)) q) ''
        (LinearMap.ker (chartGeneratorsCombination V G) :
          Set (chartGeneratorsIndex V G →₀ chartRing B S hS F hF V))) := by
  have hker := ker_eq_span_image_mapRange_of_flat
    (instA := instCommRingChartRing B S hS F hF V)
    (instA' := instCommRingChartRing B S hS F hF Z.left)
    (instAlg := chartAlgebra (hF := hF) Z.hom)
    (instFlat := moduleFlat_chartRing_of_isAffine (hF := hF) Z.hom hV hZ)
    (chartGeneratorsCombination V G)
    (Finsupp.linearCombination (chartRing B S hS F hF Z.left)
      (fun i : chartGeneratorsIndex V G ↦
        chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m))))
    (sectionsBaseChange G Z.hom).toAddMonoidHom (hG V Z.left hV hZ Z.hom).1
    (fun b q ↦ chartGeneratorsCombination_baseChange_square V G Z b q)
  exact hker ▸ LinearMap.mem_ker.2 hy

end Core3

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

section Core4

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
variable (V : (smallEtaleRingedSite B S hS F hF).C)

variable
  [HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{max (u + 1) m}]
  [((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
    AddCommGrpCat.{max (u + 1) m}]

/-- The linear map from finite families of regular functions on `Z` to the sections of
`chartGeneratorsSource V G` over `Z`. -/
noncomputable def chartGeneratorsCoeffMap (G : Modules.{u, m} B S hS F hF) (Z : Over V) :
    (chartGeneratorsIndex V G →₀
        ((((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op Z) :
          Type u)) →ₗ[((((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS F hF).O)).over
        V).obj.obj (op Z) : Type u)]
      ((chartGeneratorsSource V G).val.obj (op Z) : Type (max (u + 1) m)) :=
  Finsupp.linearCombination _ (fun i : chartGeneratorsIndex V G ↦
    (chartGeneratorsInj V G i).val.app (op Z) (ULift.up
      (1 : ((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op Z) :
        Type u))))

/-- The multiple `a • 1` in a copy of the structure sheaf is `a`. -/
theorem smul_chartGeneratorsInj_one (G : Modules.{u, m} B S hS F hF) (Z : Over V)
    (i : chartGeneratorsIndex V G)
    (a : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op Z) :
      Type u)) :
    a • ((chartGeneratorsInj V G i).val.app (op Z) (ULift.up
        (1 : ((((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over
          V).obj.obj (op Z) : Type u)))) =
      (chartGeneratorsInj V G i).val.app (op Z) (ULift.up a) :=
  (map_smul ((chartGeneratorsInj V G i).val.app (op Z)).hom a _).symm.trans
    (congrArg (fun z ↦ (chartGeneratorsInj V G i).val.app (op Z) z)
      (congrArg ULift.up (mul_one a)))

/-- The value of `chartGeneratorsCoeffMap` on a family. -/
theorem chartGeneratorsCoeffMap_apply (G : Modules.{u, m} B S hS F hF) (Z : Over V)
    (w : chartGeneratorsIndex V G →₀
      ((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op Z) :
        Type u)) :
    chartGeneratorsCoeffMap V G Z w =
      w.sum fun i a ↦ (chartGeneratorsInj V G i).val.app (op Z) (ULift.up a) :=
  (Finsupp.linearCombination_apply _ _).trans
    (Finsupp.sum_congr fun i _ ↦ smul_chartGeneratorsInj_one V G Z i (w i))

/-- The map `chartGeneratorsCoeffMap` is `familySectionsMap` up to the universe of the coefficients.
-/
theorem chartGeneratorsCoeffMap_mapRange_down (G : Modules.{u, m} B S hS F hF) (Z : Over V)
    (t : chartGeneratorsIndex V G →₀
      ((_root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)).val.obj (op Z) :
          Type (max (u + 1) m))) :
    chartGeneratorsCoeffMap V G Z (Finsupp.mapRange
        (fun x : ((_root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
          (((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS F hF).O)).over V)).val.obj (op Z) :
            Type (max (u + 1) m)) => ULift.down x) rfl t) =
      (DCAG.Sites.familySectionsMap (chartGeneratorsInj V G) (op Z)).hom t :=
  (chartGeneratorsCoeffMap_apply V G Z _).trans
    ((Finsupp.sum_mapRange_index
        (f := fun x : ((_root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
          (((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS F hF).O)).over V)).val.obj (op Z) :
            Type (max (u + 1) m)) => ULift.down x) (hf := rfl) (g := t)
        (h := fun i a ↦ (chartGeneratorsInj V G i).val.app (op Z) (ULift.up a))
        (h0 := fun _ ↦ map_zero _)).trans
      ((Finsupp.sum_congr fun _ _ ↦ rfl).trans
        (DCAG.Sites.familySectionsMap_apply (chartGeneratorsInj V G) (op Z) t).symm))

/-- The map `chartGeneratorsCoeffMap` is surjective over an affine chart. -/
theorem surjective_chartGeneratorsCoeffMap (G : Modules.{u, m} B S hS F hF) (Z : Over V)
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z.left)) :
    Function.Surjective (chartGeneratorsCoeffMap V G Z) := by
  intro p
  obtain ⟨t, ht⟩ := (bijective_chartGeneratorsSectionsMap V G Z hZ).2 p
  exact ⟨_, (chartGeneratorsCoeffMap_mapRange_down V G Z t).trans ht⟩

/-- The value of `chartGenerators V G` on the section of a family of regular functions is the linear
combination of the sections of `G`. -/
theorem chartGenerators_val_app_chartGeneratorsCoeffMap (G : Modules.{u, m} B S hS F hF)
    (Z : Over V) (w : chartGeneratorsIndex V G →₀
      ((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op Z) :
        Type u)) :
    (chartGenerators V G).val.app (op Z) (chartGeneratorsCoeffMap V G Z w) =
      ULift.up (∑ i ∈ w.support, (@id (chartRing B S hS F hF Z.left) (w i)) •
        chartRestrictLinear G Z.hom (i.down : (G.val.obj (op V) : Type m))) := by
  rw [chartGeneratorsCoeffMap_apply, Finsupp.sum]
  exact chartGenerators_val_app_sum V G Z _ fun i ↦ ULift.up (w i)

/-- The section of the restriction of a relation is the value of `chartRelationsLeg` at `1`. -/
theorem chartGeneratorsCoeffMap_mapRange_chartRestrict (G : Modules.{u, m} B S hS F hF)
    (Z : Over V) (q : chartGeneratorsIndex V G →₀ chartRing B S hS F hF V) :
    chartGeneratorsCoeffMap V G Z (Finsupp.mapRange (chartRestrict (hF := hF) Z.hom)
        (map_zero (chartRestrict (hF := hF) Z.hom)) q) =
      (chartRelationsLeg V G q).val.app (op Z) (ULift.up
        (1 : ((((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op Z) :
          Type u))) := by
  refine Eq.trans (chartGeneratorsCoeffMap_apply V G Z _) ?_
  refine Eq.trans (Finsupp.sum_mapRange_index (fun i ↦ map_zero _)) ?_
  refine Eq.trans ?_ (chartRelationsLeg_val_app V G q Z _).symm
  exact Finsupp.sum_congr fun i _ ↦ congrArg
    (fun a : chartRing B S hS F hF Z.left ↦
      (chartGeneratorsInj V G i).val.app (op Z) (ULift.up a))
    (one_mul (chartRestrict (hF := hF) Z.hom (q i))).symm

end Core4

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

section Core5

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
variable (V : (smallEtaleRingedSite B S hS F hF).C)

variable
  [HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{max (u + 1) m}]
  [((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
    AddCommGrpCat.{max (u + 1) m}]

/-- The image over `Z` of a relation over `V` lies in the image of `chartRelations V G`. -/
private theorem chartGeneratorsCoeffMap_mapRange_mem_range (G : Modules.{u, m} B S hS F hF)
    (Z : Over V) {q : chartGeneratorsIndex V G →₀ chartRing B S hS F hF V}
    (hq : q ∈ LinearMap.ker (chartGeneratorsCombination V G)) :
    chartGeneratorsCoeffMap V G Z (Finsupp.mapRange (chartRestrict (hF := hF) Z.hom)
        (map_zero (chartRestrict (hF := hF) Z.hom)) q) ∈
      LinearMap.range ((chartRelations V G).val.app (op Z)).hom := by
  let y : (_root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V)).val.obj (op Z) :=
    ULift.up (1 : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op Z) : Type u))
  refine LinearMap.mem_range.2 ⟨(Sigma.ι (fun _ : chartRelationsIndex V G ↦
    _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V))
    ⟨q, hq⟩).val.app (op Z) y, ?_⟩
  exact (_root_.SheafOfModules.comp_val_app_apply _ (chartRelations V G) (op Z) _).symm.trans
    ((congrArg (fun ρ : _ ⟶ chartGeneratorsSource V G ↦ ρ.val.app (op Z) y)
      (inj_comp_chartRelations V G ⟨q, hq⟩)).trans
      (chartGeneratorsCoeffMap_mapRange_chartRestrict V G Z q).symm)

/-- For a module cartesian on affine charts, every relation over an affine chart lies in the image
of `chartRelations V G`. -/
theorem mem_range_chartRelations_val_app (G : Modules.{u, m} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (Z : Over V)
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z.left))
    (p : (chartGeneratorsSource V G).val.obj (op Z))
    (hp : (chartGenerators V G).val.app (op Z) p = 0) :
    p ∈ LinearMap.range ((chartRelations V G).val.app (op Z)).hom := by
  obtain ⟨y, rfl⟩ := surjective_chartGeneratorsCoeffMap V G Z hZ p
  rw [chartGenerators_val_app_chartGeneratorsCoeffMap V G Z y] at hp
  have hspan := mem_span_image_mapRange_ker_chartGeneratorsCombination V G hG hV Z hZ y
    (congrArg ULift.down hp)
  clear hp
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    exact chartGeneratorsCoeffMap_mapRange_mem_range V G Z hq
  | zero => exact (map_zero (chartGeneratorsCoeffMap V G Z)) ▸ Submodule.zero_mem _
  | add x x' _ _ hx hx' =>
    rw [map_add]
    exact Submodule.add_mem _ hx hx'
  | smul a x _ hx =>
    exact ((chartGeneratorsCoeffMap V G Z).map_smul _ _).symm ▸ Submodule.smul_mem _ _ hx

end Core5

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

section Final

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
variable (V : (smallEtaleRingedSite B S hS F hF).C)

variable
  [HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{max (u + 1) m}]
  [((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
    AddCommGrpCat.{max (u + 1) m}]

/-- The morphism from `chartRelationsSource V G` to the kernel of `chartGenerators V G` is
surjective over an affine chart. -/
theorem surjective_kernelLift_chartRelations_val_app (G : Modules.{u, m} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (Z : Over V)
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z.left)) :
    Function.Surjective ((kernel.lift (chartGenerators V G) (chartRelations V G)
      (chartRelations_comp_chartGenerators V G)).val.app (op Z)) := by
  intro n
  have h0 : (chartGenerators V G).val.app (op Z)
      ((kernel.ι (chartGenerators V G)).val.app (op Z) n) = 0 :=
    (_root_.SheafOfModules.exact_kernel_ι_val_app (chartGenerators V G)
      (op Z)).apply_apply_eq_zero n
  obtain ⟨q, hq⟩ := LinearMap.mem_range.1
    (mem_range_chartRelations_val_app V G hG hV Z hZ _ h0)
  refine ⟨q, DCAG.SheafOfModules.injective_app_kernel_ι (chartGenerators V G) (op Z) ?_⟩
  refine Eq.trans (Eq.trans (_root_.SheafOfModules.comp_val_app_apply
    (kernel.lift (chartGenerators V G) (chartRelations V G)
      (chartRelations_comp_chartGenerators V G)) (kernel.ι (chartGenerators V G))
    (op Z) q).symm ?_) hq
  exact congrArg (fun ρ : chartRelationsSource V G ⟶ chartGeneratorsSource V G ↦
    ρ.val.app (op Z) q) (kernel.lift_ι (chartGenerators V G) (chartRelations V G)
      (chartRelations_comp_chartGenerators V G))

/-- The morphism from `chartRelationsSource V G` to the kernel of `chartGenerators V G` is an
epimorphism. -/
theorem epi_kernelLift_chartRelations (G : Modules.{u, m} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    Epi (kernel.lift (chartGenerators V G) (chartRelations V G)
      (chartRelations_comp_chartGenerators V G)) := by
  have hls := DCAG.PresheafOfModules.isLocallySurjective_of_surjective_of_isCoverDense
    ((smallEtaleRingedSite B S hS F hF).J.over V)
    (ObjectProperty.ι (fun Z : Over V ↦ IsAffineChart B S hS F Z.left))
    (isCoverDense_affineChartsOver hF V)
    (kernel.lift (chartGenerators V G) (chartRelations V G)
      (chartRelations_comp_chartGenerators V G)).val
    (fun A ↦ surjective_kernelLift_chartRelations_val_app V G hG hV A.obj A.property)
  exact _root_.DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ hls

end Final

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

section Final2

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The restriction to an affine chart of a module cartesian on affine charts has a global
presentation. -/
theorem hasGlobalPresentation_over_of_isCartesianOnAffineCharts
    (W : (smallEtaleRingedSite B S hS F hF).C)
    (G : Modules.{u, m} B S hS F hF) (hG : IsCartesianOnAffineCharts G)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    (G.over W).HasGlobalPresentation := by
  have := GrothendieckTopology.hasSheafify_addCommGrpCat.{max (u + 1) m}
    ((smallEtaleRingedSite B S hS F hF).J.over W)
  have := SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max (u + 1) m, u + 1, u}
    ((smallEtaleRingedSite B S hS F hF).J.over W)
  have := epi_chartGenerators W G hG hW
  exact _root_.SheafOfModules.hasGlobalPresentation_of_epi_kernelLift
    (coproductIsCoproduct (fun _ : chartGeneratorsIndex W G ↦
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over W)))
    (coproductIsCoproduct (fun _ : chartRelationsIndex W G ↦
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over W)))
    (chartRelations W G) (chartGenerators W G) (chartRelations_comp_chartGenerators W G)
    (epi_kernelLift_chartRelations W G hG hW)

/-- A module cartesian on affine charts is quasi-coherent. -/
theorem isQuasicoherentOnSite_of_isCartesianOnAffineCharts
    (G : Modules.{u, m} B S hS F hF) (hG : IsCartesianOnAffineCharts G) :
    G.IsQuasicoherentOnSite :=
  DCAG.SheafOfModules.isQuasicoherentOnSite_of_coversTop_hasGlobalPresentation G
    (W := fun W : {W : SmallEtale B S hS F //
        IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W))} => W.1)
    (SmallEtale.coversTop_affineCharts B S hS F)
    fun W ↦ hasGlobalPresentation_over_of_isCartesianOnAffineCharts W.1 G hG W.2

end Final2

end AlgebraicGeometry.Space

end

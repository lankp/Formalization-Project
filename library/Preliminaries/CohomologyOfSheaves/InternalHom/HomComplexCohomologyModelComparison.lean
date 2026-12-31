/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/HomComplexCohomologyModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.HomComplexCohomologyProduct
public import Preliminaries.CohomologyOnSites.InternalHom.CompositionFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.QuasiIsoInvariance
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso

/-!
# The cohomology of `SheafHom^•(K, I)` as a bimodule

Let `κ : K ⟶ I` be a morphism of complexes of modules on a ringed space `(X, O_X)`. Composition with
`κ` gives morphisms from the cohomology of `SheafHom^•(I, I)` and of `SheafHom^•(K, K)` to that of
`SheafHom^•(K, I)`. The first is linear for the left action of the cohomology of `SheafHom^•(I, I)`,
the second for the right action of that of `SheafHom^•(K, K)`. Both send the unit to the class of
`κ`.

## Main definitions

* `DCAG.SheafOfModules.homologyClassOfHom`: the class of `κ` in `H⁰(SheafHom^•(K, I))`.
* `DCAG.SheafOfModules.sourceComparison`, `DCAG.SheafOfModules.targetComparison`: the two morphisms
  of complexes.

## Main results

* `DCAG.SheafOfModules.homologyMap_sourceComparison_homologyMul`,
  `DCAG.SheafOfModules.homologyMap_targetComparison_homologyMul`: the linearity.
* `DCAG.SheafOfModules.homologyMul_homologyClassOfHom`,
  `DCAG.SheafOfModules.homologyClassOfHom_homologyMul`: the two morphisms are multiplication with
  the class of `κ`.
* `DCAG.SheafOfModules.quasiIso_sourceComparison`, `DCAG.SheafOfModules.quasiIso_targetComparison`:
  conditions for a quasi-isomorphism.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Category Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive monoidalSpace' symmetricSpace'
  monoidalPreadditiveSpace' monoidalClosedSpace' preservesColimitTensorRightSpace'
  preservesFiniteColimitsTensorRight' preservesFiniteColimitsTensorLeft'

attribute [local instance] RingedSite.ringSheafSectionsCommRing
  RingedSite.presheafOfModulesMonoidalCategory
  RingedSite.curriedTensorPreservesZeroMorphisms
  RingedSite.curriedTensorObjPreservesZeroMorphisms

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The internal Hom complex of two complexes of `O_X`-modules. It is reducible since it only
abbreviates the one of the ringed site. -/
abbrev homComplex (K I : CochainComplex (StructureSheafModules Rc) ℤ) :
    CochainComplex (StructureSheafModules Rc) ℤ :=
  (RingedSite.sheafHomComplex (ringedSite Rc) K I).obj

/-! ### Two descents -/

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Two sections of a separated presheaf of modules agree if they agree after restriction along all
simultaneous local lifts of two sections along two locally surjective morphisms. -/
theorem eq_of_forall_lift₂'
    {Q M₁ M₂ N₁ N₂ : PresheafOfModules.{u} (structureSheaf Rc).obj}
    (hQ : Presheaf.IsSeparated (Opens.grothendieckTopology ↥X) Q.presheaf)
    (α₁ : M₁ ⟶ N₁) (α₂ : M₂ ⟶ N₂)
    [PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥X) α₁]
    [PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥X) α₂]
    {V : (Opens ↥X)ᵒᵖ} (a₁ : N₁.obj V) (a₂ : N₂.obj V) (u v : Q.obj V)
    (h : ∀ {W : (Opens ↥X)ᵒᵖ} (f : V ⟶ W) (m₁ : M₁.obj W) (m₂ : M₂.obj W),
      α₁.app W m₁ = N₁.map f a₁ → α₂.app W m₂ = N₂.map f a₂ →
      Q.map f u = Q.map f v) :
    u = v :=
  @eq_of_forall_lift₃ X Rc Q M₁ M₂ M₂ N₁ N₂ N₂ hQ α₁ α₂ α₂
    (by assumption) (by assumption) (by assumption) V a₁ a₂ a₂ u v
    fun f m₁ m₂ _ hm₁ hm₂ _ ↦ h f m₁ m₂ hm₁ hm₂

/-! ### Transporting an induced map through cycles and classes -/

section InducedMaps

variable {E F : CochainComplex (StructureSheafModules Rc) ℤ}

/-- The morphism of cohomology of a morphism of complexes sends the class of a cocycle to the class
of its image. -/
theorem homologyMap_homologyπ_app (c : E ⟶ F) (n : ℤ) (V : (Opens ↥X)ᵒᵖ)
    (m : (E.cycles n).val.obj V) :
    (HomologicalComplex.homologyMap c n).val.app V ((E.homologyπ n).val.app V m) =
      (F.homologyπ n).val.app V ((HomologicalComplex.cyclesMap c n).val.app V m) :=
  congrArg (fun z ↦ (_root_.SheafOfModules.Hom.val z).app V m)
    (HomologicalComplex.homologyπ_naturality c n)

/-- The morphism of cocycles of a morphism of complexes is the restriction of the morphism. -/
theorem iCycles_cyclesMap_app (c : E ⟶ F) (n : ℤ) (V : (Opens ↥X)ᵒᵖ)
    (m : (E.cycles n).val.obj V) :
    ((F.iCycles n).val.app V) ((HomologicalComplex.cyclesMap c n).val.app V m) =
      (c.f n).val.app V (((E.iCycles n).val.app V) m) :=
  congrArg (fun z ↦ (_root_.SheafOfModules.Hom.val z).app V m)
    (HomologicalComplex.cyclesMap_i c n)

end InducedMaps

/-- Two cocycles with the same image in the complex have the same class. -/
private theorem homologyπ_app_congr (C : CochainComplex (StructureSheafModules Rc) ℤ) (n : ℤ)
    (V : (Opens ↥X)ᵒᵖ) (m m' : (C.cycles n).val.obj V)
    (h : (C.iCycles n).val.app V m = (C.iCycles n).val.app V m') :
    (C.homologyπ n).val.app V m = (C.homologyπ n).val.app V m' :=
  congrArg _ (injective_app_of_mono (C.iCycles n) V h)

/-- `DCAG.eq_of_forall_lift` for the classes of cocycles of one complex. -/
private theorem eq_of_forall_homologyπ_lift (C : CochainComplex (StructureSheafModules Rc) ℤ)
    {Q : PresheafOfModules.{u} (structureSheaf Rc).obj}
    (hQ : Presheaf.IsSeparated (Opens.grothendieckTopology ↥X) Q.presheaf) (n : ℤ)
    {V : (Opens ↥X)ᵒᵖ} (x : ((C.homology n)).val.obj V) (u v : Q.obj V)
    (h : ∀ {W : (Opens ↥X)ᵒᵖ} (f : V ⟶ W) (m : (C.cycles n).val.obj W),
      (C.homologyπ n).val.app W m = (C.homology n).val.map f x → Q.map f u = Q.map f v) :
    u = v :=
  have : PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥X)
    (C.homologyπ n).val := ImageSubsheaf.isLocallySurjective_of_epi _
  _root_.DCAG.eq_of_forall_lift hQ (C.homologyπ n).val x u v h

/-- `eq_of_forall_lift₂'` for the classes of cocycles of two complexes. -/
private theorem eq_of_forall_homologyπ_lift₂ (C D : CochainComplex (StructureSheafModules Rc) ℤ)
    {Q : PresheafOfModules.{u} (structureSheaf Rc).obj}
    (hQ : Presheaf.IsSeparated (Opens.grothendieckTopology ↥X) Q.presheaf) (i j : ℤ)
    {V : (Opens ↥X)ᵒᵖ} (x : (C.homology i).val.obj V) (y : (D.homology j).val.obj V)
    (u v : Q.obj V)
    (h : ∀ {W : (Opens ↥X)ᵒᵖ} (f : V ⟶ W) (m₁ : (C.cycles i).val.obj W)
      (m₂ : (D.cycles j).val.obj W),
      (C.homologyπ i).val.app W m₁ = (C.homology i).val.map f x →
      (D.homologyπ j).val.app W m₂ = (D.homology j).val.map f y → Q.map f u = Q.map f v) :
    u = v :=
  have : PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥X)
    (C.homologyπ i).val := ImageSubsheaf.isLocallySurjective_of_epi _
  have : PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥X)
    (D.homologyπ j).val := ImageSubsheaf.isLocallySurjective_of_epi _
  eq_of_forall_lift₂' Rc hQ (C.homologyπ i).val (D.homologyπ j).val x y u v h

section Comparison

variable (K I : CochainComplex (StructureSheafModules Rc) ℤ) (κ : K ⟶ I)

/-! ### The class of a morphism of complexes -/

/-- The sections of `κ` over all the objects of the site, as a global section of the degree-zero
term of `SheafHom^•(K, I)`. -/
def ofHomSections : ((homComplex Rc K I).X 0).sections :=
  PresheafOfModules.sectionsMk
    (fun U ↦ RingedSite.ofHomSection (ringedSite Rc) κ U.unop)
    (fun {_ _} f ↦ RingedSite.ofHomSection_restrict (ringedSite Rc) κ f.unop)

/-- `κ`, as a morphism from the unit sheaf of modules into the degree-zero term of
`SheafHom^•(K, I)`. -/
def ofHomMor : _root_.SheafOfModules.unit (structureSheaf Rc) ⟶ (homComplex Rc K I).X 0 :=
  ((homComplex Rc K I).X 0).unitHomEquiv.symm (ofHomSections Rc K I κ)

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- On every object `U` of the site, `ofHomMor` sends the section `1` of the structure sheaf to
the section of `κ` over `U`. -/
theorem ofHomMor_val_app_one (U : (Opens ↥X)ᵒᵖ) :
    (ofHomMor Rc K I κ).val.app U (1 : (structureSheaf Rc).obj.obj U) =
      RingedSite.ofHomSection (ringedSite Rc) κ U.unop :=
  congrFun (congrArg Subtype.val
    (((homComplex Rc K I).X 0).unitHomEquiv.apply_symm_apply (ofHomSections Rc K I κ))) U

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The morphism named by `κ` is killed by the differential: the section of `κ` is a cocycle. -/
theorem ofHomMor_comp_d : ofHomMor Rc K I κ ≫ (homComplex Rc K I).d 0 1 = 0 := by
  refine ((homComplex Rc K I).X 1).unitHomEquiv.injective ?_
  refine PresheafOfModules.sections_ext _ _ fun U ↦ ?_
  change ((homComplex Rc K I).d 0 1).val.app U
    ((ofHomMor Rc K I κ).val.app U (1 : (structureSheaf Rc).obj.obj U)) = _
  rw [ofHomMor_val_app_one]
  exact RingedSite.d_ofHomSection _ _ _

/-- The morphism `κ` as a cocycle of degree zero of `SheafHom^•(K, I)`. -/
def ofHomCycle : _root_.SheafOfModules.unit (structureSheaf Rc) ⟶ (homComplex Rc K I).cycles 0 :=
  (homComplex Rc K I).liftCycles (ofHomMor Rc K I κ) 1 (by simp) (ofHomMor_comp_d Rc K I κ)

/-- The value of the cocycle `ofHomCycle` at the section `1` over `U` is the restriction of `κ` to
`U`. -/
theorem iCycles_ofHomCycle (U : (Opens ↥X)ᵒᵖ) :
    (((homComplex Rc K I).iCycles 0).val.app U)
        ((ofHomCycle Rc K I κ).val.app U (1 : (structureSheaf Rc).obj.obj U)) =
      RingedSite.ofHomSection (ringedSite Rc) κ U.unop :=
  (congrArg (fun z ↦ (_root_.SheafOfModules.Hom.val z).app U
      (1 : (structureSheaf Rc).obj.obj U))
    ((homComplex Rc K I).liftCycles_i (ofHomMor Rc K I κ) 1 (by simp)
      (ofHomMor_comp_d Rc K I κ))).trans (ofHomMor_val_app_one Rc K I κ U)

/-- The class of `κ` in `H⁰(SheafHom^•(K, I))`. -/
def homologyClassOfHom : ((homComplex Rc K I).homology 0).sections :=
  ((homComplex Rc K I).homology 0).unitHomEquiv
    (ofHomCycle Rc K I κ ≫ (homComplex Rc K I).homologyπ 0)

/-- The class of `κ` is the class of its cocycle, on every object of the site. -/
theorem homologyClassOfHom_eval (U : (Opens ↥X)ᵒᵖ) :
    (homologyClassOfHom Rc K I κ).val U =
      (((homComplex Rc K I).homologyπ 0).val.app U)
        ((ofHomCycle Rc K I κ).val.app U (1 : (structureSheaf Rc).obj.obj U)) :=
  rfl

/-! ### The two comparison maps -/

/-- The morphism `SheafHom^•(I, I) ⟶ SheafHom^•(K, I)` of composition with `κ` on the source. It is
reducible since it only abbreviates an induced morphism. -/
abbrev sourceComparison : homComplex Rc I I ⟶ homComplex Rc K I :=
  RingedSite.homMap (ringedSite Rc) κ (𝟙 I)

/-- The morphism `SheafHom^•(K, K) ⟶ SheafHom^•(K, I)` of composition with `κ` on the target. It is
reducible since it only abbreviates an induced morphism. -/
abbrev targetComparison : homComplex Rc K K ⟶ homComplex Rc K I :=
  RingedSite.homMap (ringedSite Rc) (𝟙 K) κ

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Composition with `κ` on the source commutes with composition on the target, on homogeneous local
sections. -/
theorem compositionSection_sourceComparison (U : Opens ↥X) (p q : ℤ)
    (β : ((homComplex Rc I I).X p).val.obj (op U))
    (γ : ((homComplex Rc I I).X q).val.obj (op U)) :
    RingedSite.compositionSection (ringedSite Rc) U p q (p + q) rfl β
        (((sourceComparison Rc K I κ).f q).val.app (op U) γ) =
      ((sourceComparison Rc K I κ).f (p + q)).val.app (op U)
        (RingedSite.compositionSection (ringedSite Rc) U p q (p + q) rfl β γ) := by
  have h := RingedSite.compositionSection_homMap (ringedSite Rc) κ (𝟙 I) (𝟙 I) U p q β γ
  rw [RingedSite.homMap_id] at h
  simpa using h

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Composition with `κ` on the target commutes with composition on the source, on homogeneous local
sections. -/
theorem compositionSection_targetComparison (U : Opens ↥X) (p q : ℤ)
    (β : ((homComplex Rc K K).X p).val.obj (op U))
    (γ : ((homComplex Rc K K).X q).val.obj (op U)) :
    RingedSite.compositionSection (ringedSite Rc) U p q (p + q) rfl
        (((targetComparison Rc K I κ).f p).val.app (op U) β) γ =
      ((targetComparison Rc K I κ).f (p + q)).val.app (op U)
        (RingedSite.compositionSection (ringedSite Rc) U p q (p + q) rfl β γ) := by
  have h := RingedSite.compositionSection_homMap (ringedSite Rc) (𝟙 K) (𝟙 K) κ U p q β γ
  rw [RingedSite.homMap_id] at h
  simpa using h

/-! ### Multiplicativity -/

/-- Composition with `κ` on the source is linear for the left action, on classes of cocycles. -/
theorem homologyMap_sourceComparison_homologyMul_of_cycles (i j : ℤ) (W : Opens ↥X)
    (m₁ : ((homComplex Rc I I).cycles i).val.obj (op W))
    (m₂ : ((homComplex Rc I I).cycles j).val.obj (op W)) :
    (HomologicalComplex.homologyMap (sourceComparison Rc K I κ) (i + j)).val.app (op W)
        ((homologyMul Rc I I I i j).app (op W)
          (((homComplex Rc I I).homologyπ i).val.app (op W) m₁)
          (((homComplex Rc I I).homologyπ j).val.app (op W) m₂)) =
      (homologyMul Rc K I I i j).app (op W)
        (((homComplex Rc I I).homologyπ i).val.app (op W) m₁)
        ((HomologicalComplex.homologyMap (sourceComparison Rc K I κ) j).val.app (op W)
          (((homComplex Rc I I).homologyπ j).val.app (op W) m₂)) := by
  rw [homologyMul_app_homologyπ, homologyMap_homologyπ_app, homologyMap_homologyπ_app,
    homologyMul_app_homologyπ]
  refine homologyπ_app_congr Rc _ _ _ _ _ ?_
  rw [iCycles_cyclesMap_app, iCycles_cycleComposition_pureSection,
    iCycles_cycleComposition_pureSection, iCycles_cyclesMap_app,
    compositionSection_sourceComparison]

/-- Composition with `κ` on the target is linear for the right action, on classes of cocycles. -/
theorem homologyMap_targetComparison_homologyMul_of_cycles (i j : ℤ) (W : Opens ↥X)
    (m₁ : ((homComplex Rc K K).cycles i).val.obj (op W))
    (m₂ : ((homComplex Rc K K).cycles j).val.obj (op W)) :
    (HomologicalComplex.homologyMap (targetComparison Rc K I κ) (i + j)).val.app (op W)
        ((homologyMul Rc K K K i j).app (op W)
          (((homComplex Rc K K).homologyπ i).val.app (op W) m₁)
          (((homComplex Rc K K).homologyπ j).val.app (op W) m₂)) =
      (homologyMul Rc K K I i j).app (op W)
        ((HomologicalComplex.homologyMap (targetComparison Rc K I κ) i).val.app (op W)
          (((homComplex Rc K K).homologyπ i).val.app (op W) m₁))
        (((homComplex Rc K K).homologyπ j).val.app (op W) m₂) := by
  rw [homologyMul_app_homologyπ, homologyMap_homologyπ_app, homologyMap_homologyπ_app,
    homologyMul_app_homologyπ]
  refine homologyπ_app_congr Rc _ _ _ _ _ ?_
  rw [iCycles_cyclesMap_app, iCycles_cycleComposition_pureSection,
    iCycles_cycleComposition_pureSection, iCycles_cyclesMap_app,
    compositionSection_targetComparison]

/-- Let `s` be the morphism on cohomology of composition with `κ` on the source. Then
`s(a · b) = a · s(b)` for classes `a`, `b` in the cohomology of `SheafHom^•(I, I)`. -/
theorem homologyMap_sourceComparison_homologyMul (i j : ℤ) (V : (Opens ↥X)ᵒᵖ)
    (x : ((homComplex Rc I I).homology i).val.obj V)
    (y : ((homComplex Rc I I).homology j).val.obj V) :
    (HomologicalComplex.homologyMap (sourceComparison Rc K I κ) (i + j)).val.app V
        ((homologyMul Rc I I I i j).app V x y) =
      (homologyMul Rc K I I i j).app V x
        ((HomologicalComplex.homologyMap (sourceComparison Rc K I κ) j).val.app V y) := by
  refine eq_of_forall_homologyπ_lift₂ Rc _ _
    (((homComplex Rc K I).homology (i + j)).isSheaf.isSeparated) i j x y _ _ ?_
  intro W f m₁ m₂ hm₁ hm₂
  rw [← PresheafOfModules.naturality_apply, _root_.DCAG.BilinearMap.naturality,
    _root_.DCAG.BilinearMap.naturality, ← PresheafOfModules.naturality_apply, ← hm₁, ← hm₂]
  exact homologyMap_sourceComparison_homologyMul_of_cycles Rc K I κ i j W.unop m₁ m₂

/-- Let `t` be the morphism on cohomology of composition with `κ` on the target. Then
`t(a · b) = t(a) · b` for classes `a`, `b` in the cohomology of `SheafHom^•(K, K)`. -/
theorem homologyMap_targetComparison_homologyMul (i j : ℤ) (V : (Opens ↥X)ᵒᵖ)
    (x : ((homComplex Rc K K).homology i).val.obj V)
    (y : ((homComplex Rc K K).homology j).val.obj V) :
    (HomologicalComplex.homologyMap (targetComparison Rc K I κ) (i + j)).val.app V
        ((homologyMul Rc K K K i j).app V x y) =
      (homologyMul Rc K K I i j).app V
        ((HomologicalComplex.homologyMap (targetComparison Rc K I κ) i).val.app V x) y := by
  refine eq_of_forall_homologyπ_lift₂ Rc _ _
    (((homComplex Rc K I).homology (i + j)).isSheaf.isSeparated) i j x y _ _ ?_
  intro W f m₁ m₂ hm₁ hm₂
  rw [← PresheafOfModules.naturality_apply, _root_.DCAG.BilinearMap.naturality,
    _root_.DCAG.BilinearMap.naturality, ← PresheafOfModules.naturality_apply, ← hm₁, ← hm₂]
  exact homologyMap_targetComparison_homologyMul_of_cycles Rc K I κ i j W.unop m₁ m₂

/-! ### Unitality -/

/-- Composition with `κ` on the source sends the unit to the class of `κ`. -/
theorem homologyMap_sourceComparison_homologyOne (V : (Opens ↥X)ᵒᵖ) :
    (HomologicalComplex.homologyMap (sourceComparison Rc K I κ) 0).val.app V
        ((homologyOne Rc I).val V) = (homologyClassOfHom Rc K I κ).val V := by
  rw [homologyOne_eval, homologyMap_homologyπ_app, homologyClassOfHom_eval]
  refine homologyπ_app_congr Rc _ _ _ _ _ ?_
  rw [iCycles_cyclesMap_app, iCycles_oneCycle, iCycles_ofHomCycle]
  exact RingedSite.homMap_idSection_precomp (ringedSite Rc) κ V.unop

/-- Composition with `κ` on the target sends the unit to the class of `κ`. -/
theorem homologyMap_targetComparison_homologyOne (V : (Opens ↥X)ᵒᵖ) :
    (HomologicalComplex.homologyMap (targetComparison Rc K I κ) 0).val.app V
        ((homologyOne Rc K).val V) = (homologyClassOfHom Rc K I κ).val V := by
  rw [homologyOne_eval, homologyMap_homologyπ_app, homologyClassOfHom_eval]
  refine homologyπ_app_congr Rc _ _ _ _ _ ?_
  rw [iCycles_cyclesMap_app, iCycles_oneCycle, iCycles_ofHomCycle]
  exact RingedSite.homMap_idSection_postcomp (ringedSite Rc) κ V.unop

/-! ### Each comparison map is multiplication by the class of `κ` -/

/-- Right multiplication with the class of `κ` is composition with `κ` on the source, on a class of
a cocycle. -/
theorem homologyMul_homologyClassOfHom_of_cycles (i : ℤ) (W : Opens ↥X)
    (m : ((homComplex Rc I I).cycles i).val.obj (op W)) :
    _root_.SheafOfModules.castHom
        (fun d ↦ (homComplex Rc K I).homology d) (add_zero i) (op W)
        ((homologyMul Rc K I I i 0).app (op W)
          (((homComplex Rc I I).homologyπ i).val.app (op W) m)
          ((homologyClassOfHom Rc K I κ).val (op W))) =
      (HomologicalComplex.homologyMap (sourceComparison Rc K I κ) i).val.app (op W)
        (((homComplex Rc I I).homologyπ i).val.app (op W) m) := by
  rw [homologyClassOfHom_eval, homologyMul_app_homologyπ, castHom_homologyπ,
    homologyMap_homologyπ_app]
  refine congrArg (fun w ↦ ((homComplex Rc K I).homologyπ i).val.app (op W) w) ?_
  refine injective_app_of_mono ((homComplex Rc K I).iCycles i) (op W) ?_
  rw [castHom_iCycles, iCycles_cycleComposition_pureSection, iCycles_ofHomCycle,
    castHom_compositionSection Rc K I I i 0 (i + 0) i rfl (add_zero i) (add_zero i) W,
    iCycles_cyclesMap_app]
  exact RingedSite.compositionSection_ofHomSection (ringedSite Rc) κ I W i _

/-- Left multiplication with the class of `κ` is composition with `κ` on the target, on a class of a
cocycle. -/
theorem homologyClassOfHom_homologyMul_of_cycles (j : ℤ) (W : Opens ↥X)
    (m : ((homComplex Rc K K).cycles j).val.obj (op W)) :
    _root_.SheafOfModules.castHom
        (fun d ↦ (homComplex Rc K I).homology d) (zero_add j) (op W)
        ((homologyMul Rc K K I 0 j).app (op W)
          ((homologyClassOfHom Rc K I κ).val (op W))
          (((homComplex Rc K K).homologyπ j).val.app (op W) m)) =
      (HomologicalComplex.homologyMap (targetComparison Rc K I κ) j).val.app (op W)
        (((homComplex Rc K K).homologyπ j).val.app (op W) m) := by
  rw [homologyClassOfHom_eval, homologyMul_app_homologyπ, castHom_homologyπ,
    homologyMap_homologyπ_app]
  refine congrArg (fun w ↦ ((homComplex Rc K I).homologyπ j).val.app (op W) w) ?_
  refine injective_app_of_mono ((homComplex Rc K I).iCycles j) (op W) ?_
  rw [castHom_iCycles, iCycles_cycleComposition_pureSection, iCycles_ofHomCycle,
    castHom_compositionSection Rc K K I 0 j (0 + j) j rfl (zero_add j) (zero_add j) W,
    iCycles_cyclesMap_app]
  exact RingedSite.ofHomSection_compositionSection (ringedSite Rc) κ K W j _

/-- Right multiplication with the class of `κ` is composition with `κ` on the source. -/
theorem homologyMul_homologyClassOfHom (i : ℤ) (V : (Opens ↥X)ᵒᵖ)
    (x : ((homComplex Rc I I).homology i).val.obj V) :
    _root_.SheafOfModules.castHom
        (fun d ↦ (homComplex Rc K I).homology d) (add_zero i) V
        ((homologyMul Rc K I I i 0).app V x ((homologyClassOfHom Rc K I κ).val V)) =
      (HomologicalComplex.homologyMap (sourceComparison Rc K I κ) i).val.app V x := by
  refine eq_of_forall_homologyπ_lift Rc _
    (((homComplex Rc K I).homology i).isSheaf.isSeparated) i x _ _ ?_
  intro W f m hm
  refine (castHom_map Rc (fun d ↦ (homComplex Rc K I).homology d) (add_zero i) f _).trans
    ((congrArg (fun w ↦ _root_.SheafOfModules.castHom
        (fun d ↦ (homComplex Rc K I).homology d) (add_zero i) W w)
      ((homologyMul Rc K I I i 0).naturality f x
        ((homologyClassOfHom Rc K I κ).val V))).trans ?_)
  rw [PresheafOfModules.sections_property (homologyClassOfHom Rc K I κ) f,
    ← PresheafOfModules.naturality_apply, ← hm]
  exact homologyMul_homologyClassOfHom_of_cycles Rc K I κ i W.unop m

/-- Left multiplication with the class of `κ` is composition with `κ` on the target. -/
theorem homologyClassOfHom_homologyMul (j : ℤ) (V : (Opens ↥X)ᵒᵖ)
    (y : ((homComplex Rc K K).homology j).val.obj V) :
    _root_.SheafOfModules.castHom
        (fun d ↦ (homComplex Rc K I).homology d) (zero_add j) V
        ((homologyMul Rc K K I 0 j).app V ((homologyClassOfHom Rc K I κ).val V) y) =
      (HomologicalComplex.homologyMap (targetComparison Rc K I κ) j).val.app V y := by
  refine eq_of_forall_homologyπ_lift Rc _
    (((homComplex Rc K I).homology j).isSheaf.isSeparated) j y _ _ ?_
  intro W f m hm
  refine (castHom_map Rc (fun d ↦ (homComplex Rc K I).homology d) (zero_add j) f _).trans
    ((congrArg (fun w ↦ _root_.SheafOfModules.castHom
        (fun d ↦ (homComplex Rc K I).homology d) (zero_add j) W w)
      ((homologyMul Rc K K I 0 j).naturality f
        ((homologyClassOfHom Rc K I κ).val V) y)).trans ?_)
  rw [PresheafOfModules.sections_property (homologyClassOfHom Rc K I κ) f,
    ← PresheafOfModules.naturality_apply, ← hm]
  exact homologyClassOfHom_homologyMul_of_cycles Rc K I κ j W.unop m

/-! ### Quasi-isomorphy of the two comparison maps -/

/-- If `κ` is a quasi-isomorphism and `I` is K-injective, then composition with `κ` on the source is
a quasi-isomorphism. -/
theorem quasiIso_sourceComparison [QuasiIso κ] [I.IsKInjective] :
    QuasiIso (sourceComparison Rc K I κ) :=
  RingedSite.homMap_quasiIso (ringedSite Rc) (𝟙 I) κ

/-- If `κ` is a quasi-isomorphism and `K` has finitely many nonzero terms, all direct summands of
finite free modules, then composition with `κ` on the target is a quasi-isomorphism. -/
theorem quasiIso_targetComparison [QuasiIso κ]
    (hbdd : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hterm : ∀ i, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (K.X i)) :
    QuasiIso (targetComparison Rc K I κ) :=
  RingedSite.homMap_quasiIso_of_isFiniteFreeSummand (ringedSite Rc) κ K hbdd hterm

end Comparison

end DCAG.SheafOfModules

end

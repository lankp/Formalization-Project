/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulContractionClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulStrictPerfection
public import Preliminaries.CohomologyOfSheaves.InternalHom.HomComplexCohomologyProduct
public import Preliminaries.SheavesOfModules.ContractionCocycle

/-!
# Coordinate contractions as degree-one classes of the self-Ext algebra

Let `(X, O♯)` be a ringed space, `φ : (O♯)ʳ ⟶ O♯` a morphism of sheaves of modules and `K` a Koszul
complex of `φ`, read as a cochain complex. The contraction `δⱼ` by the `j`-th coordinate functional
anticommutes with the differential of `K`, so it is a degree-one cocycle of `SheafHom^•(K, K)`. Its
classes satisfy `[δⱼ] [δₖ] + [δₖ] [δⱼ] = 0` and `[δⱼ]² = 0`; every `O♯`-linear combination of them
has square zero.

## Main definitions

* `DCAG.RegularSequence.KoszulChainData.contractionSection`: `δⱼ` as a local section of the
  degree-one term of `SheafHom^•(K, K)`.
* `DCAG.RegularSequence.KoszulChainData.contractionCycle`: `δⱼ` as a global cocycle.
* `DCAG.RegularSequence.KoszulChainData.contractionClassOn`,
  `DCAG.RegularSequence.KoszulChainData.contractionClass`: its class, over an open set and globally.

## Main results

* `DCAG.RegularSequence.KoszulChainData.homologyMul_contractionClass_self`,
  `DCAG.RegularSequence.KoszulChainData.homologyMul_contractionClass_add_swap`: the two relations.
* `DCAG.RegularSequence.KoszulChainData.homologyMul_contraction_combination`: a linear combination
  of the classes has square zero.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex CochainComplex.HomComplex
open DCAG.ChainComplex DCAG.SheafOfModules

universe u

namespace DCAG.RegularSequence.KoszulChainData

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}
  (K : KoszulChainData.{u, u, u} A φ)

/-- The internal Hom complex of the Koszul cochain complex into itself. -/
noncomputable abbrev endHom :
    RingedSite.SheafHomComplex (ringedSite Rc) (cochain Rc K) (cochain Rc K) :=
  RingedSite.sheafHomComplex (ringedSite Rc) (cochain Rc K) (cochain Rc K)

/-- The degree-one cochain of the contraction `δⱼ` over an open set `U`: from degree `p` to degree
`p + 1` it is the restriction to `U` of the contraction from exterior degree `-p` to `-p - 1`. -/
noncomputable def contractionCochain (j : ULift.{u} (Fin r)) (U : Opens ↥X) :
    Cochain (RingedSite.restrictComplex (ringedSite Rc) (cochain Rc K) U)
      (RingedSite.restrictComplex (ringedSite Rc) (cochain Rc K) U) 1 :=
  Cochain.mk fun p q hpq ↦
    SheafOfModules.Hom.over (K.coordKoszulD j (show -q + 1 = -p by lia)) U

/-- The contraction `δⱼ` as a local section over `U` of the degree-one term of `SheafHom^•(K, K)`.
-/
noncomputable def contractionSection (j : ULift.{u} (Fin r)) (U : Opens ↥X) :
    ((endComplex Rc (cochain Rc K)).X 1).val.obj (op U) :=
  ((endHom Rc K).sectionsEquiv U 1).symm (contractionCochain Rc K j U)

/-- The cochain named by the contraction section is the contraction cochain. -/
theorem sectionsEquiv_contractionSection (j : ULift.{u} (Fin r)) (U : Opens ↥X) :
    (endHom Rc K).sectionsEquiv U 1 (contractionSection Rc K j U) =
      contractionCochain Rc K j U :=
  ((endHom Rc K).sectionsEquiv U 1).apply_symm_apply _

/-- The contraction section, evaluated on a section of a term of `K`, is the contraction of that
section. -/
theorem applyHomSectionOver_contractionSection (j : ULift.{u} (Fin r)) (U V : Opens ↥X)
    (i : V ⟶ U) (p q : ℤ) (hpq : p + 1 = q)
    (x : ((cochain Rc K).X p).val.obj (op V)) :
    RingedSite.applyHomSectionOver (ringedSite Rc) (endHom Rc K) U V i 1 p q hpq
        (contractionSection Rc K j U) x =
      (K.coordKoszulD j (show -q + 1 = -p by lia)).val.app (op V) x := by
  change (((endHom Rc K).sectionsEquiv U 1 (contractionSection Rc K j U)).v p q hpq).val.app
      (op (Over.mk i)) x = _
  exact congrArg (fun z ↦ (z.v p q hpq).val.app (op (Over.mk i)) x)
    (sectionsEquiv_contractionSection Rc K j U)

/-- The contraction sections are compatible with restriction. -/
theorem contractionSection_restrict (j : ULift.{u} (Fin r)) {U V : Opens ↥X} (g : V ⟶ U) :
    ((endComplex Rc (cochain Rc K)).X 1).val.map g.op (contractionSection Rc K j U) =
      contractionSection Rc K j V := by
  refine RingedSite.homSection_ext (ringedSite Rc) (endHom Rc K) V 1 ?_
  intro p q hpq W i x
  exact (RingedSite.applyHomSectionOver_restrict_comp (ringedSite Rc) (endHom Rc K)
    U V W g i 1 p q hpq (contractionSection Rc K j U) x).symm.trans
      ((applyHomSectionOver_contractionSection Rc K j U W (i ≫ g) p q hpq x).trans
        (applyHomSectionOver_contractionSection Rc K j V W i p q hpq x).symm)

/-- The contraction section is a cocycle. -/
theorem d_contractionSection (j : ULift.{u} (Fin r)) (U : Opens ↥X) :
    ((endComplex Rc (cochain Rc K)).d 1 2).val.app (op U) (contractionSection Rc K j U) = 0 := by
  refine ((endHom Rc K).sectionsEquiv U 2).injective ?_
  rw [(endHom Rc K).sectionsEquiv_d U 1 2 (contractionSection Rc K j U),
    sectionsEquiv_contractionSection, map_zero]
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  obtain rfl : q = p + 2 := by lia
  rw [δ_v 1 2 rfl _ p (p + 2) (by lia) (p + 1) (p + 1) (by lia) rfl, Cochain.zero_v]
  have h2 : (2 : ℤ).negOnePow = 1 := by decide
  have key : K.coordKoszulD j (show -(p + 1) + 1 = -p by lia)
        ≫ K.chain.d (-(p + 1)) (-(p + 2))
      + K.chain.d (-p) (-(p + 1)) ≫ K.coordKoszulD j (show -(p + 2) + 1 = -(p + 1) by lia)
      = 0 := by
    rw [K.coordKoszulD_comp_chain_d_comm j (show -(p + 1) + 1 = -p by lia)
      (show -(p + 2) + 1 = -(p + 1) by lia), neg_add_cancel]
  simp only [h2, one_smul]
  exact congrArg
    (fun z ↦ (SheafOfModules.overFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Rc).O) U).map z) key

/-- The contraction `δⱼ` as a global section of the degree-one term of `SheafHom^•(K, K)`. -/
noncomputable def contractionSections (j : ULift.{u} (Fin r)) :
    ((endComplex Rc (cochain Rc K)).X 1).sections :=
  PresheafOfModules.sectionsMk (fun U ↦ contractionSection Rc K j U.unop)
    (fun {_ _} f ↦ contractionSection_restrict Rc K j f.unop)

/-- The contraction `δⱼ` as a morphism from the unit sheaf of modules to the degree-one term of
`SheafHom^•(K, K)`. -/
noncomputable def contractionMor (j : ULift.{u} (Fin r)) :
    SheafOfModules.unit ((Tensor.ringSheaf (ringedSite Rc).O)) ⟶
      (endComplex Rc (cochain Rc K)).X 1 :=
  ((endComplex Rc (cochain Rc K)).X 1).unitHomEquiv.symm (contractionSections Rc K j)

/-- The morphism of the contraction takes the unit section to the contraction section. -/
theorem contractionMor_val_app_one (j : ULift.{u} (Fin r)) (U : (Opens ↥X)ᵒᵖ) :
    (contractionMor Rc K j).val.app U (1 : ((Tensor.ringSheaf (ringedSite Rc).O)).obj.obj U) =
      contractionSection Rc K j U.unop :=
  congrFun (congrArg Subtype.val
    (((endComplex Rc (cochain Rc K)).X 1).unitHomEquiv.apply_symm_apply
      (contractionSections Rc K j))) U

/-- The morphism of the contraction composed with the differential is zero. -/
theorem contractionMor_comp_d (j : ULift.{u} (Fin r)) :
    contractionMor Rc K j ≫ (endComplex Rc (cochain Rc K)).d 1 2 = 0 := by
  refine ((endComplex Rc (cochain Rc K)).X 2).unitHomEquiv.injective ?_
  refine PresheafOfModules.sections_ext _ _ fun U ↦ ?_
  change ((endComplex Rc (cochain Rc K)).d 1 2).val.app U
    ((contractionMor Rc K j).val.app U (1 : ((Tensor.ringSheaf (ringedSite Rc).O)).obj.obj U)) = _
  exact (congrArg (((endComplex Rc (cochain Rc K)).d 1 2).val.app U)
    (contractionMor_val_app_one Rc K j U)).trans (d_contractionSection Rc K j U.unop)

/-- The contraction `δⱼ` as a global degree-one cocycle of `SheafHom^•(K, K)`, a morphism from the
unit sheaf of modules to the cycles. -/
noncomputable def contractionCycle (j : ULift.{u} (Fin r)) :
    SheafOfModules.unit ((Tensor.ringSheaf (ringedSite Rc).O)) ⟶
      (endComplex Rc (cochain Rc K)).cycles 1 :=
  (endComplex Rc (cochain Rc K)).liftCycles (contractionMor Rc K j) 2 (by simp)
    (contractionMor_comp_d Rc K j)

/-- The cycle of the contraction is, inside the complex, the contraction section. -/
theorem iCycles_contractionCycle (j : ULift.{u} (Fin r)) (U : (Opens ↥X)ᵒᵖ) :
    (((endComplex Rc (cochain Rc K)).iCycles 1).val.app U)
        ((contractionCycle Rc K j).val.app U
          (1 : ((Tensor.ringSheaf (ringedSite Rc).O)).obj.obj U)) =
      contractionSection Rc K j U.unop :=
  (congrArg (fun z ↦ (SheafOfModules.Hom.val z).app U
      (1 : ((Tensor.ringSheaf (ringedSite Rc).O)).obj.obj U))
    ((endComplex Rc (cochain Rc K)).liftCycles_i (contractionMor Rc K j) 2 (by simp)
      (contractionMor_comp_d Rc K j))).trans (contractionMor_val_app_one Rc K j U)

/-- The cohomology class of the contraction `δⱼ`, as a local section of `H¹(SheafHom(K, K))` over an
open set. -/
noncomputable def contractionClassOn (j : ULift.{u} (Fin r)) (U : (Opens ↥X)ᵒᵖ) :
    ((endComplex Rc (cochain Rc K)).homology 1).val.obj U :=
  (((endComplex Rc (cochain Rc K)).homologyπ 1).val.app U)
    ((contractionCycle Rc K j).val.app U (1 : ((Tensor.ringSheaf (ringedSite Rc).O)).obj.obj U))

/-- The cohomology class of the contraction `δⱼ`, as a global section of `H¹(SheafHom(K, K))`. -/
noncomputable def contractionClass (j : ULift.{u} (Fin r)) :
    ((endComplex Rc (cochain Rc K)).homology 1).sections :=
  ((endComplex Rc (cochain Rc K)).homology 1).unitHomEquiv
    (contractionCycle Rc K j ≫ (endComplex Rc (cochain Rc K)).homologyπ 1)

/-- The components of the composite of two contraction sections are the composites of the
components. -/
private theorem sectionsEquiv_compositionSection_contraction_v (j k : ULift.{u} (Fin r))
    (U : Opens ↥X) (p : ℤ) :
    (((endHom Rc K).sectionsEquiv U 2) (RingedSite.compositionSection (ringedSite Rc) U 1 1 2 rfl
        (contractionSection Rc K j U) (contractionSection Rc K k U))).v p (p + 2) rfl =
      (SheafOfModules.overFunctor
        (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Rc).O) U).map
        (K.coordKoszulD k (show -(p + 1) + 1 = -p by lia) ≫
          K.coordKoszulD j (show -(p + 2) + 1 = -(p + 1) by lia)) := by
  refine (congrArg (fun z ↦ z.v p (p + 2) rfl) (RingedSite.compositionSection_cochain
    (ringedSite Rc) U 1 1 2 rfl (contractionSection Rc K j U)
      (contractionSection Rc K k U))).trans ?_
  refine (congrArg₂ (fun left right ↦
    (Cochain.comp left right (show (1 : ℤ) + 1 = 2 by lia)).v p (p + 2) rfl)
    (sectionsEquiv_contractionSection Rc K k U)
    (sectionsEquiv_contractionSection Rc K j U)).trans ?_
  exact Cochain.comp_v _ _ (show (1 : ℤ) + 1 = 2 by lia) p (p + 1) (p + 2) rfl (by lia)

/-- The composite of a contraction section with itself is zero. -/
theorem compositionSection_contraction_self (j : ULift.{u} (Fin r)) (U : Opens ↥X) :
    RingedSite.compositionSection (ringedSite Rc) U 1 1 2 rfl
        (contractionSection Rc K j U) (contractionSection Rc K j U) = 0 := by
  refine ((endHom Rc K).sectionsEquiv U 2).injective ?_
  refine Eq.trans ?_ (map_zero _).symm
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  obtain rfl : q = p + 2 := by lia
  rw [Cochain.zero_v]
  refine (sectionsEquiv_compositionSection_contraction_v Rc K j j U p).trans ?_
  exact congrArg (fun z ↦ (SheafOfModules.overFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Rc).O) U).map z)
    (K.coordKoszulD_comp_coordKoszulD_self j (show -(p + 1) + 1 = -p by lia)
      (show -(p + 2) + 1 = -(p + 1) by lia))

/-- The composites of two contraction sections in the two orders have sum zero. -/
theorem compositionSection_contraction_add_swap (j k : ULift.{u} (Fin r)) (U : Opens ↥X) :
    RingedSite.compositionSection (ringedSite Rc) U 1 1 2 rfl
        (contractionSection Rc K j U) (contractionSection Rc K k U) +
      RingedSite.compositionSection (ringedSite Rc) U 1 1 2 rfl
        (contractionSection Rc K k U) (contractionSection Rc K j U) = 0 := by
  refine ((endHom Rc K).sectionsEquiv U 2).injective ?_
  refine (map_add _ _ _).trans (Eq.trans ?_ (map_zero _).symm)
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  obtain rfl : q = p + 2 := by lia
  have key : K.coordKoszulD k (show -(p + 1) + 1 = -p by lia)
        ≫ K.coordKoszulD j (show -(p + 2) + 1 = -(p + 1) by lia)
      + K.coordKoszulD j (show -(p + 1) + 1 = -p by lia)
        ≫ K.coordKoszulD k (show -(p + 2) + 1 = -(p + 1) by lia) = 0 := by
    rw [K.coordKoszulD_comp_coordKoszulD_comm j k (show -(p + 1) + 1 = -p by lia)
      (show -(p + 2) + 1 = -(p + 1) by lia), neg_add_cancel]
  rw [Cochain.add_v, Cochain.zero_v]
  refine (congrArg₂ (fun left right ↦ left + right)
    (sectionsEquiv_compositionSection_contraction_v Rc K j k U p)
    (sectionsEquiv_compositionSection_contraction_v Rc K k j U p)).trans ?_
  exact congrArg (fun z ↦ (SheafOfModules.overFunctor
    (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Rc).O) U).map z) key

attribute [local instance] RingedSite.ringSheafSectionsCommRing

/-- The product of the classes of two contractions is the class of a cycle whose underlying
section is the composite of the two contraction sections. -/
private theorem exists_cycle_homologyMul_contractionClassOn (j k : ULift.{u} (Fin r))
    (W : Opens ↥X) :
    ∃ c : ((endComplex Rc (cochain Rc K)).cycles (1 + 1)).val.obj (op W),
      (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W)
          (contractionClassOn Rc K j (op W)) (contractionClassOn Rc K k (op W)) =
        ((endComplex Rc (cochain Rc K)).homologyπ (1 + 1)).val.app (op W) c ∧
      (((endComplex Rc (cochain Rc K)).iCycles (1 + 1)).val.app (op W)) c =
        RingedSite.compositionSection (ringedSite Rc) W 1 1 2 rfl
          (contractionSection Rc K j W) (contractionSection Rc K k W) :=
  ⟨_, homologyMul_app_homologyπ Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1 W _ _,
    (iCycles_cycleComposition_pureSection Rc (cochain Rc K) (cochain Rc K) (cochain Rc K)
      1 1 W _ _).trans (congrArg₂ (RingedSite.compositionSection (ringedSite Rc) W 1 1 2 rfl)
        (iCycles_contractionCycle Rc K j (op W)) (iCycles_contractionCycle Rc K k (op W)))⟩

/-- The square of the class of a contraction is zero. -/
theorem homologyMul_contractionClass_self (j : ULift.{u} (Fin r)) (W : Opens ↥X) :
    (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W)
        (contractionClassOn Rc K j (op W)) (contractionClassOn Rc K j (op W)) = 0 := by
  obtain ⟨c, hc, hic⟩ := exists_cycle_homologyMul_contractionClassOn Rc K j j W
  obtain rfl : c = 0 := injective_app_of_mono ((endComplex Rc (cochain Rc K)).iCycles (1 + 1))
    (op W) (hic.trans ((compositionSection_contraction_self Rc K j W).trans (map_zero _).symm))
  rw [hc, map_zero]

/-- The classes of two contractions anticommute. -/
theorem homologyMul_contractionClass_add_swap (j k : ULift.{u} (Fin r)) (W : Opens ↥X) :
    (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W)
        (contractionClassOn Rc K j (op W)) (contractionClassOn Rc K k (op W)) +
      (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W)
        (contractionClassOn Rc K k (op W)) (contractionClassOn Rc K j (op W)) = 0 := by
  obtain ⟨c, hc, hic⟩ := exists_cycle_homologyMul_contractionClassOn Rc K j k W
  obtain ⟨d, hd, hid⟩ := exists_cycle_homologyMul_contractionClassOn Rc K k j W
  have hcd : c + d = 0 := injective_app_of_mono ((endComplex Rc (cochain Rc K)).iCycles (1 + 1))
    (op W) ((map_add _ _ _).trans ((congrArg₂ (· + ·) hic hid).trans
      ((compositionSection_contraction_add_swap Rc K j k W).trans (map_zero _).symm)))
  rw [hc, hd, ← map_add, hcd, map_zero]

/-- The square of a linear combination of classes is a double sum over pairs of indices. -/
theorem homologyMul_sum_expand (W : Opens ↥X)
    (a : ULift.{u} (Fin r) → ((Tensor.ringSheaf (ringedSite Rc).O)).obj.obj (op W))
    (x : ULift.{u} (Fin r) → ((endComplex Rc (cochain Rc K)).homology 1).val.obj (op W)) :
    (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W)
        (∑ j, a j • x j) (∑ j, a j • x j)
      = ∑ jk : ULift.{u} (Fin r) × ULift.{u} (Fin r), (a jk.1 * a jk.2) •
          (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W)
            (x jk.1) (x jk.2) := by
  classical
  have hout : ∀ t : ((endComplex Rc (cochain Rc K)).homology 1).val.obj (op W),
      (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W)
          (∑ j, a j • x j) t
        = ∑ j, a j •
            (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W)
              (x j) t := fun t ↦ by
    rw [DFunLike.congr_fun (map_sum
      ((homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W))
      (fun j ↦ a j • x j) Finset.univ) t, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ ↦
      (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).map_smul_left _ _ _ _
  refine (hout _).trans ?_
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).map_smul_right,
    smul_smul]

/-- An `O♯`-linear combination of the classes of the coordinate contractions has square zero. -/
theorem homologyMul_contraction_combination (W : Opens ↥X)
    (a : ULift.{u} (Fin r) → ((Tensor.ringSheaf (ringedSite Rc).O)).obj.obj (op W)) :
    (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app (op W)
        (∑ j, a j • contractionClassOn Rc K j (op W))
        (∑ j, a j • contractionClassOn Rc K j (op W)) = 0 := by
  classical
  rw [homologyMul_sum_expand]
  refine Finset.sum_ninvolution Prod.swap ?_ ?_ (fun _ ↦ Finset.mem_univ _)
    (fun _ ↦ Prod.swap_swap _)
  · rintro ⟨j, k⟩
    rw [Prod.fst_swap, Prod.snd_swap, mul_comm (a k) (a j), ← smul_add,
      homologyMul_contractionClass_add_swap, smul_zero]
  · rintro ⟨j, k⟩ h he
    obtain rfl : k = j := congrArg Prod.fst he
    exact h (by rw [homologyMul_contractionClass_self, smul_zero])

end DCAG.RegularSequence.KoszulChainData

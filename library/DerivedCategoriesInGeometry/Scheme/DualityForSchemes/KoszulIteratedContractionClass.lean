/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulIteratedContractionClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulContractionClass
public import Preliminaries.SheavesOfModules.IteratedCoordinateContraction

/-!
# Products of contraction classes are iterated contractions

Let `(X, O♯)` be a ringed space, `φ : (O♯)ʳ ⟶ O♯` a morphism of sheaves of modules and `K` a Koszul
complex of `φ`, read as a cochain complex. For coordinates `j₀, …, j_{i-1}` the product `[δ_{j₀}] ⋯
[δ_{j_{i-1}}]` in the cohomology of `SheafHom^•(K, K)` is the class of the cocycle `δ_{j_{i-1}} ≫ ⋯
≫ δ_{j₀}`, in which the last coordinate contracts first.

## Main definitions

* `DCAG.RegularSequence.KoszulChainData.iteratedContractionSection`: the composite of the
  contraction sections, a local section of the degree-`i` term of `SheafHom^•(K, K)`.
* `DCAG.RegularSequence.KoszulChainData.iteratedContractionCycle`: the same as a global cocycle.
* `DCAG.RegularSequence.KoszulChainData.iteratedContractionClassOn`: its cohomology class over an
  open set.

## Main results

* `DCAG.RegularSequence.KoszulChainData.applyHomSectionOver_iteratedContractionSection`: the values
  of the composite.
* `DCAG.RegularSequence.KoszulChainData.d_iteratedContractionSection`: it is a cocycle.
* `DCAG.RegularSequence.KoszulChainData.homogeneousProd_contractionClassOn`: the product of the
  classes is the class of the composite.

## Implementation notes

The composite is indexed by `Fin (i + 1)`: an empty composite would be an identity between terms
whose degrees are equal only after a computation. The definitions `sheafCompose` and
`Tensor.ringSheaf` are made `implicit_reducible` in this file, so that rewriting identifies the two
forms of the sheaf of rings.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex CochainComplex.HomComplex
open DCAG.ChainComplex DCAG.SheafOfModules

universe u

attribute [local implicit_reducible] CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf

namespace DCAG.RegularSequence.KoszulChainData

/-! ### The ordered product of degree-one sections, peeled on the right -/

section Prod

universe v w a

/-- The product of `k + 1` degree-one local sections of a graded algebra is the product of the first
`k` with the last. -/
theorem homogeneousProd_succ_right {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    {Pc : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
    (B : DCAG.GradedAlgebra Pc) (Y : Cᵒᵖ) (k : ℕ) (z : Fin (k + 1) → (Pc 1).obj Y) :
    B.homogeneousProd Y (k + 1) z =
      (B.mul (k : ℤ) 1).app Y (B.homogeneousProd Y k fun l ↦ z l.castSucc)
        (z (Fin.last k)) :=
  rfl

end Prod

/-! ### The iterated contraction between named degrees -/

section Named

universe v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras J
    (SheafOfModules.free (R := toRingCat J Osharp) ι)}
  {g : SheafOfModules.free (R := toRingCat J Osharp) ι ⟶
    SheafOfModules.unit (toRingCat J Osharp)} (K : KoszulChainData A g)

/-- The composite of one coordinate contraction is that contraction. -/
theorem tupleCoordKoszulDOf_one (f : Fin 1 → ι) {p q : ℤ} (h : q + ((1 : ℕ) : ℤ) = p) :
    K.tupleCoordKoszulDOf 1 f h = K.coordKoszulD (f 0) (show q + 1 = p by lia) := by
  obtain rfl : q = p - 1 := by lia
  rw [K.tupleCoordKoszulDOf_succ 0 f h]
  simp only [K.tupleCoordKoszulDOf_zero, eqToHom_refl, Category.comp_id]

/-- The composite along the reversed tuple of one entry is the contraction of that entry. -/
theorem tupleCoordKoszulDOf_rev_one (f : Fin 1 → ι) {p q : ℤ} (h : q + ((1 : ℕ) : ℤ) = p) :
    K.tupleCoordKoszulDOf 1 (fun k ↦ f k.rev) h =
      K.coordKoszulD (f 0) (show q + 1 = p by lia) := by
  rw [tupleCoordKoszulDOf_one, show (0 : Fin 1).rev = 0 by decide]

/-- The composite of `i + 1` coordinate contractions is the first contraction followed by the
composite of the others, with the intermediate degree given by an equation. -/
theorem tupleCoordKoszulDOf_succ_of (i : ℕ) (f : Fin (i + 1) → ι) {p m q : ℤ} (hm : m + 1 = p)
    (hq : q + ((i : ℕ) : ℤ) = m) (h : q + ((i + 1 : ℕ) : ℤ) = p) :
    K.tupleCoordKoszulDOf (i + 1) f h =
      K.coordKoszulD (f 0) hm ≫ K.tupleCoordKoszulDOf i (fun k ↦ f k.succ) hq := by
  obtain rfl : m = p - 1 := by lia
  rfl

/-- The composite along the reversed tuple is the contraction of the last entry followed by the
composite along the reversed tuple of the others. -/
theorem tupleCoordKoszulDOf_rev_succ (i : ℕ) (f : Fin (i + 1) → ι) {p m q : ℤ} (hm : m + 1 = p)
    (hq : q + ((i : ℕ) : ℤ) = m) (h : q + ((i + 1 : ℕ) : ℤ) = p) :
    K.tupleCoordKoszulDOf (i + 1) (fun k ↦ f k.rev) h =
      K.coordKoszulD (f (Fin.last i)) hm ≫
        K.tupleCoordKoszulDOf i (fun k ↦ f k.rev.castSucc) hq := by
  rw [K.tupleCoordKoszulDOf_succ_of i _ hm hq h, Fin.rev_zero]
  simp only [Fin.rev_succ]

/-- Between the degrees `i` and `0` the two forms of the composite of `i` coordinate contractions
agree. -/
theorem tupleCoordKoszulDOf_eq_tupleCoordKoszulD :
    ∀ (i : ℕ) (f : Fin i → ι) (h : ((0 : ℕ) : ℤ) + ((i : ℕ) : ℤ) = ((i : ℕ) : ℤ)),
      K.tupleCoordKoszulDOf i f (p := ((i : ℕ) : ℤ)) (q := ((0 : ℕ) : ℤ)) h =
        K.tupleCoordKoszulD i f := by
  intro i
  induction i with
  | zero =>
      intro f h
      rw [K.tupleCoordKoszulDOf_zero (p := ((0 : ℕ) : ℤ)) (q := ((0 : ℕ) : ℤ)) f h,
        K.tupleCoordKoszulD_zero]
      exact eqToHom_refl _ _
  | succ i ih =>
      intro f h
      have h0 : ((0 : ℕ) : ℤ) + ((i : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by push_cast; ring
      rw [K.tupleCoordKoszulDOf_succ_of i f
          (show ((i : ℕ) : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; ring) h0,
        ih (fun k ↦ f k.succ) h0, K.tupleCoordKoszulD_succ]
      rfl

end Named

/-! ### The iterated contraction as a local section of the endomorphism complex -/

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}
  (K : KoszulChainData.{u, u, u} A φ)

/-- The composite of `i + 1` contraction sections, as a local section over an open set of the
degree-`(i + 1)` term of `SheafHom^•(K, K)`; the last entry of the tuple is applied first. -/
noncomputable def iteratedContractionSection :
    (i : ℕ) → (Fin (i + 1) → ULift.{u} (Fin r)) → (U : Opens ↥X) →
      ((endComplex Rc (cochain Rc K)).X ((i + 1 : ℕ) : ℤ)).val.obj (op U)
  | 0 => fun f U ↦ contractionSection Rc K (f 0) U
  | i + 1 => fun f U ↦
      RingedSite.compositionSection (ringedSite Rc) U ((i + 1 : ℕ) : ℤ) 1 ((i + 1 + 1 : ℕ) : ℤ)
        (by push_cast; ring) (iteratedContractionSection i (fun k ↦ f k.castSucc) U)
        (contractionSection Rc K (f (Fin.last (i + 1))) U)

/-- The composite of one contraction section is that section. -/
@[simp]
theorem iteratedContractionSection_zero (f : Fin 1 → ULift.{u} (Fin r)) (U : Opens ↥X) :
    iteratedContractionSection Rc K 0 f U = contractionSection Rc K (f 0) U := rfl

/-- The composite of `i + 2` contraction sections is the composite of the first `i + 1` with the
last. -/
@[simp]
theorem iteratedContractionSection_succ (i : ℕ) (f : Fin (i + 1 + 1) → ULift.{u} (Fin r))
    (U : Opens ↥X) :
    iteratedContractionSection Rc K (i + 1) f U =
      RingedSite.compositionSection (ringedSite Rc) U ((i + 1 : ℕ) : ℤ) 1 ((i + 1 + 1 : ℕ) : ℤ)
        (by push_cast; ring)
        (iteratedContractionSection Rc K i (fun k ↦ f k.castSucc) U)
        (contractionSection Rc K (f (Fin.last (i + 1))) U) := rfl

/-- The composite of contraction sections, evaluated on a section of a term of `K`, is the iterated
contraction of that section by the reversed tuple. -/
theorem applyHomSectionOver_iteratedContractionSection :
    ∀ (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r)) (U V : Opens ↥X) (g : V ⟶ U) (p q : ℤ)
      (hpq : p + ((i + 1 : ℕ) : ℤ) = q) (x : ((cochain Rc K).X p).val.obj (op V)),
      RingedSite.applyHomSectionOver (ringedSite Rc) (endHom Rc K) U V g ((i + 1 : ℕ) : ℤ) p q
          hpq (iteratedContractionSection Rc K i f U) x =
        (K.tupleCoordKoszulDOf (i + 1) (fun k ↦ f k.rev)
          (show -q + ((i + 1 : ℕ) : ℤ) = -p by lia)).val.app (op V) x := by
  intro i
  induction i with
  | zero =>
      intro f U V g p q hpq x
      exact (applyHomSectionOver_contractionSection Rc K (f 0) U V g p q (by lia) x).trans
        (congrArg (fun z : K.chain.X (-p) ⟶ K.chain.X (-q) ↦ z.val.app (op V) x)
          (K.tupleCoordKoszulDOf_rev_one f (show -q + ((1 : ℕ) : ℤ) = -p by lia)).symm)
  | succ i ih =>
      intro f U V g p q hpq x
      have h1 : p + 1 + ((i + 1 : ℕ) : ℤ) = q := by push_cast at hpq ⊢; lia
      have h2 : -(p + 1) + 1 = -p := by ring
      refine Eq.trans (RingedSite.compositionSection_applyOver (ringedSite Rc) U V g
        ((i + 1 : ℕ) : ℤ) 1 ((i + 1 + 1 : ℕ) : ℤ) p (p + 1) q (by push_cast; ring) rfl
        (by push_cast at hpq ⊢; lia)
        (iteratedContractionSection Rc K i (fun k ↦ f k.castSucc) U)
        (contractionSection Rc K (f (Fin.last (i + 1))) U) x) ?_
      refine Eq.trans (congrArg
        (fun y : ((cochain Rc K).X (p + 1)).val.obj (op V) ↦
          RingedSite.applyHomSectionOver (ringedSite Rc) (endHom Rc K) U V g
            ((i + 1 : ℕ) : ℤ) (p + 1) q h1
            (iteratedContractionSection Rc K i (fun k ↦ f k.castSucc) U) y)
        (applyHomSectionOver_contractionSection Rc K (f (Fin.last (i + 1))) U V g p (p + 1)
          rfl x)) ?_
      refine Eq.trans (ih (fun k ↦ f k.castSucc) U V g (p + 1) q h1
        ((K.coordKoszulD (f (Fin.last (i + 1))) h2).val.app (op V) x)) ?_
      exact congrArg (fun z : K.chain.X (-p) ⟶ K.chain.X (-q) ↦ z.val.app (op V) x)
        (K.tupleCoordKoszulDOf_rev_succ (i + 1) f h2 (by push_cast at hpq ⊢; lia)
          (by push_cast at hpq ⊢; lia)).symm

/-- The composites of contraction sections are compatible with restriction. -/
theorem iteratedContractionSection_restrict (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r))
    {U V : Opens ↥X} (g : V ⟶ U) :
    ((endComplex Rc (cochain Rc K)).X ((i + 1 : ℕ) : ℤ)).val.map g.op
        (iteratedContractionSection Rc K i f U) =
      iteratedContractionSection Rc K i f V := by
  refine RingedSite.homSection_ext (ringedSite Rc) (endHom Rc K) V ((i + 1 : ℕ) : ℤ) ?_
  intro p q hpq W j x
  rw [← RingedSite.applyHomSectionOver_restrict_comp,
    applyHomSectionOver_iteratedContractionSection,
    applyHomSectionOver_iteratedContractionSection]

/-! ### The iterated contraction as a cocycle, and its class -/

/-- Composing with the zero section on the left gives zero. -/
theorem compositionSection_zero_left (U : Opens ↥X) (p q n : ℤ) (hn : p + q = n)
    (γ : ((endComplex Rc (cochain Rc K)).X q).val.obj (op U)) :
    RingedSite.compositionSection (ringedSite Rc) U p q n hn
        (0 : ((endComplex Rc (cochain Rc K)).X p).val.obj (op U)) γ = 0 := by
  have hz := RingedSite.compositionSection_add_left (ringedSite Rc) U p q n hn
    (0 : ((endComplex Rc (cochain Rc K)).X p).val.obj (op U)) 0 γ
  rw [add_zero] at hz
  exact left_eq_add.mp hz

/-- Composing with the zero section on the right gives zero. -/
theorem compositionSection_zero_right (U : Opens ↥X) (p q n : ℤ) (hn : p + q = n)
    (β : ((endComplex Rc (cochain Rc K)).X p).val.obj (op U)) :
    RingedSite.compositionSection (ringedSite Rc) U p q n hn β
        (0 : ((endComplex Rc (cochain Rc K)).X q).val.obj (op U)) = 0 := by
  have hz := RingedSite.compositionSection_add_right (ringedSite Rc) U p q n hn β
    (0 : ((endComplex Rc (cochain Rc K)).X q).val.obj (op U)) 0
  rw [add_zero] at hz
  exact left_eq_add.mp hz

/-- The composite of contraction sections is a cocycle. -/
theorem d_iteratedContractionSection (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r))
    (U : Opens ↥X) :
    ((endComplex Rc (cochain Rc K)).d ((i + 1 : ℕ) : ℤ) (((i + 1 : ℕ) : ℤ) + 1)).val.app (op U)
        (iteratedContractionSection Rc K i f U) = 0 := by
  induction i with
  | zero => exact d_contractionSection Rc K (f 0) U
  | succ i ih =>
      refine Eq.trans (RingedSite.compositionSection_d (ringedSite Rc) U ((i + 1 : ℕ) : ℤ) 1
        ((i + 1 + 1 : ℕ) : ℤ) (((i + 1 + 1 : ℕ) : ℤ) + 1) (by push_cast; ring)
        (by push_cast; ring) (iteratedContractionSection Rc K i (fun k ↦ f k.castSucc) U)
        (contractionSection Rc K (f (Fin.last (i + 1))) U)) ?_
      rw [ih (fun k ↦ f k.castSucc),
        show ((endComplex Rc (cochain Rc K)).d 1 (1 + 1)).val.app (op U)
            (contractionSection Rc K (f (Fin.last (i + 1))) U) = 0 from
          d_contractionSection Rc K (f (Fin.last (i + 1))) U,
        compositionSection_zero_left, compositionSection_zero_right, smul_zero, add_zero]

/-- The composite of the contractions as a global section of a term of `SheafHom^•(K, K)`. -/
noncomputable def iteratedContractionSections (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r)) :
    ((endComplex Rc (cochain Rc K)).X ((i + 1 : ℕ) : ℤ)).sections :=
  PresheafOfModules.sectionsMk (fun U ↦ iteratedContractionSection Rc K i f U.unop)
    (fun {_ _} j ↦ iteratedContractionSection_restrict Rc K i f j.unop)

/-- The composite of the contractions as a morphism from the unit sheaf of modules to a term of
`SheafHom^•(K, K)`. -/
noncomputable def iteratedContractionMor (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r)) :
    _root_.SheafOfModules.unit (structureSheaf Rc) ⟶
      (endComplex Rc (cochain Rc K)).X ((i + 1 : ℕ) : ℤ) :=
  ((endComplex Rc (cochain Rc K)).X ((i + 1 : ℕ) : ℤ)).unitHomEquiv.symm
    (iteratedContractionSections Rc K i f)

/-- The morphism of the composite takes the unit section to the composite. -/
theorem iteratedContractionMor_val_app_one (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r))
    (U : (Opens ↥X)ᵒᵖ) :
    (iteratedContractionMor Rc K i f).val.app U (1 : (structureSheaf Rc).obj.obj U) =
      iteratedContractionSection Rc K i f U.unop :=
  congrFun (congrArg Subtype.val
    (((endComplex Rc (cochain Rc K)).X ((i + 1 : ℕ) : ℤ)).unitHomEquiv.apply_symm_apply
      (iteratedContractionSections Rc K i f))) U

/-- The morphism of the composite followed by the differential is zero. -/
theorem iteratedContractionMor_comp_d (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r)) :
    iteratedContractionMor Rc K i f ≫
        (endComplex Rc (cochain Rc K)).d ((i + 1 : ℕ) : ℤ) (((i + 1 : ℕ) : ℤ) + 1) = 0 := by
  refine ((endComplex Rc (cochain Rc K)).X (((i + 1 : ℕ) : ℤ) + 1)).unitHomEquiv.injective ?_
  refine PresheafOfModules.sections_ext _ _ fun U ↦ ?_
  change ((endComplex Rc (cochain Rc K)).d ((i + 1 : ℕ) : ℤ) (((i + 1 : ℕ) : ℤ) + 1)).val.app U
    ((iteratedContractionMor Rc K i f).val.app U (1 : (structureSheaf Rc).obj.obj U)) = _
  exact (congrArg (((endComplex Rc (cochain Rc K)).d ((i + 1 : ℕ) : ℤ)
    (((i + 1 : ℕ) : ℤ) + 1)).val.app U) (iteratedContractionMor_val_app_one Rc K i f U)).trans
      (d_iteratedContractionSection Rc K i f U.unop)

/-- The composite of the contractions as a global cocycle of `SheafHom^•(K, K)`, a morphism from the
unit sheaf of modules to the cycles. -/
noncomputable def iteratedContractionCycle (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r)) :
    _root_.SheafOfModules.unit (structureSheaf Rc) ⟶
      (endComplex Rc (cochain Rc K)).cycles ((i + 1 : ℕ) : ℤ) :=
  (endComplex Rc (cochain Rc K)).liftCycles (iteratedContractionMor Rc K i f)
    (((i + 1 : ℕ) : ℤ) + 1) (by simp) (iteratedContractionMor_comp_d Rc K i f)

/-- The cocycle of the composite is, in the complex, the composite. -/
theorem iCycles_iteratedContractionCycle (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r))
    (U : (Opens ↥X)ᵒᵖ) :
    (((endComplex Rc (cochain Rc K)).iCycles ((i + 1 : ℕ) : ℤ)).val.app U)
        ((iteratedContractionCycle Rc K i f).val.app U
          (1 : (structureSheaf Rc).obj.obj U)) =
      iteratedContractionSection Rc K i f U.unop :=
  (congrArg (fun z ↦ (_root_.SheafOfModules.Hom.val z).app U
      (1 : (structureSheaf Rc).obj.obj U))
    ((endComplex Rc (cochain Rc K)).liftCycles_i (iteratedContractionMor Rc K i f)
      (((i + 1 : ℕ) : ℤ) + 1) (by simp)
      (iteratedContractionMor_comp_d Rc K i f))).trans
    (iteratedContractionMor_val_app_one Rc K i f U)

/-- The cohomology class of the composite of the contractions, as a local section over an open set.
-/
noncomputable def iteratedContractionClassOn (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r))
    (U : (Opens ↥X)ᵒᵖ) :
    ((endComplex Rc (cochain Rc K)).homology ((i + 1 : ℕ) : ℤ)).val.obj U :=
  (((endComplex Rc (cochain Rc K)).homologyπ ((i + 1 : ℕ) : ℤ)).val.app U)
    ((iteratedContractionCycle Rc K i f).val.app U (1 : (structureSheaf Rc).obj.obj U))

attribute [local instance] RingedSite.ringSheafSectionsCommRing

/-- Two cycles with the same image in the complex have the same homology class. -/
private theorem homologyπ_app_eq_of_iCycles_app_eq (n : ℤ) (U : (Opens ↥X)ᵒᵖ)
    (x y : ((endComplex Rc (cochain Rc K)).cycles n).val.obj U)
    (h : ((endComplex Rc (cochain Rc K)).iCycles n).val.app U x =
      ((endComplex Rc (cochain Rc K)).iCycles n).val.app U y) :
    ((endComplex Rc (cochain Rc K)).homologyπ n).val.app U x =
      ((endComplex Rc (cochain Rc K)).homologyπ n).val.app U y :=
  congrArg _ (injective_app_of_mono _ U h)

/-- The product of the class of one contraction is the class of that contraction. -/
private theorem homogeneousProd_contractionClassOn_one (f : Fin 1 → ULift.{u} (Fin r))
    (U : Opens ↥X) :
    (homologyGradedAlgebra Rc (cochain Rc K)).toPresheafGradedAlgebra.homogeneousProd
        (op U) 1 (fun k ↦ contractionClassOn Rc K (f k) (op U)) =
      iteratedContractionClassOn Rc K 0 f (op U) := by
  refine Eq.trans (homogeneousProd_succ_right
    (homologyGradedAlgebra Rc (cochain Rc K)).toPresheafGradedAlgebra (op U) 0
    (fun k ↦ contractionClassOn Rc K (f k) (op U))) ?_
  refine Eq.trans (eq_of_heq
    ((homologyGradedAlgebra Rc (cochain Rc K)).toPresheafGradedAlgebra.one_mul 1 (op U)
      (contractionClassOn Rc K (f (Fin.last 0)) (op U)))) ?_
  exact homologyπ_app_eq_of_iCycles_app_eq Rc K _ (op U) _ _
    ((iCycles_contractionCycle Rc K (f (Fin.last 0)) (op U)).trans
      (iCycles_iteratedContractionCycle Rc K 0 f (op U)).symm)

/-- The product of the classes of contractions is the class of their composite. -/
theorem homogeneousProd_contractionClassOn (i : ℕ) (f : Fin (i + 1) → ULift.{u} (Fin r))
    (U : Opens ↥X) :
    (homologyGradedAlgebra Rc (cochain Rc K)).toPresheafGradedAlgebra.homogeneousProd
        (op U) (i + 1) (fun k ↦ contractionClassOn Rc K (f k) (op U)) =
      iteratedContractionClassOn Rc K i f (op U) := by
  induction i with
  | zero => exact homogeneousProd_contractionClassOn_one Rc K f U
  | succ i ih =>
      refine Eq.trans (homogeneousProd_succ_right
        (homologyGradedAlgebra Rc (cochain Rc K)).toPresheafGradedAlgebra (op U) (i + 1)
        (fun k ↦ contractionClassOn Rc K (f k) (op U))) ?_
      refine Eq.trans (congrArg
        (fun y ↦ ((homologyGradedAlgebra Rc (cochain Rc K)).mul ((i + 1 : ℕ) : ℤ) 1).app (op U) y
          (contractionClassOn Rc K (f (Fin.last (i + 1))) (op U)))
        (ih (fun k ↦ f k.castSucc))) ?_
      refine Eq.trans (homologyMul_app_homologyπ Rc (cochain Rc K) (cochain Rc K)
        (cochain Rc K) ((i + 1 : ℕ) : ℤ) 1 U
        ((iteratedContractionCycle Rc K i (fun k ↦ f k.castSucc)).val.app (op U)
          (1 : (structureSheaf Rc).obj.obj (op U)))
        ((contractionCycle Rc K (f (Fin.last (i + 1)))).val.app (op U)
          (1 : (structureSheaf Rc).obj.obj (op U)))) ?_
      refine homologyπ_app_eq_of_iCycles_app_eq Rc K ((i + 1 + 1 : ℕ) : ℤ) (op U) _ _ ?_
      refine Eq.trans (iCycles_cycleComposition_pureSection Rc (cochain Rc K) (cochain Rc K)
        (cochain Rc K) ((i + 1 : ℕ) : ℤ) 1 U
        ((iteratedContractionCycle Rc K i (fun k ↦ f k.castSucc)).val.app (op U)
          (1 : (structureSheaf Rc).obj.obj (op U)))
        ((contractionCycle Rc K (f (Fin.last (i + 1)))).val.app (op U)
          (1 : (structureSheaf Rc).obj.obj (op U)))) ?_
      exact (congrArg₂ (RingedSite.compositionSection (ringedSite Rc) U ((i + 1 : ℕ) : ℤ) 1
        ((i + 1 + 1 : ℕ) : ℤ) (by push_cast; ring))
          (iCycles_iteratedContractionCycle Rc K i (fun k ↦ f k.castSucc) (op U))
          (iCycles_contractionCycle Rc K (f (Fin.last (i + 1))) (op U))).trans
        (iCycles_iteratedContractionCycle Rc K (i + 1) f (op U)).symm

end DCAG.RegularSequence.KoszulChainData

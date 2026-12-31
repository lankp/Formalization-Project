/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/UniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sheafify

/-!
# The universal property of the symmetric algebra of a presheaf of modules

Let `F` be a presheaf of modules and `A` a graded algebra of presheaves of modules with a morphism
from `F` to its part of degree one whose image commutes.

## Main results

* `DCAG.GradedAlgebra.existsUnique_unitalHom_symPowInt`: the morphism extends uniquely to a
  homomorphism from the symmetric algebra of `F` to `A`.
* `PresheafOfModules.isSymmetricAlgebra_symmetricAlgebraSheafify`: the universal property of the
  sheafification.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u w a

namespace DCAG.GradedAlgebra

section Comparison

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {Pc : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (A : DCAG.GradedAlgebra Pc) {F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
  (gen : F ⟶ Pc 1)

/-- The map from the `n`-th symmetric power of the sections of `F` to the sections of degree `n` of
a graded algebra, for an integer `n`. -/
noncomputable def cmpSectionsInt (hc : A.GenCommutes gen) (n : ℤ) (X : Cᵒᵖ) :
    SymPow.symmetricPowerInt n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →ₗ[(O ⋙ forget₂ _
      RingCat).obj X] (Pc n).obj X :=
  (A.proj X n).comp
    (({ toFun := fun x => A.liftTotal gen hc X x
        map_add' := fun x y => map_add (A.liftTotal gen hc X) x y
        map_smul' := fun r x => SymmetricAlgebra.liftComm_smul r x } :
          SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →ₗ[(O ⋙ forget₂ _
            RingCat).obj X] A.Total X).comp
      (SymPow.symmetricPowerInt n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)).subtype)

/-- The lift of a degree-`n` section is homogeneous of degree `n`. -/
theorem incl_cmpSectionsInt (hc : A.GenCommutes gen) (n : ℤ) (X : Cᵒᵖ)
    (x : SymPow.symmetricPowerInt n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    A.incl n (A.cmpSectionsInt gen hc n X x) = A.liftTotal gen hc X x := by
  obtain k | k := n
  · obtain ⟨z, hz⟩ := x
    have key : ∀ z ∈ SymPow.symmetricPower k ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X),
        A.incl (k : ℤ) (A.proj X (k : ℤ) (A.liftTotal gen hc X z)) =
          A.liftTotal gen hc X z := by
      intro z hz
      rw [SymmetricAlgebra.symmetricPower_eq_span_prod_ι] at hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨s, rfl⟩ := hy
          have hprod : A.liftTotal gen hc X
              (∏ i : Fin k, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) (s i)) =
              A.incl (k : ℤ) (A.homogeneousProd X k fun i => gen.app X (s i)) := by
            exact (SymmetricAlgebra.liftComm_prod_ι ..).trans
              (A.incl_homogeneousProd X k fun i => gen.app X (s i)).symm
          rw [hprod, A.proj_incl]
      | zero =>
          rw [map_zero, map_zero]
          exact A.incl_zero _
      | add y z _ _ hy hz => rw [map_add, map_add, A.incl_add, hy, hz]
      | smul r y _ hy =>
          rw [show A.liftTotal gen hc X (r • y) = r • A.liftTotal gen hc X y from
              SymmetricAlgebra.liftComm_smul r y, map_smul, A.incl_smul, hy]
    exact key z hz
  · have hx : x = 0 :=
      SymPow.eq_zero_of_neg_of_mem_symmetricPowerInt _ _ (Int.negSucc_lt_zero k) x
    rw [hx, map_zero, A.incl_zero]
    exact (map_zero (A.liftTotal gen hc X)).symm

/-- The integer-degree comparison map commutes with restriction. -/
theorem cmpSectionsInt_naturality (hc : A.GenCommutes gen) (n : ℤ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : SymPow.symmetricPowerInt n ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    (Pc n).map f (A.cmpSectionsInt gen hc n X x) =
      A.cmpSectionsInt gen hc n Y
        (SymPow.symMapIntₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x) := by
  obtain k | k := n
  · exact A.cmpSections_naturality gen hc k f x
  · have hx : x = 0 :=
      SymPow.eq_zero_of_neg_of_mem_symmetricPowerInt _ _ (Int.negSucc_lt_zero k) x
    rw [hx, map_zero, map_zero, map_zero]
    exact (map_zero _).symm

/-- The morphism from the presheaf of `n`-th symmetric powers to the part of degree `n` of a graded
algebra, for an integer `n`. -/
noncomputable def cmpInt (hc : A.GenCommutes gen) (n : ℤ) :
    PresheafOfModules.symPowInt n F ⟶ Pc n where
  app X := ModuleCat.ofHom (A.cmpSectionsInt gen hc n X)
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (A.cmpSectionsInt_naturality gen hc n f x).symm)

/-- The image of a section under `cmpInt`, in the sum of the homogeneous parts. -/
theorem incl_cmpInt (hc : A.GenCommutes gen) (n : ℤ) (X : Cᵒᵖ)
    (x : (PresheafOfModules.symPowInt n F).obj X) :
    A.incl n (PresheafOfModules.Hom.app (A.cmpInt gen hc n) X x) =
      A.liftTotal gen hc X (PresheafOfModules.symPowIntVal x) :=
  A.incl_cmpSectionsInt gen hc n X x

/-- The comparison morphism is multiplicative on homogeneous local sections. -/
theorem cmpInt_map_mul (hc : A.GenCommutes gen) (i j : ℤ) (X : Cᵒᵖ)
    (x : (PresheafOfModules.symPowInt i F).obj X)
    (y : (PresheafOfModules.symPowInt j F).obj X) :
    PresheafOfModules.Hom.app (A.cmpInt gen hc (i + j)) X
        ((PresheafOfModules.symPowIntMul F i j).app X x y) =
      (A.mul i j).app X (PresheafOfModules.Hom.app (A.cmpInt gen hc i) X x)
        (PresheafOfModules.Hom.app (A.cmpInt gen hc j) X y) := by
  have key : A.incl (i + j) (PresheafOfModules.Hom.app (A.cmpInt gen hc (i + j)) X
        ((PresheafOfModules.symPowIntMul F i j).app X x y)) =
      A.incl (i + j) ((A.mul i j).app X
        (PresheafOfModules.Hom.app (A.cmpInt gen hc i) X x)
        (PresheafOfModules.Hom.app (A.cmpInt gen hc j) X y)) := by
    rw [← A.incl_mul_incl]
    simp only [A.incl_cmpInt]
    rw [PresheafOfModules.symPowIntVal_mul F i j X x y, map_mul]
  exact (A.proj_incl X (i + j) _).symm.trans
    ((congrArg (A.proj X (i + j)) key).trans (A.proj_incl X (i + j) _))

/-- The morphism `cmpInt` sends `1` to `1`. -/
theorem cmpInt_map_one (hc : A.GenCommutes gen) (X : Cᵒᵖ) :
    PresheafOfModules.Hom.app (A.cmpInt gen hc 0) X
        ((PresheafOfModules.symPowIntOne F).eval X) = A.one.eval X := by
  have key : A.incl 0 (PresheafOfModules.Hom.app (A.cmpInt gen hc 0) X
        ((PresheafOfModules.symPowIntOne F).eval X)) = A.incl 0 (A.one.eval X) := by
    rw [A.incl_cmpInt, PresheafOfModules.symPowIntVal_one, map_one, ← A.one_eq_incl X]
  exact (A.proj_incl X 0 _).symm.trans ((congrArg (A.proj X 0) key).trans (A.proj_incl X 0 _))

/-- The comparison morphism carries the degree-one generator of the sectionwise symmetric algebra to
the given generator. -/
theorem cmpInt_app_gen (hc : A.GenCommutes gen) (X : Cᵒᵖ) (s : F.obj X) :
    PresheafOfModules.Hom.app (A.cmpInt gen hc 1) X
        (PresheafOfModules.Hom.app (PresheafOfModules.symPowIntGen F) X s) =
      PresheafOfModules.Hom.app gen X s := by
  have key : A.incl 1 (PresheafOfModules.Hom.app (A.cmpInt gen hc 1) X
        (PresheafOfModules.Hom.app (PresheafOfModules.symPowIntGen F) X s)) =
      A.incl 1 (PresheafOfModules.Hom.app gen X s) := by
    rw [A.incl_cmpInt, PresheafOfModules.symPowIntVal_gen, liftTotal]
    exact (SymmetricAlgebra.liftComm_ι ..)
  exact (A.proj_incl X 1 _).symm.trans ((congrArg (A.proj X 1) key).trans (A.proj_incl X 1 _))

/-- The unital homomorphism out of the sectionwise symmetric algebra determined by a
pairwise-commuting degree-one generator of a graded algebra of presheaves of modules. -/
noncomputable def unitalHomInt (hc : A.GenCommutes gen) :
    UnitalHom (PresheafOfModules.symPowIntGradedAlgebra F) A where
  app := A.cmpInt gen hc
  map_mul := A.cmpInt_map_mul gen hc
  map_one := A.cmpInt_map_one gen hc

/-- The degree-`n` component of `DCAG.GradedAlgebra.unitalHomInt` is the comparison
morphism `DCAG.GradedAlgebra.cmpInt` in degree `n`. -/
theorem unitalHomInt_app (hc : A.GenCommutes gen) (n : ℤ) :
    (A.unitalHomInt gen hc).app n = A.cmpInt gen hc n := rfl

/-! ### Uniqueness -/

/-- A unital homomorphism out of the sectionwise symmetric algebra is determined on products of
degree-one generators by its degree-one component. -/
theorem unitalHom_app_prod_ι
    (g : UnitalHom (PresheafOfModules.symPowIntGradedAlgebra F) A)
    (hg : ∀ (X : Cᵒᵖ) (s : F.obj X),
      PresheafOfModules.Hom.app (g.app 1) X
          (PresheafOfModules.Hom.app (PresheafOfModules.symPowIntGen F) X s) =
        PresheafOfModules.Hom.app gen X s)
    (k : ℕ) (X : Cᵒᵖ) (s : Fin k → F.obj X)
    (x : (PresheafOfModules.symPowInt (k : ℤ) F).obj X)
    (hx : PresheafOfModules.symPowIntVal x =
      ∏ i : Fin k, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) (s i)) :
    PresheafOfModules.Hom.app (g.app (k : ℤ)) X x =
      A.homogeneousProd X k fun i => PresheafOfModules.Hom.app gen X (s i) := by
  induction k with
  | zero =>
      obtain rfl : x = (PresheafOfModules.symPowIntOne F).eval X :=
        PresheafOfModules.symPowIntVal_injective 0 F (by
          rw [hx, PresheafOfModules.symPowIntVal_one, Finset.univ_eq_empty, Finset.prod_empty])
      exact g.map_one X
  | succ k ih =>
      have hmem : ∏ i : Fin k, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)
            (s i.castSucc) ∈
          SymPow.symmetricPowerInt (k : ℤ) ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) :=
        SymmetricAlgebra.prod_ι_mem _ _
      have hdecomp : x =
          ((PresheafOfModules.symPowIntGradedAlgebra F).mul (k : ℤ) 1).app X
            (⟨_, hmem⟩ : (PresheafOfModules.symPowInt (k : ℤ) F).obj X)
            (PresheafOfModules.Hom.app (PresheafOfModules.symPowIntGen F) X (s (Fin.last k))) :=
        PresheafOfModules.symPowIntVal_injective _ F
          (hx.trans (Fin.prod_univ_castSucc fun i =>
            SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) (s i)))
      rw [hdecomp]
      exact (g.map_mul (k : ℤ) 1 X _ _).trans (congrArg₂ (fun a b ↦ (A.mul (k : ℤ) 1).app X a b)
        (ih (fun i => s i.castSucc) ⟨_, hmem⟩ rfl) (hg ..))

/-- The universal property of the sectionwise symmetric algebra. -/
theorem existsUnique_unitalHom_symPowInt (hc : A.GenCommutes gen) :
    ∃! g : UnitalHom (PresheafOfModules.symPowIntGradedAlgebra F) A,
      ∀ (X : Cᵒᵖ) (s : F.obj X),
        PresheafOfModules.Hom.app (g.app 1) X
            (PresheafOfModules.Hom.app (PresheafOfModules.symPowIntGen F) X s) =
          PresheafOfModules.Hom.app gen X s := by
  refine ⟨A.unitalHomInt gen hc, A.cmpInt_app_gen gen hc, fun g hg => UnitalHom.ext fun n => ?_⟩
  obtain k | k := n
  · refine PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext (SymPow.ext_of_prod_ι fun s => ?_)
    rw [A.unitalHomInt_app gen hc]
    refine (A.unitalHom_app_prod_ι gen g hg k X s _ rfl).trans
      (A.unitalHom_app_prod_ι gen (A.unitalHomInt gen hc) (A.cmpInt_app_gen gen hc) k X s _
        rfl).symm
  · refine PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [PresheafOfModules.symPowInt_eq_zero_of_neg _ F (Int.negSucc_lt_zero k) X x,
      map_zero, map_zero]

end Comparison

end DCAG.GradedAlgebra

namespace PresheafOfModules

section Sheafify

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Sheaf J RingCat.{w}}
  (α : (O ⋙ forget₂ CommRingCat RingCat) ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w a}]
  [HasWeakSheafify J AddCommGrpCat.{max w a}]
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ CommRingCat RingCat))

/-- The symmetric algebra of a sheaf of modules, with its universal property. -/
theorem isSymmetricAlgebra_symmetricAlgebraSheafify :
    SheafOfModules.GradedAlgebra.IsSymmetricAlgebra (symmetricAlgebraSheafify α F)
      (symmetricAlgebraSheafifyGen α F) :=
  (symPowIntGradedAlgebra F).isSymmetricAlgebra_sheafify α (symPowIntGen F)
    (symPowIntGradedAlgebra_genCommutes F) fun B κ hκ =>
      (B.restrictScalars α).existsUnique_unitalHom_symPowInt
        (sheafifyUnit α F ≫ (SheafOfModules.forget R ⋙ restrictScalars α).map κ)
        fun X x y => hκ X (Hom.app (sheafifyUnit α F) X x) (Hom.app (sheafifyUnit α F) X y)

end Sheafify

end PresheafOfModules

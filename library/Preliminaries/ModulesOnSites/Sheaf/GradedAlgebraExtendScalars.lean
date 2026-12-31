/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraExtendScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.BilinearChangeOfRings
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Extension of scalars of a sheaf of graded algebras
-/

@[expose] public section

open CategoryTheory TensorProduct DCAG.PresheafOfModules.ChangeOfRings
open DCAG.Sheaves.BilinearChangeOfRings DCAG.Sheaves.RingedToposModules

namespace DCAG.Sheaves.GradedAlgebraExtendScalars

universe v u w

variable {C : Type u} [Category.{v} C] {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : O₁ ⟶ O₂)

/-- Sections `a ⊗ x` respect equalities of degrees. -/
lemma heq_cof_tmul {Q : ℤ → PMod O₁} {d₁ d₂ : ℤ} (hd : d₁ = d₂) {X : Cᵒᵖ}
    (a : O₂.obj X) {x : (Q d₁).obj X} {y : (Q d₂).obj X} (hxy : HEq x y) :
    letI := (θ.app X).hom.toAlgebra
    HEq (a ⊗ₜ[O₁.obj X] x) (a ⊗ₜ[O₁.obj X] y) := by
  let := (θ.app X).hom.toAlgebra
  subst hd
  exact heq_of_eq (congrArg (fun t ↦ a ⊗ₜ[O₁.obj X] t) (eq_of_heq hxy))

/-- Sums respect equalities of degrees. -/
lemma heq_cof_add {Q : ℤ → PMod O₁} {d₁ d₂ : ℤ} (hd : d₁ = d₂) {X : Cᵒᵖ}
    {u₁ u₂ : cofObj θ (Q d₁) X} {v₁ v₂ : cofObj θ (Q d₂) X}
    (h₁ : HEq u₁ v₁) (h₂ : HEq u₂ v₂) : HEq (u₁ + u₂) (v₁ + v₂) := by
  subst hd
  exact heq_of_eq (congrArg₂ (· + ·) (eq_of_heq h₁) (eq_of_heq h₂))

variable {P : ℤ → PMod O₁}

/-- The unit `1 ⊗ 1`. -/
noncomputable def cofOne (A : DCAG.GradedAlgebra P) :
    ((changeOfRings θ).obj (P 0)).sections :=
  PresheafOfModules.sectionsMk
    (fun X ↦ letI := (θ.app X).hom.toAlgebra; (1 : O₂.obj X) ⊗ₜ[O₁.obj X] A.one.eval X)
    (fun {X Y} f ↦ by
      let := (θ.app X).hom.toAlgebra
      let := (θ.app Y).hom.toAlgebra
      exact (cofMap_tmul θ (P 0) f 1 (A.one.eval X)).trans
        (congrArg₂ (fun (b : O₂.obj Y) t ↦ b ⊗ₜ[O₁.obj Y] t) (map_one _)
          (PresheafOfModules.sections_property A.one f)))

/-- Two additive maps with values in equal degrees agree if they agree on pure tensors. -/
private lemma heq_cof_app_of_tmul {Q : ℤ → PMod O₁} {d₁ d₂ : ℤ} (hd : d₁ = d₂) {X : Cᵒᵖ}
    {M : PMod O₁} (f : cofObj θ M X →+ cofObj θ (Q d₁) X) (g : cofObj θ M X →+ cofObj θ (Q d₂) X)
    (x : cofObj θ M X)
    (h : letI := (θ.app X).hom.toAlgebra
      ∀ (a : O₂.obj X) (m : M.obj X), HEq (f (a ⊗ₜ[O₁.obj X] m)) (g (a ⊗ₜ[O₁.obj X] m))) :
    HEq (f x) (g x) := by
  let := (θ.app X).hom.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    exact (heq_of_eq (map_add f x₁ x₂)).trans
      ((heq_cof_add θ hd h₁ h₂).trans (heq_of_eq (map_add g x₁ x₂)).symm)
  | tmul a m => exact h a m

/-- The multiplication with extended scalars is associative. -/
lemma cofApp_assoc (A : DCAG.GradedAlgebra P) (i j k : ℤ) (X : Cᵒᵖ)
    (x : cofObj θ (P i) X) (y : cofObj θ (P j) X) (z : cofObj θ (P k) X) :
    HEq (cofApp θ (A.mul (i + j) k) X (cofApp θ (A.mul i j) X x y) z)
      (cofApp θ (A.mul i (j + k)) X x (cofApp θ (A.mul j k) X y z)) := by
  let := (θ.app X).hom.toAlgebra
  refine heq_cof_app_of_tmul θ (add_assoc i j k)
    (((cofApp θ (A.mul (i + j) k) X).flip z).comp ((cofApp θ (A.mul i j) X).flip y))
    ((cofApp θ (A.mul i (j + k)) X).flip (cofApp θ (A.mul j k) X y z)) x fun a m ↦ ?_
  refine heq_cof_app_of_tmul θ (add_assoc i j k)
    (((cofApp θ (A.mul (i + j) k) X).flip z).comp (cofApp θ (A.mul i j) X (a ⊗ₜ[O₁.obj X] m)))
    ((cofApp θ (A.mul i (j + k)) X (a ⊗ₜ[O₁.obj X] m)).comp
      ((cofApp θ (A.mul j k) X).flip z)) y fun c n ↦ ?_
  refine heq_cof_app_of_tmul θ (add_assoc i j k)
    (cofApp θ (A.mul (i + j) k) X
      (cofApp θ (A.mul i j) X (a ⊗ₜ[O₁.obj X] m) (c ⊗ₜ[O₁.obj X] n)))
    ((cofApp θ (A.mul i (j + k)) X (a ⊗ₜ[O₁.obj X] m)).comp
      (cofApp θ (A.mul j k) X (c ⊗ₜ[O₁.obj X] n))) z fun b p ↦ ?_
  change HEq (cofApp θ (A.mul (i + j) k) X
      (cofApp θ (A.mul i j) X (a ⊗ₜ[O₁.obj X] m) (c ⊗ₜ[O₁.obj X] n)) (b ⊗ₜ[O₁.obj X] p))
    (cofApp θ (A.mul i (j + k)) X (a ⊗ₜ[O₁.obj X] m)
      (cofApp θ (A.mul j k) X (c ⊗ₜ[O₁.obj X] n) (b ⊗ₜ[O₁.obj X] p)))
  rw [cofApp_tmul, cofApp_tmul, cofApp_tmul, cofApp_tmul, mul_assoc a c b]
  exact heq_cof_tmul θ (Q := P) (add_assoc i j k) (a * (c * b)) (A.mul_assoc i j k X m n p)

/-- The unit with extended scalars is a left unit. -/
lemma cofApp_one_mul (A : DCAG.GradedAlgebra P) (i : ℤ) (X : Cᵒᵖ)
    (x : cofObj θ (P i) X) :
    HEq (cofApp θ (A.mul 0 i) X ((cofOne θ A).eval X) x) x := by
  let := (θ.app X).hom.toAlgebra
  refine heq_cof_app_of_tmul θ (zero_add i) (cofApp θ (A.mul 0 i) X ((cofOne θ A).eval X))
    (AddMonoidHom.id _) x fun a m ↦ ?_
  refine (heq_of_eq (cofApp_tmul θ (A.mul 0 i) X 1 a (A.one.eval X) m)).trans ?_
  rw [one_mul a]
  exact heq_cof_tmul θ (Q := P) (zero_add i) a (A.one_mul i X m)

/-- The unit with extended scalars is a right unit. -/
lemma cofApp_mul_one (A : DCAG.GradedAlgebra P) (i : ℤ) (X : Cᵒᵖ)
    (x : cofObj θ (P i) X) :
    HEq (cofApp θ (A.mul i 0) X x ((cofOne θ A).eval X)) x := by
  let := (θ.app X).hom.toAlgebra
  refine heq_cof_app_of_tmul θ (add_zero i) ((cofApp θ (A.mul i 0) X).flip ((cofOne θ A).eval X))
    (AddMonoidHom.id _) x fun a m ↦ ?_
  refine (heq_of_eq (cofApp_tmul θ (A.mul i 0) X a 1 m (A.one.eval X))).trans ?_
  rw [mul_one a]
  exact heq_cof_tmul θ (Q := P) (add_zero i) a (A.mul_one i X m)

/-- The extension of scalars of a graded algebra of presheaves of modules. -/
noncomputable def changeOfRingsGradedAlgebra (A : DCAG.GradedAlgebra P) :
    DCAG.GradedAlgebra (fun n ↦ (changeOfRings θ).obj (P n)) where
  mul i j := cofBil θ (A.mul i j)
  one := cofOne θ A
  mul_assoc i j k X x y z := cofApp_assoc θ A i j k X x y z
  one_mul i X x := cofApp_one_mul θ A i X x
  mul_one i X x := cofApp_mul_one θ A i X x

section Sheaf

variable (J : GrothendieckTopology C)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf O₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf O₂))
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The graded algebra of presheaves of modules of a sheaf of graded algebras. -/
noncomputable def forgetSheaf
    (B : SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₁ h₁)) :
    DCAG.GradedAlgebra (fun n : ℤ ↦ (B.piece n).val) where
  mul i j := B.mul i j
  one := PresheafOfModules.sectionsMk (fun X ↦ B.one.eval X) fun {_ _} f ↦
    PresheafOfModules.sections_property B.one f
  mul_assoc i j k X x y z := B.mul_assoc i j k X x y z
  one_mul i X x := B.one_mul i X x
  mul_one i X x := B.mul_one i X x

/-- The extension of scalars of a sheaf of graded algebras. -/
noncomputable def extendScalarsGradedAlgebra
    (B : SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₁ h₁)) :
    SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₂ h₂) :=
  (changeOfRingsGradedAlgebra θ (forgetSheaf J h₁ B)).sheafify
    (𝟙 (commRingSheaf J O₂ h₂).obj)

/-- The product of the images of `a ⊗ x` and `c ⊗ y` is that of `ac ⊗ xy`. -/
theorem extendScalarsGradedAlgebra_mul_unit
    (B : SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₁ h₁)) (i j : ℤ) (X : Cᵒᵖ) :
    letI := (θ.app X).hom.toAlgebra
    ∀ (a c : O₂.obj X) (x : (B.piece i).val.obj X) (y : (B.piece j).val.obj X),
      ((extendScalarsGradedAlgebra θ J h₁ h₂ B).mul i j).app X
          (PresheafOfModules.Hom.app
            (PresheafOfModules.sheafifyUnit (𝟙 (commRingSheaf J O₂ h₂).obj)
              ((changeOfRings θ).obj (B.piece i).val)) X (a ⊗ₜ[O₁.obj X] x))
          (PresheafOfModules.Hom.app
            (PresheafOfModules.sheafifyUnit (𝟙 (commRingSheaf J O₂ h₂).obj)
              ((changeOfRings θ).obj (B.piece j).val)) X (c ⊗ₜ[O₁.obj X] y)) =
        PresheafOfModules.Hom.app
          (PresheafOfModules.sheafifyUnit (𝟙 (commRingSheaf J O₂ h₂).obj)
            ((changeOfRings θ).obj (B.piece (i + j)).val)) X
          ((a * c) ⊗ₜ[O₁.obj X] ((B.mul i j).app X x y)) := by
  let := (θ.app X).hom.toAlgebra
  intro a c x y
  refine Eq.trans (DCAG.GradedAlgebra.sheafify_mul_unit
    (A := changeOfRingsGradedAlgebra θ (forgetSheaf J h₁ B))
    (𝟙 (commRingSheaf J O₂ h₂).obj) i j X _ _) ?_
  exact congrArg _ (cofBil_app_tmul θ (B.mul i j) X a c x y)

/-- The unit is the image of `1 ⊗ 1`. -/
theorem extendScalarsGradedAlgebra_one_eval
    (B : SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₁ h₁)) (X : Cᵒᵖ) :
    letI := (θ.app X).hom.toAlgebra
    (extendScalarsGradedAlgebra θ J h₁ h₂ B).one.eval X =
      PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (𝟙 (commRingSheaf J O₂ h₂).obj)
          ((changeOfRings θ).obj (B.piece 0).val)) X
        ((1 : O₂.obj X) ⊗ₜ[O₁.obj X] B.one.eval X) := rfl

section Map

variable {A B : SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₁ h₁)}

/-- The extension of scalars of a homomorphism of sheaves of graded algebras. -/
noncomputable def extendScalarsGradedAlgebraHom (g : A ⟶ B) :
    extendScalarsGradedAlgebra θ J h₁ h₂ A ⟶ extendScalarsGradedAlgebra θ J h₁ h₂ B :=
  (changeOfRingsGradedAlgebra θ (forgetSheaf J h₁ A)).sheafifyGradedHom
    (𝟙 (commRingSheaf J O₂ h₂).obj)
    (changeOfRingsGradedAlgebra θ (forgetSheaf J h₁ B))
    (fun n ↦ (changeOfRings θ).map (g.app n).val)
    (fun i j X x y ↦ cofApp_map θ (A.mul i j) (B.mul i j) (g.app i).val (g.app j).val
      (g.app (i + j)).val (fun X x y ↦ g.map_mul i j X x y) X x y)

/-- The extension of scalars of sheaves of graded algebras, as a functor. -/
noncomputable def extendScalarsGradedAlgebraFunctor :
    SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₁ h₁) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₂ h₂) where
  obj A := extendScalarsGradedAlgebra θ J h₁ h₂ A
  map g := extendScalarsGradedAlgebraHom θ J h₁ h₂ g
  map_id A := SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
    (extendScalars J θ h₁ h₂).map_id (A.piece n)
  map_comp g h := SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
    (extendScalars J θ h₁ h₂).map_comp (g.app n) (h.app n)

end Map

end Sheaf

end DCAG.Sheaves.GradedAlgebraExtendScalars

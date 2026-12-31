/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorBifunctorStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOnSpaces.RingedSpace.OfSheaf

/-!
# The stalk of a tensor product of sheaves of modules, for the tensor bifunctor

## Main definitions

* `PresheafOfModules.tensorSheafVal`: the tensor product sheaf of `F` and `G`, as a presheaf of
  `Osharp.obj`-modules.
* `PresheafOfModules.tensorSheafGerm`: the germ at `x` of the image, in the tensor product sheaf, of
  a pure tensor of sections.
* `PresheafOfModules.tensorSheafStalkEquiv`: the stalk of a tensor product of sheaves of modules is
  the tensor product of the stalks, for `DCAG.SheafOfModules.Tensor.sheafTensor`.

## Main results

* `PresheafOfModules.tensorSheafGerm_eq`: `tensorSheafGerm` through
  `PresheafOfModules.tensorSheafUnit`.
* `PresheafOfModules.exists_tensorSheafStalkEquiv_of_moduleEq`: the comparison, with the three stalk
  module structures left as variables.
* `PresheafOfModules.exists_tensorSheafStalkEquiv`: There is a linear equivalence between the stalk
  at `x` of the tensor product of `F` and `G` and the tensor product of their stalks, sending the
  germ of `m ⊗ n` to the tensor product of the germs of `m` and `n`.
* `PresheafOfModules.tensorSheafStalkEquiv_tensorSheafGerm`: the comparison on the germ of a pure
  tensor of sections.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Sheaf TopologicalSpace
open AlgebraicGeometry.SheafOfModules (ringedSpaceOfSheaf)
open scoped TensorProduct

universe u

namespace PresheafOfModules

variable {X : TopCat.{u}} (Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u})

variable (F G : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)) (x : ↥X)

/-- The tensor product sheaf of `F` and `G`, as a presheaf of `Osharp.obj`-modules. -/
@[reducible] noncomputable def tensorSheafVal :
    PresheafOfModules.{u} (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Osharp).obj F).obj G).val

/-- The germ at `x` of the image, in the tensor product sheaf, of a pure tensor of sections. -/
noncomputable def tensorSheafGerm (U : Opens ↥X) (hx : x ∈ U)
    (m : F.val.obj (op U)) (n : G.val.obj (op U)) :
    ↑(TopCat.Presheaf.stalk (tensorSheafVal Osharp F G).presheaf x) :=
  TopCat.Presheaf.germ (tensorSheafVal Osharp F G).presheaf U x hx
    (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
      (PresheafOfModules.tensorObj F.val G.val))
      (op U) (m ⊗ₜ[Osharp.obj.obj (op U)] n))

/-- `tensorSheafGerm` through `PresheafOfModules.tensorSheafUnit`. -/
theorem tensorSheafGerm_eq (U : Opens ↥X) (hx : x ∈ U)
    (m : F.val.obj (op U)) (n : G.val.obj (op U)) :
    tensorSheafGerm Osharp F G x U hx m n =
      TopCat.Presheaf.germ (tensorSheafVal Osharp F G).presheaf U x hx
        ((tensorSheafUnit F G).app (op U) (m ⊗ₜ[Osharp.obj.obj (op U)] n)) := rfl

/-- The comparison, with the three stalk module structures left as variables. -/
theorem exists_tensorSheafStalkEquiv_of_moduleEq
    (iT : Module ↑(TopCat.Presheaf.stalk Osharp.obj x)
      ↑(TopCat.Presheaf.stalk (tensorSheafVal Osharp F G).presheaf x))
    (iF : Module ↑(TopCat.Presheaf.stalk Osharp.obj x)
      ↑(TopCat.Presheaf.stalk F.val.presheaf x))
    (iG : Module ↑(TopCat.Presheaf.stalk Osharp.obj x)
      ↑(TopCat.Presheaf.stalk G.val.presheaf x))
    (hT : DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule
      (AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf Osharp)
      (tensorSheafVal Osharp F G) x = iT)
    (hF : DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule
      (AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf Osharp) F.val
      x = iF)
    (hG : DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule
      (AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf Osharp) G.val
      x = iG) :
    letI := iT; letI := iF; letI := iG;
    ∃ e : ↑(TopCat.Presheaf.stalk (tensorSheafVal Osharp F G).presheaf x)
        ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
          ↑(TopCat.Presheaf.stalk F.val.presheaf x) ⊗[↑(TopCat.Presheaf.stalk Osharp.obj x)]
            ↑(TopCat.Presheaf.stalk G.val.presheaf x),
      ∀ (U : Opens ↥X) (hx : x ∈ U) (m : F.val.obj (op U)) (n : G.val.obj (op U)),
        e (tensorSheafGerm Osharp F G x U hx m n) =
          TopCat.Presheaf.germ F.val.presheaf U x hx m ⊗ₜ
            TopCat.Presheaf.germ G.val.presheaf U x hx n := by
  subst hT
  subst hF
  subst hG
  exact ⟨DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso
    (AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf Osharp) x F
    G,
    fun U hx m n ↦
      DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso_germ
        (AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf Osharp) x
        F G U hx m n⟩

/-- There is a linear equivalence between the stalk at `x` of the tensor product of `F` and `G` and
the tensor product of their stalks, sending the germ of `m ⊗ n` to the tensor product of the germs
of `m` and `n`. -/
theorem exists_tensorSheafStalkEquiv :
    ∃ e : ↑(TopCat.Presheaf.stalk (tensorSheafVal Osharp F G).presheaf x)
        ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
          ↑(TopCat.Presheaf.stalk F.val.presheaf x) ⊗[↑(TopCat.Presheaf.stalk Osharp.obj x)]
            ↑(TopCat.Presheaf.stalk G.val.presheaf x),
      ∀ (U : Opens ↥X) (hx : x ∈ U) (m : F.val.obj (op U)) (n : G.val.obj (op U)),
        e (tensorSheafGerm Osharp F G x U hx m n) =
          TopCat.Presheaf.germ F.val.presheaf U x hx m ⊗ₜ
            TopCat.Presheaf.germ G.val.presheaf U x hx n :=
  exists_tensorSheafStalkEquiv_of_moduleEq Osharp F G x _ _ _
    (DCAG.SheafOfModules.stalkModule_eq (AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf Osharp)
      (tensorSheafVal Osharp F G) x)
    (DCAG.SheafOfModules.stalkModule_eq (AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf Osharp)
      F.val x)
    (DCAG.SheafOfModules.stalkModule_eq (AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf Osharp)
      G.val x)

/-- The stalk of a tensor product of sheaves of modules is the tensor product of the stalks, for
`DCAG.SheafOfModules.Tensor.sheafTensor`. -/
noncomputable def tensorSheafStalkEquiv :
    ↑(TopCat.Presheaf.stalk (tensorSheafVal Osharp F G).presheaf x)
        ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk F.val.presheaf x) ⊗[↑(TopCat.Presheaf.stalk Osharp.obj x)]
        ↑(TopCat.Presheaf.stalk G.val.presheaf x) :=
  (exists_tensorSheafStalkEquiv Osharp F G x).choose

/-- The comparison on the germ of a pure tensor of sections. -/
theorem tensorSheafStalkEquiv_tensorSheafGerm (U : Opens ↥X) (hx : x ∈ U)
    (m : F.val.obj (op U)) (n : G.val.obj (op U)) :
    tensorSheafStalkEquiv Osharp F G x (tensorSheafGerm Osharp F G x U hx m n) =
      TopCat.Presheaf.germ F.val.presheaf U x hx m ⊗ₜ
        TopCat.Presheaf.germ G.val.presheaf U x hx n :=
  (exists_tensorSheafStalkEquiv Osharp F G x).choose_spec U hx m n

end PresheafOfModules

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExteriorAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Preliminaries.ModulesOnSites.Sheaf.SliceExteriorAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleFactorThru
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Localization
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation

/-!
# The restriction of a sheaf of graded algebras along a functor of sites
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules
  DCAG.SheafOfModules.PushforwardSheafification

universe w t a v u v' u'

namespace SheafOfModules

section GradedPushforward

variable {Cs : Type u} [Category.{v} Cs] {Ct : Type u'} [Category.{v'} Ct]
  (Js : GrothendieckTopology Cs) {Jt : GrothendieckTopology Ct} (G : Cs ⥤ Ct)
  [G.IsContinuous Js Jt] {R : Sheaf Jt RingCat.{t}}

/-- The restriction of a sheaf of graded algebras along a continuous functor of sites. -/
noncomputable def GradedAlgebra.pushforwardAlg (A : GradedAlgebra.{t, a} R) :
    GradedAlgebra.{t, a} (pushforwardRingSheaf Js G R) :=
  GradedAlgebra.pushforward.{t, a} (𝟙 (pushforwardRingSheaf Js G R)) A

/-- The pieces of the direct image are the direct images of the pieces. -/
@[simp]
theorem GradedAlgebra.pushforwardAlg_piece (A : GradedAlgebra.{t, a} R) (n : ℤ) :
    (GradedAlgebra.pushforwardAlg.{t, a} Js G A).piece n =
      (sheafPushforwardFunctor.{a} Js G R).obj (A.piece n) := rfl

/-- The multiplication of the direct image is that of `A` on the preimages. -/
@[simp]
theorem GradedAlgebra.pushforwardAlg_mul_app (A : GradedAlgebra.{t, a} R) (i j : ℤ)
    (V : Csᵒᵖ) : ((GradedAlgebra.pushforwardAlg.{t, a} Js G A).mul i j).app V =
      (A.mul i j).app (G.op.obj V) := rfl

/-- The unit of the direct image is that of `A`. -/
@[simp]
theorem GradedAlgebra.pushforwardAlg_one_eval (A : GradedAlgebra.{t, a} R) (V : Csᵒᵖ) :
    (GradedAlgebra.pushforwardAlg.{t, a} Js G A).one.eval V = A.one.eval (G.op.obj V) := rfl

end GradedPushforward

end SheafOfModules

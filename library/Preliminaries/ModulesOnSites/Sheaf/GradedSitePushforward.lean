/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedSitePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback

/-!
# Direct images of sheaves of graded algebras along a functor of sites
-/

@[expose] public section

open CategoryTheory Opposite

universe t a v v' u u'

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [F.IsContinuous J K] {S : Sheaf J RingCat.{t}} {R : Sheaf K RingCat.{t}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{t} J K).obj R)

variable {M : SheafOfModules.{a} R} {A B : GradedAlgebra.{t, a} R}

/-- The direct image of a morphism `M ⟶ A_1`. -/
noncomputable abbrev genSitePushforward (ι : M ⟶ A.piece 1) :
    (_root_.SheafOfModules.pushforward.{a} φ).obj M ⟶ (pushforward φ A).piece 1 :=
  (_root_.SheafOfModules.pushforward.{a} φ).map ι

/-- If the values of `ι` square to zero, then so do those of its direct image. -/
theorem SquareZero.sitePushforward {ι : M ⟶ A.piece 1} (h : SquareZero ι) :
    SquareZero (A := _root_.SheafOfModules.GradedAlgebra.pushforward φ A)
      (genSitePushforward φ ι) :=
  fun V s ↦ h (op (F.obj V.unop)) s

/-- The direct image of a homomorphism of sheaves of graded algebras. -/
noncomputable def UnitalHom.sitePushforward (g : UnitalHom A B) :
    UnitalHom (_root_.SheafOfModules.GradedAlgebra.pushforward φ A)
      (_root_.SheafOfModules.GradedAlgebra.pushforward φ B) where
  app n := (_root_.SheafOfModules.pushforward.{a} φ).map (g.app n)
  map_mul i j V x y := g.map_mul i j (op (F.obj V.unop)) x y
  map_one V := g.map_one (op (F.obj V.unop))

/-- The components of the direct image of `g` are the direct images of those of `g`. -/
@[simp]
theorem UnitalHom.sitePushforward_app (g : UnitalHom A B) (n : ℤ) :
    (g.sitePushforward φ).app n = (_root_.SheafOfModules.pushforward.{a} φ).map (g.app n) := rfl

/-- The direct image of a homomorphism that is invertible in degree `n` is so. -/
instance UnitalHom.isIso_sitePushforward_app (g : UnitalHom A B) (n : ℤ) [IsIso (g.app n)] :
    IsIso ((g.sitePushforward φ).app n) :=
  inferInstanceAs (IsIso ((_root_.SheafOfModules.pushforward.{a} φ).map (g.app n)))

end SheafOfModules.GradedAlgebra

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedSitePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorAlgebraSliceRestriction

/-!
# Pushforward of a sheaf of graded algebras along a continuous functor of sites

Let `F : C ⥤ D` be a continuous functor between sites, let `R` be a sheaf of rings on `D`, let `S`
be a sheaf of rings on `C` and let `φ : S ⟶ F_* R` be a morphism of sheaves of rings. Pushing a
sheaf of `R`-modules forward along `F` and restricting its scalars along `φ` gives a sheaf of
`S`-modules whose sections over `V` are the sections of the original over `F V`. Hence a sheaf of
graded `R`-algebras `A` pushes forward to a sheaf of graded `S`-algebras
`SheafOfModules.GradedAlgebra.pushforward φ A`, each of whose structure maps is the corresponding
one of `A` read at `F V`. This file pushes forward its homomorphisms and generators. The case
`F = Over.forget U`, `φ = 𝟙` is `SheafOfModules.GradedAlgebra.over`.

## Main definitions

* `SheafOfModules.GradedAlgebra.UnitalHom.sitePushforward`: the pushforward of a homomorphism of
  sheaves of graded algebras.
* `SheafOfModules.GradedAlgebra.genSitePushforward`: the pushforward of a degree-one generator.

## Main results

* `SheafOfModules.GradedAlgebra.SquareZero.sitePushforward`: a square-zero degree-one generator
  pushes forward to a square-zero degree-one generator.
* `SheafOfModules.GradedAlgebra.UnitalHom.isIso_sitePushforward_app`: a homomorphism which is an
  isomorphism in degree `n` pushes forward to one which is.

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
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

/-- The pushforward of a degree-one generator `ι : M ⟶ A.piece 1`, as a morphism into
`(pushforward φ A).piece 1`. -/
noncomputable abbrev genSitePushforward (ι : M ⟶ A.piece 1) :
    (_root_.SheafOfModules.pushforward.{a} φ).obj M ⟶ (pushforward φ A).piece 1 :=
  (_root_.SheafOfModules.pushforward.{a} φ).map ι

/-- A square-zero degree-one generator pushes forward to a square-zero degree-one generator. -/
theorem SquareZero.sitePushforward {ι : M ⟶ A.piece 1} (h : SquareZero ι) :
    SquareZero (A := _root_.SheafOfModules.GradedAlgebra.pushforward φ A)
      (genSitePushforward φ ι) :=
  fun V s => h (op (F.obj V.unop)) s

/-- The pushforward of a homomorphism of sheaves of graded algebras: each component is the
pushforward of the corresponding component. -/
noncomputable def UnitalHom.sitePushforward (g : UnitalHom A B) :
    UnitalHom (_root_.SheafOfModules.GradedAlgebra.pushforward φ A)
      (_root_.SheafOfModules.GradedAlgebra.pushforward φ B) where
  app n := (_root_.SheafOfModules.pushforward.{a} φ).map (g.app n)
  map_mul i j V x y := g.map_mul i j (op (F.obj V.unop)) x y
  map_one V := g.map_one (op (F.obj V.unop))

/-- The degree-`n` component of the pushforward of `g` is the pushforward of that of `g`. -/
@[simp]
theorem UnitalHom.sitePushforward_app (g : UnitalHom A B) (n : ℤ) :
    (g.sitePushforward φ).app n = (_root_.SheafOfModules.pushforward.{a} φ).map (g.app n) := rfl

/-- A homomorphism invertible in degree `n` pushes forward to one invertible in degree `n`. -/
instance UnitalHom.isIso_sitePushforward_app (g : UnitalHom A B) (n : ℤ) [IsIso (g.app n)] :
    IsIso ((g.sitePushforward φ).app n) :=
  inferInstanceAs (IsIso ((_root_.SheafOfModules.pushforward.{a} φ).map (g.app n)))

end SheafOfModules.GradedAlgebra

end

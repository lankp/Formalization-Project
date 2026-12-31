/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleAdmissible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleDefs
public import Preliminaries.DifferentialGradedAlgebra.Module.Admissible

/-!
# Admissible short exact sequences of differential graded bimodules

A homomorphism of graded `(A, B)`-bimodules between differential graded bimodules preserves the
degrees and both actions; it need not commute with the differentials. A short exact sequence of
differential graded bimodules is admissible if it splits as a sequence of graded bimodules.

## Main definitions

* `DifferentialGraded.Bimodule.GradedHom`: homomorphisms of graded bimodules
* `DifferentialGraded.Bimodule.Hom.toGradedHom`: the underlying homomorphism of graded bimodules
* `DifferentialGraded.Bimodule.IsAdmissibleShortExact`: admissible short exact sequences

## References

* [Stacks Project, Tag 09JT](https://stacks.math.columbia.edu/tag/09JT)
* [Stacks Project, Tag 0FQL](https://stacks.math.columbia.edu/tag/0FQL)
-/

@[expose] public section

open CategoryTheory

namespace DifferentialGraded

universe u

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)
  (B : DifferentialGradedAlgebra R)

namespace Bimodule

/-- A homomorphism of graded differential graded `(A, B)`-bimodules: a homomorphism of the
underlying graded right `B`-modules which also commutes with the left `A`-action on homogeneous
elements. It is not required to commute with the differentials. -/
@[ext]
structure GradedHom (M N : Bimodule A B) where
  /-- The underlying homomorphism of graded right `B`-modules. -/
  rightHom : DifferentialGradedModule.GradedHom M.rightModule N.rightModule
  /-- Compatibility with the left action, on homogeneous elements. -/
  map_left (n p : ℤ) (a : A.grading n) (x : M.rightModule.grading p) :
    rightHom.toFun
        ((show M.rightModule.grading (p + n) from
          (M.leftAction.1.action n a).v p (p + n) (by lia) x) : M.rightModule.M) =
      ((show N.rightModule.grading (p + n) from
        (N.leftAction.1.action n a).v p (p + n) (by lia)
          ⟨rightHom.toFun x, rightHom.map_grading p x x.property⟩) : N.rightModule.M)

/-- Forget compatibility with the differentials. -/
def Hom.toGradedHom {M N : Bimodule A B} (f : Hom A B M N) : GradedHom A B M N where
  rightHom := f.rightHom.toGradedHom
  map_left := f.map_left

/-- A short exact sequence of differential graded `(A, B)`-bimodules which is split as a sequence
of graded `(A, B)`-bimodules. -/
structure IsAdmissibleShortExact {K L M : Bimodule A B}
    (f : Hom A B K L) (g : Hom A B L M) : Prop where
  /-- The first map is injective. -/
  injective : Function.Injective f.rightHom.toFun
  /-- The second map is surjective. -/
  surjective : Function.Surjective g.rightHom.toFun
  /-- The sequence is exact in the middle. -/
  exact : LinearMap.range f.rightHom.toFun = LinearMap.ker g.rightHom.toFun
  /-- The first map has a graded bimodule retraction. -/
  splitMono : ∃ π : GradedHom A B L K,
    ∀ x : K.rightModule.M, π.rightHom.toFun (f.rightHom.toFun x) = x
  /-- The second map has a graded bimodule section. -/
  splitEpi : ∃ s : GradedHom A B M L,
    ∀ x : M.rightModule.M, g.rightHom.toFun (s.rightHom.toFun x) = x

end Bimodule

end DifferentialGraded

end

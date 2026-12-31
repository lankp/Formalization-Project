/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBridge/Restrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing

/-!
# The restriction of a graded algebra to an open subscheme

Let `A = ⨁_{n ≥ 0} A_n` be a commutative graded `𝒪_S`-algebra with quasi-coherent parts `A_n`, a
`SheafGradedAlgebra` ([Stacks, Tag 01NN]), and let `f : X ⟶ S` be an open immersion. The restriction
`A|_X` is a quasi-coherent graded `𝒪_X`-algebra, and its graded ring of sections over `V` is that of
`A` over `f(V)`.

## Main definitions

* `restrict`: the restriction of a graded algebra along an open immersion.

## Main results

* `restrict_piece`: the homogeneous parts of the restriction are the restrictions of the homogeneous
  parts.
* `restrict_mul_app`: the multiplication of the restriction over `V` is that of `A` over `f ''ᵁ V`.
* `restrict_one`: the unit of the restriction over `V` is that of `A` over `f ''ᵁ V`.
* `restrict_ι_grading_top`: the grading of the ring of global sections of the restriction of `A` to
  an open `U` is that of the ring of sections of `A` over `U`.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace SheafGradedAlgebra

variable {S X : Scheme.{u}} (A : SheafGradedAlgebra S) (f : X ⟶ S) [IsOpenImmersion f]

/-- The restriction of a graded algebra along an open immersion. -/
noncomputable def restrict : SheafGradedAlgebra X where
  piece n := Scheme.Modules.restrict (A.piece n) f
  mul i j :=
    { app V := (A.mul i j).app (f ''ᵁ V)
      map_smul_left V r x y := (A.mul i j).map_smul_left (f ''ᵁ V) ((f.appIso V).inv r) x y
      map_smul_right V r x y := (A.mul i j).map_smul_right (f ''ᵁ V) ((f.appIso V).inv r) x y
      naturality {_ _} h x y := (A.mul i j).naturality (Scheme.Hom.image_mono f h) x y }
  one V := A.one (f ''ᵁ V)
  one_res h := A.one_res (Scheme.Hom.image_mono f h)
  mul_assoc i j k V a b c := A.mul_assoc i j k (f ''ᵁ V) a b c
  one_mul i V a := A.one_mul i (f ''ᵁ V) a
  mul_one i V a := A.mul_one i (f ''ᵁ V) a
  mul_comm i j V a b := A.mul_comm i j (f ''ᵁ V) a b
  negative_isZero n hn :=
    (Scheme.Modules.restrictFunctor f).map_isZero (A.negative_isZero n hn)
  isQuasicoherent n := Scheme.Modules.isQuasicoherent_restrictFunctor f (A.piece n)

/-- The homogeneous parts of the restriction are the restrictions of the homogeneous parts. -/
@[simp] theorem restrict_piece (n : ℤ) :
    (A.restrict f).piece n = Scheme.Modules.restrict (A.piece n) f := rfl

/-- The multiplication of the restriction over `V` is that of `A` over `f ''ᵁ V`. -/
@[simp] theorem restrict_mul_app (i j : ℤ) (V : X.Opens) :
    ((A.restrict f).mul i j).app V = (A.mul i j).app (f ''ᵁ V) := rfl

/-- The unit of the restriction over `V` is that of `A` over `f ''ᵁ V`. -/
@[simp] theorem restrict_one (V : X.Opens) : (A.restrict f).one V = A.one (f ''ᵁ V) := rfl

/-! ### The graded ring of sections of a restriction -/

/-- The graded ring of global sections of the restriction of `A` to an open `U` is the graded ring
of sections of `A` over `U`. -/
theorem restrict_ι_sectionRing_top (U : S.Opens) :
    (A.restrict U.ι).sectionRing ⊤ = A.sectionRing U :=
  congrArg A.sectionRing U.ι_image_top

/-- If `f ''ᵁ V = W`, the grading of the ring of sections of the restriction over `V` is that of `A`
over `W`. -/
theorem restrict_grading_of_image_eq {V : X.Opens} {W : S.Opens} (h : f ''ᵁ V = W) :
    HEq ((A.restrict f).grading V) (A.grading W) := by
  subst h
  rfl

/-- The grading of the ring of global sections of the restriction of `A` to an open `U` is that of
the ring of sections of `A` over `U`. -/
theorem restrict_ι_grading_top (U : S.Opens) :
    HEq ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) (A.grading U) :=
  A.restrict_grading_of_image_eq U.ι U.ι_image_top

end SheafGradedAlgebra

end DCAG.AlgebraicGeometry.RelativeProjBridge

end

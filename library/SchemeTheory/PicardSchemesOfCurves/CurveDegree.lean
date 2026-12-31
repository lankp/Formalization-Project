/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/CurveDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleCohomology.Picard.SmallEtaleAssociatedModulePicard
public import SchemeTheory.Varieties.CurveDegreeTensor.Cohomological
import SchemeTheory.Varieties.Curve.DivisorDegreeTwist

/-!
# The degree homomorphism on the Picard group of a proper scheme of dimension one

Let $X$ be a proper scheme of dimension at most one over a field.  The degree of an invertible
$\mathcal{O}_X$-module depends only on its isomorphism class and is additive in the tensor
product.  It is thus a homomorphism $\deg \colon \operatorname{Pic}(X) \to \mathbb{Z}$, with
kernel $\operatorname{Pic}^0(X)$.

## Main definitions

* `AlgebraicGeometry.picardDegree`: the degree $\operatorname{Pic}(X) \to \mathbb{Z}$.
* `AlgebraicGeometry.picardDegreeZero`: the group $\operatorname{Pic}^0(X)$ of classes of degree
  zero.

## Main results

* `AlgebraicGeometry.picardDegree_classOf`: the degree of the class of $\mathcal{L}$ is $\deg
  \mathcal{L}$.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry.Scheme (ringCatIsSheaf)

universe u

namespace AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.SmallEtale.zariskiPicardAddCommGroup

/-- The Picard group $\operatorname{Pic}(X)$ of a scheme $X$. -/
abbrev schemePicard (X : Scheme.{u}) : Type u :=
  DCAG.SheafOfModules.Picard.PicardGroup X.presheaf (ringCatIsSheaf X)

/-- The class in $\operatorname{Pic}(X)$ of an invertible $\mathcal{O}_X$-module. -/
abbrev schemePicardClassOf (X : Scheme.{u}) (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf (ringCatIsSheaf X) L) :
    schemePicard X :=
  DCAG.SheafOfModules.Picard.classOf X.presheaf (ringCatIsSheaf X) L hL

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (hdim : topologicalKrullDim X ≤ 1)

/-- An $\mathcal{O}_X$-module that is invertible for the tensor product with it is invertible for
the universal tensor product. -/
theorem isInvertible_of_stacks_isInvertible (X : Scheme.{u}) (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf (ringCatIsSheaf X) L) :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := hL

/-- The degree of a Picard class on a proper scheme of dimension at most one over a field,
computed on an invertible module in the class. -/
def picardDegreeFun (x : schemePicard X) : ℤ :=
  letI := isInvertible_of_stacks_isInvertible X
    (DCAG.SheafOfModules.Picard.exists_classOf_eq X.presheaf (ringCatIsSheaf X) x).choose
    (DCAG.SheafOfModules.Picard.exists_classOf_eq X.presheaf
      (ringCatIsSheaf X) x).choose_spec.choose
  invertibleCurveDegree k f hdim
    (DCAG.SheafOfModules.Picard.exists_classOf_eq X.presheaf (ringCatIsSheaf X) x).choose

/-- The degree of the class of an invertible module $\mathcal{L}$ is $\deg \mathcal{L}$. -/
theorem picardDegreeFun_classOf (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf (ringCatIsSheaf X) L) :
    letI := isInvertible_of_stacks_isInvertible X L hL
    picardDegreeFun k f hdim (schemePicardClassOf X L hL) = invertibleCurveDegree k f hdim L := by
  let := isInvertible_of_stacks_isInvertible X L hL
  set x := schemePicardClassOf X L hL with hx
  obtain ⟨e⟩ := (DCAG.SheafOfModules.Picard.classOf_eq_classOf_iff X.presheaf
      (ringCatIsSheaf X) _ L
      (DCAG.SheafOfModules.Picard.exists_classOf_eq X.presheaf
        (ringCatIsSheaf X) x).choose_spec.choose hL).1
    ((DCAG.SheafOfModules.Picard.exists_classOf_eq X.presheaf
      (ringCatIsSheaf X) x).choose_spec.choose_spec.trans hx)
  let := isInvertible_of_stacks_isInvertible X
    (DCAG.SheafOfModules.Picard.exists_classOf_eq X.presheaf (ringCatIsSheaf X) x).choose
    (DCAG.SheafOfModules.Picard.exists_classOf_eq X.presheaf
      (ringCatIsSheaf X) x).choose_spec.choose
  exact invertibleCurveDegree_eq_of_iso k f hdim e

/-- The degree of Picard classes is additive. -/
theorem picardDegreeFun_add (x y : schemePicard X) :
    picardDegreeFun k f hdim (x + y) =
      picardDegreeFun k f hdim x + picardDegreeFun k f hdim y := by
  obtain ⟨L, hL, rfl⟩ :=
    DCAG.SheafOfModules.Picard.exists_classOf_eq X.presheaf (ringCatIsSheaf X) x
  obtain ⟨N, hN, rfl⟩ :=
    DCAG.SheafOfModules.Picard.exists_classOf_eq X.presheaf (ringCatIsSheaf X) y
  have hLN := DCAG.SheafOfModules.tensorProduct_isInvertible X.presheaf
    (ringCatIsSheaf X) L N
  let := isInvertible_of_stacks_isInvertible X L hL
  let := isInvertible_of_stacks_isInvertible X N hN
  let := isInvertible_of_stacks_isInvertible X _ hLN
  rw [DCAG.SheafOfModules.Picard.classOf_tensor X.presheaf (ringCatIsSheaf X) L N
    hL hN hLN, picardDegreeFun_classOf k f hdim _ hLN, picardDegreeFun_classOf k f hdim L hL,
    picardDegreeFun_classOf k f hdim N hN]
  exact invertibleCurveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one k f hdim L N

/-- The degree homomorphism $\deg \colon \operatorname{Pic}(X) \to \mathbb{Z}$ of a proper scheme
of dimension at most one over a field. -/
def picardDegree : schemePicard X →+ ℤ :=
  AddMonoidHom.mk' (picardDegreeFun k f hdim) (picardDegreeFun_add k f hdim)

/-- The degree of the class of an invertible module $\mathcal{L}$ is $\deg \mathcal{L}$. -/
theorem picardDegree_classOf (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf (ringCatIsSheaf X) L) :
    letI := isInvertible_of_stacks_isInvertible X L hL
    picardDegree k f hdim (schemePicardClassOf X L hL) = invertibleCurveDegree k f hdim L :=
  picardDegreeFun_classOf k f hdim L hL

/-- The group $\operatorname{Pic}^0(X)$ of Picard classes of degree zero. -/
def picardDegreeZero : AddSubgroup (schemePicard X) :=
  (picardDegree k f hdim).ker

/-- A class lies in $\operatorname{Pic}^0(X)$ if and only if its degree is zero. -/
@[simp] theorem mem_picardDegreeZero_iff (x : schemePicard X) :
    x ∈ picardDegreeZero k f hdim ↔ picardDegree k f hdim x = 0 :=
  Iff.rfl

end AlgebraicGeometry

end

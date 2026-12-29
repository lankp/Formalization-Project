/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ProbeKilling.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Building an object out of a semi-orthogonal family by killing morphisms

Let `C` be a pretriangulated category, linear over a field `k`, and let `P₀, …, P_{N-1}` be
objects of `C` such that

* every nonzero endomorphism of `Pₐ` is an isomorphism, `Pₐ ≠ 0`, and `Hom(Pₐ, Pₐ[m]) = 0` for
  `m ≠ 0`;
* `Hom(P_b, Pₐ[j]) = 0` for all `j` whenever `b < a`;
* the `Pₐ` detect a class `QC` of objects: an object of `QC` receiving no nonzero morphism from
  any shift of any `Pₐ` is zero.

If an object `Y` of `QC` has finite-dimensional total `Hom` from each `Pₐ` (measured, more
generally, through a fully faithful shift-compatible functor, see `Probe`), then `Y` lies in
every class of objects which contains the zero objects and the shifts of the `Pₐ` and is closed
under extensions. The proof kills the morphisms out of `P₀` one at a time by cones, then those
out of `P₁`, and so on; the semi-orthogonality makes each stage leave the earlier ones killed,
and the detection hypothesis shows that what remains at the end is zero. This is the argument
by which an exceptional collection generating a triangulated category generates it by finitely
many extensions.

## Main definitions

* `DCAG.Triangulated.ProbeKilling.Probe`: an object `P` together with a fully faithful,
  additive, shift-compatible functor `G` and an isomorphism `G P ≅ U`; the morphisms
  `P ⟶ Y[j]` are then measured as the `k`-vector spaces `U ⟶ (G Y)[j]`.

## Implementation notes

The measuring functor `G` is part of the data so that finiteness can be read on morphism spaces
whose `k`-linear structure is the ambient one, without asking `G` to be `k`-linear: the
morphisms `P ⟶ Y[j]` and `U ⟶ (G Y)[j]` correspond bijectively through `G`, the bijections
carry composition with a morphism to composition with its image, and only exactness and
vanishing are ever transported along them. Dimensions are only taken on the `U`-side, where
every map in sight is a composition and hence `k`-linear. With `G` the identity functor and
`U = P` this is the plain statement about `Hom(P, Y[j])`.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace DCAG.Triangulated.ProbeKilling

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### Probes -/

/-- A *probe*: an object `P` of `C`, an additive, fully faithful, shift-compatible endofunctor
`G` of `C`, and an isomorphism `G P ≅ U`. The morphisms `P ⟶ Y[j]` are read through `G` as
morphisms `U ⟶ (G Y)[j]`, and it is on those that dimensions are taken. -/
structure Probe (C : Type u) [Category.{v} C] [Preadditive C] [HasShift C ℤ] where
  /-- The object whose morphisms into shifts are to be killed. -/
  P : C
  /-- The object out of which the morphisms are measured. -/
  U : C
  /-- The measuring functor. -/
  G : C ⥤ C
  /-- The measuring functor commutes with the shifts. -/
  [commShift : G.CommShift ℤ]
  /-- The measuring functor is additive. -/
  [additive : G.Additive]
  /-- The measuring functor is fully faithful. -/
  ff : G.FullyFaithful
  /-- The measuring functor carries `P` to `U`. -/
  ι : G.obj P ≅ U

attribute [instance] Probe.commShift Probe.additive

namespace Probe

variable (p : Probe C)

/-- The morphisms `P ⟶ Y[j]` read as morphisms `U ⟶ (G Y)[j]`. -/
noncomputable def read (Y : C) (j : ℤ) : (p.P ⟶ Y⟦j⟧) ≃ (p.U ⟶ (p.G.obj Y)⟦j⟧) :=
  p.ff.homEquiv.trans (p.ι.homFromEquiv.trans ((p.G.commShiftIso j).app Y).homToEquiv)

end Probe

end DCAG.Triangulated.ProbeKilling

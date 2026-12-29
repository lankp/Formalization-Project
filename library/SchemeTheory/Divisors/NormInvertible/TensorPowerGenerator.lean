/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormInvertible/TensorPowerGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication

/-!
# Local generators of the tensor powers of an invertible module

Let `(X, 𝒪_X)` be a ringed space, let `L` be an invertible sheaf of `𝒪_X`-modules and let `U` be
an open of `X`. A section `s ∈ L(U)` *generates* `L` on `U` when multiplication by `s` is a
bijection `𝒪_X(V) → L(V)` for every `V ≤ U` (`DCAG.SheafOfModules.GeneratorSections`). This
file propagates such a section up the tower of tensor powers: it builds, for every `n : ℕ`, a
generator of `L^{⊗ n}` on `U` out of a generator of `L` on `U`, and computes the transition unit
of two of them to be the `n`-th power of the transition unit downstairs.

The second statement is what the degree formula `Norm_f(f^* 𝒩) ≅ 𝒩^{⊗ d}` of
[Stacks, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY) needs: the norm of a transition
unit pulled back along a degree-`d` morphism is its `d`-th power, so the two sides of that
formula are compared by recognizing a `d`-th power of transition units as the transition units of
a `d`-th tensor power.

## Which tensor power

`DCAG.SheafOfModules.Invertible.tensorPowerModule' L (n : ℤ)`, the integer tensor power of Tag
01CU ascribed at `SheafOfModules (structureSheafRing X)`. The successor comparison
`DCAG.SheafOfModules.Invertible.tensorPowerSuccIso` is stated for
`TensorSheafification.tensorSheaf X.presheaf (structureSheafRing X).property`, while
`tmulGenerator` is stated for `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf X`;
the two are **equal by `rfl`**, so the induction step below composes them with no bridging lemma,
exactly as `StacksFrontier.AlgebraicGeometry.NormInvertible.TensorAdditive` does.

## Main definitions

* `DCAG.SheafOfModules.tensorPowerZeroIso`: the zeroth tensor power is the structure sheaf,
  with the natural-number exponent `((0 : ℕ) : ℤ)`.
* `DCAG.SheafOfModules.tensorPowerSuccNatIso`: the successor comparison
  `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}` at natural-number exponents.
* `DCAG.SheafOfModules.tensorPowerGenerator`: **a generator of `L` over `U` gives a generator
  of `L^{⊗ n}` over `U`.**

## Main results

* `DCAG.SheafOfModules.generatorOfIso_restrict`: the generator supplied by a trivialization
  commutes with restriction.

## Implementation notes

The exponents are natural numbers cast into `ℤ`, not integers: the recursion is on `ℕ` with
`DCAG.SheafOfModules.Invertible.tensorPower_zero` as its base and
`DCAG.SheafOfModules.Invertible.tensorPowerSuccIso` as its step, which is the shape in which
`StacksFrontier.AlgebraicGeometry.NormAmple.TensorPower` already runs this induction.
Negative exponents are not needed and are not treated. The cast bookkeeping is done once, in
`tensorPowerZeroIso` and `tensorPowerSuccNatIso`, through
`DCAG.SheafOfModules.Invertible.tensorPowerReindex` and `eqToIso`, so that the three statements
below mention no reindexing at all.

At `n = 0` the generator is the image of the unit section under the trivialization and therefore
does **not** depend on the given generator `s`. Both tensor-power generators in the ratio law are
then literally the same term, which is why `DCAG.SheafOfModules.generatorRatioUnit_self`
closes the base case; the base case of the restriction law is the one new fact needed,
`generatorOfIso_restrict`, which is naturality of the trivialization together with
`map_one` on the structure sheaf.

Every step is term mode or `congrArg`/`congrArg₂` under the two generator constructors. `rw` is
avoided on the generator equalities: the recursion equations hold by `rfl` but their patterns
print identically to the goal, and the `congrArg` idiom of
`DCAG.Divisors.generatorRestrict_tensorNormGen` is what keeps the rewrites addressed to the
right subterm.

No `@[stacks]` attribute is placed: this is an ingredient of Tag 0BCY, not any clause of it.

## References

* [Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}}

/-- The generator supplied by a trivialization commutes with restriction: it is the image of the
unit section, and the trivialization is natural. -/
theorem generatorOfIso_restrict (L : SheafOfModules.{u} (structureSheafRing X))
    (e : L ≅ _root_.SheafOfModules.unit (structureSheafRing X)) {U V : Opens X.carrier}
    (h : V ≤ U) :
    generatorRestrict L h (generatorOfIso L (U := U) e) = generatorOfIso L (U := V) e := by
  refine Subtype.ext ?_
  let oneU : (structureSheafRing X).obj.obj (op U) := 1
  let oneV : (structureSheafRing X).obj.obj (op V) := 1
  have hmap : (structureSheafRing X).obj.map (homOfLE h).op oneU = oneV :=
    ((structureSheafRing X).obj.map (homOfLE h).op).hom.map_one
  refine (PresheafOfModules.naturality_apply e.inv.val (homOfLE h).op oneU).symm.trans ?_
  change e.inv.val.app (op V) ((structureSheafRing X).obj.map (homOfLE h).op oneU) =
    e.inv.val.app (op V) oneV
  rw [hmap]

variable (L : SheafOfModules.{u} (structureSheafRing X))
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X).property L]

/-- The zeroth tensor power of `L` is the structure sheaf, at the natural-number exponent
`((0 : ℕ) : ℤ)` in which the induction below runs. -/
noncomputable def tensorPowerZeroIso :
    Invertible.tensorPowerModule' L ((0 : ℕ) : ℤ) ≅
      _root_.SheafOfModules.unit (structureSheafRing X) :=
  Invertible.tensorPowerReindex X.presheaf (structureSheafRing X).property L Nat.cast_zero ≪≫
    eqToIso (Invertible.tensorPower_zero X.presheaf (structureSheafRing X).property L)

/-- The successor comparison `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}` at natural-number exponents. -/
noncomputable def tensorPowerSuccNatIso (n : ℕ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
      ((Invertible.tensorPowerModule' L (n : ℤ)))).obj (L)) ≅
      Invertible.tensorPowerModule' L ((n + 1 : ℕ) : ℤ) := by
  have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := Nat.cast_succ n
  exact Invertible.tensorPowerSuccIso X.presheaf (structureSheafRing X).property L (n : ℤ) ≪≫
    eqToIso (congrArg (Invertible.tensorPower X.presheaf (structureSheafRing X).property L)
      hcast.symm)

/-- A generator of `L` over `U` gives a generator of `L^{⊗ n}` over `U`. -/
noncomputable def tensorPowerGenerator {U : Opens X.carrier} (s : GeneratorSections X L U)
    (n : ℕ) : GeneratorSections X (Invertible.tensorPowerModule' L (n : ℤ)) U :=
  Nat.rec (motive := fun k => GeneratorSections X (Invertible.tensorPowerModule' L (k : ℤ)) U)
    (generatorOfIso _ (tensorPowerZeroIso L))
    (fun k g => generatorMapIso (tensorPowerSuccNatIso L k) U (tmulGenerator g s)) n

end DCAG.SheafOfModules

end

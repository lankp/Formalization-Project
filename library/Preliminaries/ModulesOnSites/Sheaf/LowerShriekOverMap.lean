/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LowerShriekOverMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LowerShriek
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekForgetLocalized

/-!
# Lower shriek along postcomposition agrees on underlying abelian sheaves

Let `f : T ⟶ S` be a morphism of a category `C`, let `u = Over.map f : C/T ⥤ C/S` be
postcomposition with `f`, and let the two slices carry topologies for which `u` is continuous
and cocontinuous, so that `u` induces a morphism of topoi `g : Sh(C/T) ⟶ Sh(C/S)` whose inverse
image is restriction along `u`. For a sheaf of rings `O` on `C/S` with `O_T = g^{-1} O`, lower
shriek on modules of Stacks 0797 then has the lower shriek of abelian sheaves as its underlying
abelian sheaf.

This is the hypothesis of the Stacks 0798 criterion
`DCAG.SheafOfModules.isIso_lowerShriekForgetComparison_of_sliceEquivalence` verified for
postcomposition: the criterion asks every slice functor `Over.post u` of the functor of sites to
be an equivalence, and for `u = Over.map f` the slice of `C/T` at an object `x` and the slice of
`C/S` at `u(x)` are both the slice of `C` at the underlying object `x.left`.

## Main results

* `DCAG.SheafOfModules.isEquivalence_overPost_overMap`: every slice functor of
  postcomposition is an equivalence.

## Implementation notes

That `Over.post (Over.map f)` is an equivalence is proved by cancellation rather than by
exhibiting the functor: composing it with the slice functor of `Over.forget S` gives, on the
nose, the slice functor of `Over.forget T`, because `Over.post` is functorial in the functor
(`CategoryTheory.Over.post_comp`) and `Over.map f ⋙ Over.forget S = Over.forget T`. Both of
those slice functors are iterated-slice equivalences by
`DCAG.SheafOfModules.isEquivalence_overPost_overForget`, so the remaining factor is an
equivalence.

The identification of the two lower shrieks is stated for `DCAG.SheafOfModules.lowerShriek`,
the explicit sheafification-of-a-pushforward model of Stacks 0797, while the comparison
transformation of Stacks 0798 is stated for the abstract left adjoint
`SheafOfModules.pullback`; the two are interchanged by
`DCAG.SheafOfModules.lowerShriekIsoPullback`, the uniqueness isomorphism of a left adjoint.
That crossing is between two spellings of the *module* lower shriek and leaves the abelian side
alone, so it is a single whiskering and not a composite of crossings.

## References

* [Stacks Project, Tag 0797](https://stacks.math.columbia.edu/tag/0797)
* [Stacks Project, Tag 0798](https://stacks.math.columbia.edu/tag/0798)
-/

@[expose] public noncomputable section

open CategoryTheory

universe r v v₁ u₁

namespace DCAG.SheafOfModules

/-- Every slice functor of postcomposition `Over.map f : C/T ⥤ C/S` is an equivalence: the
slice of `C/T` at `x` and the slice of `C/S` at `(Over.map f) x` are both the slice of `C` at
`x.left`.

Composing with the slice functor of `Over.forget S` gives the slice functor of `Over.forget T`
on the nose, and those two are iterated-slice equivalences. -/
theorem isEquivalence_overPost_overMap {C : Type u₁} [Category.{v₁} C] {T S : C} (f : T ⟶ S)
    (x : Over T) : (Over.post (X := x) (Over.map f)).IsEquivalence := by
  have : (Over.post (X := (Over.map f).obj x) (Over.forget S)).IsEquivalence :=
    isEquivalence_overPost_overForget S _
  have : (Over.post (X := x) (Over.map f) ⋙
      Over.post (X := (Over.map f).obj x) (Over.forget S)).IsEquivalence := by
    have h : Over.post (X := x) (Over.map f) ⋙
        Over.post (X := (Over.map f).obj x) (Over.forget S) =
        Over.post (X := x) (Over.forget T) := rfl
    rw [h]
    exact isEquivalence_overPost_overForget T x
  exact Functor.isEquivalence_of_comp_right _
    (Over.post (X := (Over.map f).obj x) (Over.forget S))

end DCAG.SheafOfModules

end

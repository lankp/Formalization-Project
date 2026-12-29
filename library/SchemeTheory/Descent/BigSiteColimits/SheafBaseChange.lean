/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/SheafBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.BaseChangeComparison

/-!
# The sections of a presented sheaf of modules over a covering object are a base change

Let `R` be a sheaf of rings on a site, let a sheaf of modules `N` over `R` be presented as the
cokernel of a map between two coproducts `Q` and `P` of copies of the universe lift of the
structure sheaf, and let `h : W ⟶ T` be a morphism of the site.  Write `A` for a commutative
ring acting on the sections over `T` and `B` for one acting on the sections over `W`.  This file
assembles, from the two ingredients the rest of the development supplies, the comparison

```
B ⊗[A] N(T) ≃ₗ[B] N(W)
```

carrying `1 ⊗ₜ n` to the restriction of `n` along `h`.  The two ingredients are:

* *bases.*  Over an object all of whose covering sieves contain a finite covering family the
  sections of a coproduct of copies of the structure sheaf are the finitely supported families
  of sections of the structure sheaf, so the tautological generators are a basis
  (`SheafOfModules.tautBasis`).  Four such bases — for `Q` and for `P`, over `T` and over `W` —
  are the input here; `Module.Basis.mapCoeffs` is what transports a basis over the ring of
  sections of the structure sheaf to one over the commutative ring the caller has identified
  that ring with, and the hypotheses below ask only that the basis vectors are the tautological
  generators.
* *exactness of the sections of the presentation at `T` and at `W`*: the presenting map is
  surjective on the sections over either object, it kills the composite with the relation map,
  and over `W` a section it kills is a value of the relation map.  These are four statements
  about one presentation at one object; none of them compares sections at two different objects,
  and no flatness is involved.

Everything else is `Module.BaseChange.bijective_liftBaseChange_of_presentation`, a diagram chase
using from the theory of the tensor product only that a surjection stays surjective after
tensoring.  The restriction maps of the three sheaves supply the two commuting squares by their
compatibility with the tautological generators, which is
`SheafOfModules.restrict_tautGen` and needs no hypothesis at all.

The last result of the file feeds the comparison back into
`SheafOfModules.detectsRange_of_baseChangeEquiv`: if `B` is in addition faithfully flat over `A`,
then the presenting morphism detects images along `h`, so a section of `N` over `T` which lifts
over `W` lifts over `T`.

## Main results

* `SheafOfModules.bijective_liftBaseChange_of_tautBasis`: a coproduct of copies of the structure
  sheaf whose sections over `T` and over `W` have the tautological generators as bases has its
  sections over `W` the base change of its sections over `T`.

## Implementation notes

The commutative rings, the module structures on the sections and the readings of the morphisms of
sheaves as maps of those modules are all taken as explicit data, as in
`SchemeTheory.Descent.BigSiteColimits.H1Vanishing`: a
`SheafOfModules.{m} R` has `R : Sheaf J RingCat`, so its sections carry a ring and nothing more,
while a base change needs a commutative ring and an algebra, and on a big site of schemes those
are present only through `CategoryTheory.forget₂ CommRingCat RingCat`, which instance search does
not unfold.

The two morphisms of sheaves of modules making up the presentation do not appear in the
statements of the first three results: what those results use of them is the two commuting
squares and the four exactness properties, all of which are properties of the maps of modules.
Only `SheafOfModules.detectsRange_of_presentation`, whose conclusion is about a morphism of
sheaves, mentions one.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w u v r t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  {T W : C}

/-- **A coproduct of copies of the structure sheaf has its sections over `W` the base change of
its sections over `T`**, as soon as the tautological generators are a basis over either object.
Restriction carries the tautological generator indexed by `i` over `T` to the one over `W`
(`SheafOfModules.restrict_tautGen`), so it matches the two bases, and a map matching a basis of
the source with a basis of the target exhibits the target as a base change. -/
theorem bijective_liftBaseChange_of_tautBasis {I : Type w} {M : SheafOfModules.{max t r} R}
    (μ : ∀ _ : I, uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ M) (h : W ⟶ T)
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module A (M.val.obj (op T))] [Module A (M.val.obj (op W))] [Module B (M.val.obj (op W))]
    [IsScalarTower A B (M.val.obj (op W))]
    (basT : Module.Basis I A (M.val.obj (op T))) (basW : Module.Basis I B (M.val.obj (op W)))
    (hbasT : ∀ i, basT i = tautGen μ i (op T)) (hbasW : ∀ i, basW i = tautGen μ i (op W))
    (rM : M.val.obj (op T) →ₗ[A] M.val.obj (op W))
    (hrM : ∀ x, rM x = M.val.restrictₛₗ h.op x) :
    Function.Bijective (rM.liftBaseChange B) :=
  Module.BaseChange.bijective_liftBaseChange_of_basis basT basW rM fun i => by
    rw [hbasT, hrM, restrict_tautGen, hbasW]

end SheafOfModules

end

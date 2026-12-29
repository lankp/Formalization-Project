/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/ExtVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Center.Linear
public import Preliminaries.Tags.StacksAttribute

/-!
# Vanishing of `Ext` below the length of a regular sequence of global functions

Let `X` be a scheme, let `N` and `E` be `𝒪_X`-modules and let `f_1, …, f_c ∈ Γ(X, 𝒪_X)` be
global functions such that

* each `f_j` annihilates `N`, and
* `f_1, …, f_c` is a weakly regular sequence on `E`: multiplication by `f_1` is injective on
  `E`, multiplication by `f_2` is injective on `E/f_1E`, and so on.

Then `Ext^q_{𝒪_X}(N, E) = 0` for every `q < c`.

The engine is two steps on the long exact sequence of `Ext` attached to
`0 → E --f--> E → E/fE → 0`, for `f` acting injectively on `E` and as zero on every
`Ext`-group out of `N`: in degree `0` injectivity of `f` on `E` forces `Hom(N, E) = 0`, and in
degree `q + 1` the group `Ext^{q+1}(N, E)` is a quotient of `Ext^q(N, E/fE)`. Both are proved
here for an arbitrary abelian category and an element of its centre, which is the form the
`𝒪_X`-module statement instantiates: a global function acts on every `𝒪_X`-module naturally,
hence as an element of the centre of `𝒪_X`-modules.

## Main definitions

* `DCAG.RegularSequence.globalSmulCenter`: a global function on a scheme, as an element of
  the centre of the category of `𝒪_X`-modules — multiplication by it on every `𝒪_X`-module at
  once.

## Implementation notes

No declaration here carries a `@[stacks 0G5I]` attribute. [Stacks, Tag 0G5I] states the
vanishing for a closed immersion `i : Z → X` which is *regular of codimension `c`*, `E`
locally free and `N = i_*F`, and its proof has two halves. What is proved here is the second
half, steps 2–5 of that proof — the induction along a regular sequence — in a form that needs
neither local freeness of `E` (weak regularity of the sequence on `E` is the hypothesis the
induction actually uses), nor that `N` be a pushforward (annihilation by the sequence is what
is used), nor that `X` be affine. The missing half is step 1, the reduction "it suffices to
prove this affine locally on `X`", which is the local-to-global spectral sequence of `Ext`,
[Stacks, Tag 0BQP]; this library has that tag's Ext sheaves and the second page
`H^p(X, SheafExt^q(K, L))` of its spectral sequence
(`DCAG.SheafOfModules.derivedSheafExt` and
`DCAG.SheafOfModules.hypercohomologySpectralSequence_e₂_derivedSheafExt`) but not the
convergence to `Ext^{p + q}` that the reduction consumes, and the regular sequence of
Tag 0G5I exists only locally on `X`, so the statement below cannot be specialised to the tag
without it.

The centre of the category is used rather than a `CategoryTheory.Linear` structure on
`𝒪_X`-modules over `Γ(X, 𝒪_X)`: the two steps need only that one morphism is natural in the
module, and `CategoryTheory.Linear.ofRingMorphism` recovers the scalar action on `Ext`-groups
from the centre inside the proof, so no linear structure is imposed on `X.Modules` globally.

`IsWeaklyRegularOn` takes the quotient as `CategoryTheory.Limits.cokernel` of multiplication,
so `E/(f_1, …, f_j)E` is the iterated cokernel and no quotient construction is chosen.

## References

* [Stacks Project, Tag 0G5I](https://stacks.math.columbia.edu/tag/0G5I)
* [Stacks Project, Tag 0BQP](https://stacks.math.columbia.edu/tag/0BQP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe w v u

namespace DCAG.RegularSequence

/-! ### The two steps of the induction, in an abelian category -/

attribute [local instance] HasExt.standard

/-! ### Multiplication by a global function on all `𝒪_X`-modules at once -/

variable (X : Scheme.{u})

/-- Multiplication by a global function `r ∈ Γ(X, 𝒪_X)` on every `𝒪_X`-module, as an element
of the centre of the category of `𝒪_X`-modules: on sections over `U` it is multiplication by
the restriction of `r` to `U`. -/
def globalSmulCenter (r : Γ(X, ⊤)) : CatCenter X.Modules := .of
  { app M := (⟨{
    app := fun U => by
      letI : CommRing (X.ringCatSheaf.obj.obj U) :=
        inferInstanceAs (CommRing (X.presheaf.obj U))
      exact ModuleCat.ofHom
        (X.ringCatSheaf.obj.map U.unop.leTop.op r •
          LinearMap.id (R := X.ringCatSheaf.obj.obj U) (M := M.val.obj U))
    naturality := fun {U V} f => by
      ext x
      change X.ringCatSheaf.obj.map V.unop.leTop.op r • (M.val.map f).hom x =
        (M.val.map f).hom (X.ringCatSheaf.obj.map U.unop.leTop.op r • x)
      rw [M.val.map_smul]
      congr 1
      exact congrArg (fun g => RingCat.Hom.hom g r)
        (X.ringCatSheaf.obj.map_comp U.unop.leTop.op f) }⟩ : M ⟶ M)
    naturality {M N} φ := by
      ext U x
      exact ((φ.val.app (.op U)).hom.map_smul _ x).symm }

/-- On sections, the centre element `globalSmulCenter X r` is multiplication by the restriction
of `r`. -/
theorem globalSmulCenter_app_app (r : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens) (m : Γ(M, U)) :
    ((globalSmulCenter X r).app M).app U m = X.presheaf.map U.leTop.op r • m := rfl

end DCAG.RegularSequence

end

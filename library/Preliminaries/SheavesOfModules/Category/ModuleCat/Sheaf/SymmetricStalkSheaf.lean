/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricStalkSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerComparison
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerStalk
public import Preliminaries.Tags.StacksAttribute

/-!
# Tag 01CH, symmetric clause: the stalk of a symmetric power of a sheaf of modules

Let `X` be a topological space, `O♯` a sheaf of commutative rings on it, `M` a sheaf of
`O♯`-modules and `A` a symmetric algebra of `M` in the sense of Stacks Section 17.21. Stacks Tag
01CH asserts canonical isomorphisms of `O_x`-modules between the stalk of each of `T(M)`,
`Sym(M)`, `⋀(M)` and the corresponding construction applied to the stalk `M_x`. This file proves
the symmetric assertion in each graded degree:

`(Symⁿ M)_x ≅ Symⁿ_{O_x}(M_x)`,

together with the formula that pins the isomorphism down: it carries the germ at `x` of the local
section `s₀ ⋯ sₙ₋₁` of `Symⁿ M` to the product of the germs of the `sᵢ`.

The proof is the composition Stacks gives. Tag 01CG
(`SheafOfModules.symmetricPower_isSheafification`, with
`SheafOfModules.symPowCmp_eq_sheafifyUnit_comp` the factorization it rests on) says that `Symⁿ M`
is the sheafification of the presheaf `U ↦ Symⁿ_{O♯(U)}(M(U))`, with the comparison morphism
`SheafOfModules.GradedAlgebra.symPowCmp` as the sheafification map. Sheafification does not change
stalks. And the stalk of that presheaf is `Symⁿ` of the stalk, which is
`PresheafOfModules.symPowStalkEquiv` in
`Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerStalk`.

## Implementation notes

**Which clause of Tag 01CH is proved, and which are open.** Tag 01CH makes three assertions. Only
the symmetric one is treated here, and only in each fixed graded degree: the statement proved is
`(Symⁿ M)_x ≅ Symⁿ(M_x)` for every `n`.

The ungraded symmetric assertion `Sym(M)_x ≅ Sym(M_x)` is proved from this one in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraStalkUngraded`, as
`SheafOfModules.symmetricAlgebra_stalk`. The sheaf of modules underlying `Sym(M)` is the
coproduct `SheafOfModules.TensorExteriorSymmetricAlgebras.symmetricAlgebraSheaf`, whose stalk is
the direct sum of the stalks of the pieces because the module stalk functor preserves colimits
(`AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits` in
`Preliminaries.SheavesOfModules.Colimits`, which carries `@[stacks 01AH]`), and
`SymmetricAlgebra.directSumSymmetricPowerEquiv` in
`Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraGrading` reassembles
`⨁ n, Symⁿ(M_x)` into `Sym(M_x)`.

The tensor assertion is proved in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerStalk`: degreewise as
`SheafOfModules.tensorPower_stalk` and ungraded as `SheafOfModules.tensorAlgebra_stalk`, both
pinned on germs of ordered tensors of local sections. The exterior assertion is proved in each
graded degree, as `PresheafOfModules.extPowStalkEquivOfStalkIso` in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk`, and ungraded as
`SheafOfModules.exteriorAlgebra_stalk` in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded`, which obtains the
passage
from graded to ungraded from `SheafOfModules.stalkCoprodEquiv`. Note that it is the three
*ungraded* isomorphisms that the source asserts; the degreewise statement proved here is this
library's clause convention, a strictly stronger input rather than one of the source's three.

**The symmetric algebra is a hypothesis, not a chosen term**, exactly as in
`SheafOfModules.symmetricPower_isSheafification`: Section 17.21 pins it only up to canonical
isomorphism. `SheafOfModules.isSymmetricAlgebra_sectionwiseSymmetricAlgebra_val` shows the
hypothesis is satisfiable for every `M`, and
`SheafOfModules.TensorExteriorSymmetricAlgebras.symmetricPowerStalkEquiv` discharges it from a
package of the three algebras.

**Every degree is a variable.** No statement below instantiates a numeral degree.
`SymmetricAlgebra R N` is a reducible abbreviation for a `RingCon` quotient of `TensorAlgebra R N`,
so with a numeral degree `whnf` unfolds `SymPow.symmetricPower (1 + 1)` through `Submodule.mul`
and `Submodule.span` into that quotient; this is fatal while elaborating a *statement*, not only
in a proof. The one numeral that appears, in `gen : M ⟶ A.piece 1`, is the degree of a piece of an
*abstract* sheaf of graded algebras, where there is nothing to unfold — the same device
`SheafOfModules.GradedAlgebra.mul_congr` uses.

**Two spellings of the stalk of a sheaf of modules.** `PresheafOfModules.stalkLinearEquiv` is
stated for presheaves of modules over `O♯.obj ⋙ forget₂ CommRingCat RingCat`, so the morphisms fed
to it are first moved along `PresheafOfModules.restrictScalars` by `valPresheafMapIso`; the
statements, however, are phrased with `N.val.presheaf` rather than
`(SheafOfModules.valPresheaf _ N).presheaf`, the two being the same presheaf of abelian groups.
Similarly `symPowStalkEquivOfIso` takes its hypothesis as an isomorphism onto
`(PresheafOfModules.moduleSheafification _ (𝟙 O♯.obj)).obj (PresheafOfModules.symPow n F)`, which
is the degree-`n` piece of `SheafOfModules.sectionwiseSymmetricAlgebra` by `rfl`, and that is how
`SheafOfModules.symmetricPieceIso` is accepted for it. Each such bridge is isolated in its own
declaration and used through its ascribed type: both the sheafification unit written as
`CategoryTheory.toSheafify` and the symmetric powers written with an unpinned universe exhaust the
heartbeat limit when the elaborator is left to reconcile them inside a larger term.

**Universes.** The space, the ring and the module universe are all `u`. That is forced, not
chosen: Mathlib's instance `Module (R.stalk x) ↑(TopCat.Presheaf.stalk F.presheaf x)` in
`Mathlib/Algebra/Category/ModuleCat/Stalk.lean` exists at no other combination, which is the
constraint already recorded in
`Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerStalk`. Independently,
`SheafOfModules.symmetricPieceIso` is stated at `GradedAlgebra.{w, w}`, so the ring and module
universes of the symmetric algebra agree there too. Tag 01CH is stated in the equal-universe case
and nothing the source says is narrowed.

## References

* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace CategoryTheory.Sheaf

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}

/-! ### The sheafification unit is a stalk isomorphism -/

/-- **The sheafification unit of a presheaf of modules is a stalk isomorphism.** The underlying
morphism of presheaves of abelian groups of the unit of
`PresheafOfModules.sheafificationAdjunction` is `CategoryTheory.toSheafify` — Mathlib's
`PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app`, which holds by `rfl` — and
that morphism induces an isomorphism on stalks. -/
theorem isIso_stalkFunctor_map_sheafifyUnit
    (M : PresheafOfModules.{u} (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (x : ↥X) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map
        (PresheafOfModules.sheafifyUnit
          (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj)) M))) :=
  PresheafOfModules.isIso_stalkFunctor_map_toSheafify x M.presheaf

end SheafOfModules

end

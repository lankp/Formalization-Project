/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorStalkUngraded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricStalkSheaf
public import Preliminaries.SheavesOfModules.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk

/-!
# Tag 01CH, ungraded exterior assertion: the stalk of the exterior algebra of a sheaf of modules

Let `X` be a topological space, `O♯` a sheaf of commutative rings on it, `M` a sheaf of
`O♯`-modules and `A` an exterior algebra of `M` in the sense of Stacks Section 17.21. Stacks Tag
01CH asserts canonical isomorphisms of `O_x`-modules between the stalk at `x` of each of `T(M)`,
`Sym(M)`, `⋀(M)` and the corresponding construction applied to the stalk `M_x`. Those three
*ungraded* isomorphisms are the whole of what the source asserts. This file proves the **exterior
one**:

`⋀(M)_x ≅ ⋀_{O_x}(M_x)`,

together with the formula that pins the isomorphism down: for every `n`, it carries the germ at
`x` of the degree-`n` local section `s₀ ∧ ⋯ ∧ s_{n-1}` of `⋀(M)` to the wedge of the germs of the
`sᵢ`.

Here `⋀(M)` is the sheaf of modules underlying the exterior algebra, that is the coproduct
`∐ n, ⋀ⁿ M` of its homogeneous pieces, as in
`SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorAlgebraSheaf`.

The proof has two halves, and only the second is new.

* The graded→ungraded passage is `SheafOfModules.natStalkCoprodEquiv` in
  `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraStalkUngraded` — the stalk of a coproduct
  of sheaves of modules is the direct sum of the stalks, which is Tag 01AH — together with
  Mathlib's `ExteriorAlgebra.gradedAlgebra`, which reassembles `⨁ n, ⋀ⁿ(M_x)` into `⋀(M_x)`
  through `DirectSum.decomposeLinearEquiv`. This is exactly the step the exterior clause was
  waiting on, and `SheafOfModules.symmetricAlgebra_stalk` is the worked symmetric precedent.
* In each graded degree the stalk of `⋀ⁿ M` is `⋀ⁿ(M_x)`. The point-local content of that is
  `PresheafOfModules.extPowStalkEquivOfStalkIso` with its germ formula
  `PresheafOfModules.extPowStalkEquivOfStalkIso_germ_ιMulti`, in
  `Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk`, which is stated for
  a
  *presheaf* of modules together with a morphism out of the sectionwise exterior powers which is
  a stalk isomorphism. `SheafOfModules.exteriorPowerStalkEquiv` below instantiates it at the
  comparison morphism `SheafOfModules.GradedAlgebra.extPowCmp` of Tag 01CG, which
  `SheafOfModules.extPowCmp_eq_sheafifyUnit_comp` exhibits as a sheafification unit followed by
  an isomorphism and hence as a stalk isomorphism; that bundled form is what the coproduct step
  and `Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPresentationExact` consume.

## Main definitions

* `SheafOfModules.exteriorPowerStalkEquiv` : the comparison isomorphism
  `(⋀ⁿ M)_x ≅ ⋀ⁿ_{O_x}(M_x)` for a sheaf of graded algebras `A` with a degree-one generator
  `gen : M ⟶ A.piece 1` satisfying the exterior-algebra universal property. This is the bundled
  form of the degreewise exterior clause.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorPowerStalkEquiv` and
  `SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorAlgebraStalkEquiv` : the same two
  comparisons for the exterior algebra supplied by a package of the three algebras of Section
  17.21.

## Main results

* `SheafOfModules.isIso_stalkFunctor_map_extPowCmp` : the comparison morphism of Tag 01CG for
  exterior powers is an isomorphism on every stalk.
* `SheafOfModules.exteriorPowerStalkEquiv_germ_homogeneousProd` : **the degreewise comparison on
  a wedge of local sections.** The germ of the ordered product in `A` of the images of
  `s₀, …, s_{n-1}` under the degree-one generator goes to the wedge of the germs of the `sᵢ`.

## Implementation notes

**Which clause of Tag 01CH is proved, and which is not.** The source asserts three ungraded
isomorphisms. The symmetric one is `SheafOfModules.symmetricAlgebra_stalk` in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraStalkUngraded`; the exterior one is
`SheafOfModules.exteriorAlgebra_stalk` below. The tensor one, `T(M)_x ≅ T(M_x)`, is **not** proved
here: it belongs with the stalk of the sectionwise tensor powers. The degreewise statements this
library also carries
(`SheafOfModules.symmetricPower_stalk`, `PresheafOfModules.extPowStalkEquivOfStalkIso`,
`SheafOfModules.exteriorPowerStalkEquiv` below) are its own clause convention and not assertions
of the source; they are strictly stronger inputs, not substitutes.

**Explicit universe levels on `PresheafOfModules.extPow`.** `isIso_stalkFunctor_map_extPowCmp`
writes `PresheafOfModules.extPow.{u, u, u, u}`. This is forced, and it is the only place in the
file where a universe is written by hand. `extPow` is stated for a presheaf of modules in
`PresheafOfModules.{max w a}` over a presheaf of rings in universe `w`, so handing it to
`isIso_stalkFunctor_map_sheafifyUnit`, whose argument is pinned at `PresheafOfModules.{u}`,
produces the universe constraint `max ?w ?a =?= u` with *both* sides metavariables, on which the
unifier gives up with "stuck at solving universe constraint". When one of the two is already
known the constraint is solvable — which is why `A.extPowCmp` itself needs no annotation, `A`
being a `GradedAlgebra.{u, u}` — but here neither is. Lean solves `max u ?a =?= u`; it does not
solve `max ?w ?a =?= u`.

**`rw` cannot push `Functor.map_comp` through the factorization of Tag 01CG.** The right-hand
side of `SheafOfModules.extPowCmp_eq_sheafifyUnit_comp` composes a morphism of
`PresheafOfModules (O♯.obj ⋙ forget₂ CommRingCat RingCat)` with the image under
`SheafOfModules.forget` of a morphism of sheaves of modules. The two ambient categories are
definitionally equal and not syntactically equal, so after rewriting with the factorization the
goal is not type-correct at `implicit` transparency and `rw [Functor.map_comp]` fails with a
message naming a pattern. The remedy is the usual one for this situation: the equation of
morphisms is proved at the term level with `congrArg` and two applications of
`CategoryTheory.Functor.map_comp`, and the two halves are then combined with
`CategoryTheory.IsIso.comp_isIso'`, whose arguments are explicit. The second half must be
produced by a `have` with its *ascribed* type: left to `inferInstance` against the rewritten
goal, instance search walks into `IsIso (sheafifyUnit …)`, which is false, and fails.

**`ringedSpaceExteriorAlgebraStalkEquiv` has no ascribed type.** With the type written out —
`… ≃ₗ[↑(TopCat.Presheaf.stalk Y.sheaf.obj x)] ExteriorAlgebra ↑(TopCat.Presheaf.stalk Y.sheaf.obj
x) ↑(TopCat.Presheaf.stalk G.val.presheaf x)` — synthesizing
`AddCommMonoid (ExteriorAlgebra ↑(TopCat.Presheaf.stalk Y.sheaf.obj x) …)` exhausts the default
`synthInstance` heartbeat budget, because reaching `CommRing` of the stalk of the ring sheaf of a
ringed space unfolds `AlgebraicGeometry.SheafedSpace.sheaf`. The same type with `Osharp` a
variable, which is the package-level `TensorExteriorSymmetricAlgebras.exteriorAlgebraStalkEquiv`
just above, synthesizes immediately; and `ExteriorAlgebra` is what makes the difference, since the
symmetric counterpart `SheafOfModules.ringedSpaceSymmetricAlgebraStalkEquiv` is stated with its
type in full. Raising the limit is not available here, so the declaration is given by its body
alone — the type is then obtained by substitution into an already-elaborated statement and no
search is performed.

**Every degree is a variable.** No statement below instantiates a numeral degree.
`ExteriorAlgebra R N` is a `CliffordAlgebra` quotient of `TensorAlgebra R N`, so with a numeral
degree `whnf` unfolds the exterior power through `Submodule.mul` and `Submodule.span` into that
quotient, which is fatal while elaborating a *statement* and not only in a proof. The one numeral
that appears, in `gen : M ⟶ A.piece 1`, is the degree of a piece of an *abstract* sheaf of graded
algebras, where there is nothing to unfold.

**Wedges, not products.** `ExteriorAlgebra R N` is not commutative, so there is no `Finset.prod`
and the spanning family is the ordered product `ExteriorAlgebra.ιMulti R n`. The degreewise
statements are phrased with its subtype-valued companion `exteriorPower.ιMulti R n`, so that they
are equations *in* the exterior power; the ungraded ones are phrased with
`ExteriorAlgebra.ιMulti`, the two being related by `exteriorPower.ιMulti_apply_coe`. The ordering
matches `DCAG.GradedAlgebra.homogeneousProd`, which also multiplies on the right, so no
reordering appears anywhere.

**Universes.** The space, the ring and the module universe are all `u`. That is forced, not
chosen: Mathlib's instance `Module (R.stalk x) ↑(TopCat.Presheaf.stalk F.presheaf x)` in
`Mathlib/Algebra/Category/ModuleCat/Stalk.lean` exists at no other combination,
`AlgebraicGeometry.SheafOfModules.stalkFunctor` is stated for `X : TopCat.{u}` and a sheaf of
`RingCat.{u}`-valued rings, and `SheafOfModules.sectionwiseExteriorAlgebra` — the exterior algebra
the comparison of Tag 01CG is built against — exists only at `GradedAlgebra.{u, u}`. Independently,
`SheafOfModules.stalkCoprodEquiv` fixes the index universe; see the implementation notes of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraStalkUngraded`, which record the two more
general forms that were tried and why neither is available. Tag 01CH is stated in the
equal-universe case and nothing the source says is narrowed.

## References

* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace CategoryTheory.Sheaf
open DirectSum

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {M : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (A : GradedAlgebra.{u, u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp))
  (gen : M ⟶ A.piece 1) (hA : GradedAlgebra.IsExteriorAlgebra A gen)

/-! ### The stalk of an exterior power of a sheaf of modules -/

/-- **The comparison morphism of Tag 01CG for exterior powers is a stalk isomorphism.** It
factors as the sheafification unit of the presheaf of sectionwise exterior powers followed by a
degreewise isomorphism (`SheafOfModules.extPowCmp_eq_sheafifyUnit_comp`), and each of those is a
stalk isomorphism. -/
theorem isIso_stalkFunctor_map_extPowCmp (n : ℕ) (x : ↥X) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map
        (A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
          gen hA.1 n))) := by
  have key : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf _).map
          (A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
            gen hA.1 n)) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((PresheafOfModules.toPresheaf _).map
            (PresheafOfModules.sheafifyUnit
              (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj))
              (PresheafOfModules.extPow.{u, u, u, u} n M.val))) ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((PresheafOfModules.toPresheaf _).map
            ((SheafOfModules.forget (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).map
              (exteriorPieceIso M A gen hA (n : ℤ)).hom)) := by
    refine Eq.trans (congrArg
      (fun f => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf _).map f))
      (extPowCmp_eq_sheafifyUnit_comp M A gen hA.1 hA n)) ?_
    exact Eq.trans (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map_comp _ _))
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp _ _)
  have h2 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map
        ((SheafOfModules.forget (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).map
          (exteriorPieceIso M A gen hA (n : ℤ)).hom))) := inferInstance
  rw [key]
  exact IsIso.comp_isIso'
    (isIso_stalkFunctor_map_sheafifyUnit (PresheafOfModules.extPow.{u, u, u, u} n M.val) x) h2

/-- **The comparison isomorphism of the exterior assertion of Tag 01CH in graded degree `n`**,
for a *sheaf* of graded algebras: for an exterior algebra `A` of a sheaf of modules `M`, the
stalk at `x` of the degree-`n` exterior power `A.piece n` is `⋀ⁿ` of the stalk `M_x` over the
stalk ring `O_x`.

This is `PresheafOfModules.extPowStalkEquivOfStalkIso` at the comparison morphism
`SheafOfModules.GradedAlgebra.extPowCmp` of Tag 01CG, which `isIso_stalkFunctor_map_extPowCmp`
shows is a stalk isomorphism. -/
@[ega "0 4.1.5"]
noncomputable def exteriorPowerStalkEquiv (n : ℕ) (x : ↥X) :
    ↑(TopCat.Presheaf.stalk (A.piece (n : ℤ)).val.presheaf x)
        ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^n ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  PresheafOfModules.extPowStalkEquivOfStalkIso M.val x n
    (A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property) gen hA.1 n)
    (isIso_stalkFunctor_map_extPowCmp A gen hA n x)

/-- **The comparison isomorphism on a wedge of local sections.** The germ at `x` of the local
section `s₀ ∧ ⋯ ∧ s_{n-1}` of `⋀ⁿ M` — written with the data of `A` alone, as the ordered product
in `A` of the images of the `sᵢ` under its degree-one generator — goes to the wedge of the germs
of the `sᵢ`.

Such wedges span `⋀ⁿ(M_x)` (`ExteriorAlgebra.ιMulti_span_fixedDegree`), so this formula
determines `exteriorPowerStalkEquiv` and is what makes it the *canonical* isomorphism of
Tag 01CH rather than merely one. -/
theorem exteriorPowerStalkEquiv_germ_homogeneousProd (n : ℕ) (x : ↥X) (U : Opens ↥X)
    (hx : x ∈ U) (s : Fin n → M.val.obj (op U)) :
    exteriorPowerStalkEquiv A gen hA n x
        (TopCat.Presheaf.germ (A.piece (n : ℤ)).val.presheaf U x hx
          (A.toPresheafGradedAlgebra.homogeneousProd (op U) n
            fun i => gen.val.app (op U) (s i))) =
      exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n
        fun i => TopCat.Presheaf.germ M.val.presheaf U x hx (s i) := by
  have hcmp : PresheafOfModules.Hom.app
        (A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
          gen hA.1 n) (op U)
        (exteriorPower.ιMulti
          ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) n s) =
      A.toPresheafGradedAlgebra.homogeneousProd (op U) n
        fun i => gen.val.app (op U) (s i) :=
    DCAG.GradedAlgebra.extCmpSections_ιMulti A.toPresheafGradedAlgebra gen.val
      (fun Y y => hA.1 Y y) n (op U) s
  refine Eq.trans (congrArg (fun z => exteriorPowerStalkEquiv A gen hA n x
    (TopCat.Presheaf.germ (A.piece (n : ℤ)).val.presheaf U x hx z)) hcmp.symm) ?_
  exact PresheafOfModules.extPowStalkEquivOfStalkIso_germ_ιMulti M.val x n _ _ U hx s

end SheafOfModules

/-! ### The comparison for a package of the three algebras, and on a ringed space -/

namespace SheafOfModules.TensorExteriorSymmetricAlgebras

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {G : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}

/-- **Tag 01CH, exterior assertion in degree `n`, for a package of the three algebras of Section
17.21.** The stalk of the degree-`n` exterior power `⋀ⁿ G` supplied by the package is `⋀ⁿ` of the
stalk of `G`. -/
noncomputable def exteriorPowerStalkEquiv
    (A : TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X) G) (n : ℕ) (x : ↥X) :
    ↑(TopCat.Presheaf.stalk (A.exteriorPower n).val.presheaf x)
        ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^n ↑(TopCat.Presheaf.stalk G.val.presheaf x) :=
  SheafOfModules.exteriorPowerStalkEquiv A.exterior A.exteriorGenerator
    A.exterior_isExteriorAlgebra n x

end SheafOfModules.TensorExteriorSymmetricAlgebras

end

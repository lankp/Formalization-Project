/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceExteriorAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SlicePowerRestriction
public import Preliminaries.ModulesOnSites.Sheaf.GradedSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraUniversalTransport
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Unit
import Preliminaries.Tags.StacksAttribute

/-!
# Comparing an exterior algebra with the slice site's own, through the sectionwise model

Let `(C, J)` be a site, `O♯` a sheaf of commutative rings on it, `M` a sheaf of modules over the
underlying sheaf of rings, `A` a sheaf of graded algebras with a square-zero degree-one
generator `gen : M ⟶ A.piece 1`, and `U : C`. This file provides the material for comparing `A`
restricted to the slice site `(Over U, J.over U)` with a graded algebra of `M|_U` there, in a
form that carries the **algebra structure** and not only a degreewise isomorphism of sheaves of
modules.

`DCAG.SheafOfModules.exteriorPowerOverIso`
(`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SlicePowerRestriction`) already compares
`(⋀ⁿ M)|_U` with `⋀ⁿ(M|_U)` for an arbitrary pair of exterior algebras, but it is assembled from
the two universal properties and carries no compatibility with the multiplication
`A.exterior.mul 1 n` or with the generator `A.exteriorGenerator`, which is what
`SheafOfModules.TensorExteriorSymmetricAlgebras.IsExteriorAnnihilated` is phrased in. The way to
such a compatibility is the one the implementation notes of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorDeterminantInvertible` describe: compare
both sides through the model they are both sheafifications of, the degreewise sheafification of
the sectionwise exterior power, where the comparison is componentwise the identity, so that the
generator and the multiplication match on the nose.

## Main definitions

* `SheafOfModules.exteriorDescSq`: the comparison homomorphism **of sheaves of graded algebras**
  from the sheafified sectionwise exterior algebra of the sections of `M` to `A`. This is
  `SheafOfModules.exteriorDesc` with the universal property of `A` dropped — only the
  square-zero condition on the generator is used, since the unital homomorphism comes from the
  universal property of the *source*. That is what makes it applicable to the restriction
  `A.over U`, whose universal property is exactly what is not available.

## Main results

* `SheafOfModules.exteriorDescSq_gen` and `exteriorDescSq_sheafifyUnit_ιMulti`: the comparison
  homomorphism carries the degree-one generator to `gen`, and a wedge of local sections to the
  ordered product of their images under `gen`.
* `SheafOfModules.sheafificationHomEquiv_symm_app`: the morphism out of a sheafification adjoint
  to `u`, read on a unit-image, is `u` there.
* `SheafOfModules.isIso_exteriorDescSq_app`, `exteriorPiece_eq_zero_of_neg` and
  `isIso_exteriorDescSq_over_app`: for an exterior algebra `A` of `M` the comparison
  homomorphism is invertible in every degree, over `C` and over the slice site; in a negative
  degree both sides are zero objects.

## Implementation notes

**Why restriction to a slice site appears in two spellings.**
`PresheafOfModules.extPowOverIso` is stated at `PresheafOfModules.sliceRestrict`, which is
`PresheafOfModules.pushforward₀`, while
`DCAG.SheafOfModules.SliceSheafification.sheafifyOverHom` is stated at
`presheafOverFunctor`, which is `PresheafOfModules.pushforward` at the identity, i.e.
`pushforward₀` followed by `PresheafOfModules.restrictScalars (𝟙 _)`. The two functors are
*equal* — `sliceRestrict_eq_presheafOverFunctor` is `rfl` — but recognising that at a
**concrete** exterior power is a defeq query on the two module structures on `⋀ⁿ`, and that
query exceeds the heartbeat budget, exactly as the implementation notes of
`SlicePowerRestriction` record for the same reason. `sliceRestrictIso` therefore discharges the
comparison **once, for an arbitrary presheaf of modules**, where the module structures are
opaque and the query is cheap; every concrete use goes through that isomorphism instead of
through a defeq.

**Why the isomorphisms are `def`s with no ascribed type.** `sectionwiseExtPowOverIso` is the
same mathematics as `DCAG.SheafOfModules.sectionwiseExteriorPowerOverIso`, read backwards, but
it is written as a composite whose type Lean *computes* rather than one it has to match against
a given type: matching the degree-`n` piece of
`SheafOfModules.sectionwiseExteriorAlgebra` against a sheafification of
`PresheafOfModules.extPow` is the same unification that `SlicePowerRestriction` pays for once,
and paying it again inside each proof is what exhausts the budget. The two isomorphisms agree,
and `sectionwiseExtPowOverIso_hom_val_app` is the factorization through the legs.

**The two ordered products and the two spellings of the sheaf of rings.**
`SheafOfModules.homogeneousProd_over` is not `rfl`: `DCAG.GradedAlgebra.homogeneousProd` is
defined by recursion on the number of factors, and over the slice site it is instantiated at the
site universe `max u v` rather than `u`, so the two sides are different universe instances of one
recursive definition and the induction has to be done. Its universe arguments and its sheaf of
commutative rings are written out, because `?O ⋙ forget₂ _ RingCat =?= ((toRingCat J O♯).over
U).obj` is a higher-order unification problem that reassociating a triple composite would have to
solve, and leaving the module universe to `max w ?a =?= w` leaves a metavariable behind.

**No compiler option is set and no heartbeat limit is raised.** Every defeq here is at the default
budget. The discipline that makes that possible is the one above, together with naming the
implicit arguments `R₀`, `Rs`, `P`, `T` and `α` at each application: leaving the sheaf of rings
to be inferred poses `?Rs.obj =?= ((toRingCat J Osharp).over U).obj`, a metavariable under a
projection, which is the failure mode `SliceSheafification` documents.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 0FJN](https://stacks.math.columbia.edu/tag/0FJN)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

universe v u w

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules
  DCAG.SheafOfModules.SliceSheafification

namespace SheafOfModules

section DescOfSquareZero

open _root_.SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (M : SheafOfModules.{w} (toRingCat J Osharp))
  (A : GradedAlgebra.{w, w} (toRingCat J Osharp)) (gen : M ⟶ A.piece 1)
  (hgen : GradedAlgebra.SquareZero gen)

/-- The comparison homomorphism of sheaves of graded algebras from the sheafified sectionwise
exterior algebra of the sections of `M` to a graded algebra `A` carrying a square-zero
degree-one generator of `M`. -/
noncomputable def exteriorDescSq :
    GradedAlgebra.UnitalHom (sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val) A :=
  (isExteriorAlgebra_sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).desc A
    ((sheafifySectionsIso M).hom ≫ gen)
    (GradedAlgebra.squareZero_comp (sheafifySectionsIso M).hom hgen)

/-- `SheafOfModules.exteriorDescSq` carries the degree-one generator of the sheafified
sectionwise exterior algebra to `gen`, on the unit-image of a local section. -/
theorem exteriorDescSq_gen (X : Cᵒᵖ) (m : M.val.obj X) :
    ((exteriorDescSq M A gen hgen).app 1).val.app X
        ((sectionwiseExteriorAlgebraGen J (𝟙 Osharp.obj) M.val).val.app X
          (Hom.app (sheafifyUnit (toRingCatMap J (𝟙 Osharp.obj)) M.val) X m)) =
      gen.val.app X m :=
  (SheafOfModules.hom_congr_app_apply
    ((isExteriorAlgebra_sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).desc_extends A
      ((sheafifySectionsIso M).hom ≫ gen)
      (GradedAlgebra.squareZero_comp (sheafifySectionsIso M).hom hgen)) X _).trans
    (congrArg (fun z => gen.val.app X z) (sheafifySectionsIso_hom_unit M X m))

/-- **The value of `SheafOfModules.exteriorDescSq` on the unit-image of a wedge of local
sections** is the ordered product in `A` of the images of those sections under the generator. -/
theorem exteriorDescSq_sheafifyUnit_ιMulti (n : ℕ) (X : Cᵒᵖ) (s : Fin n → M.val.obj X) :
    ((exteriorDescSq M A gen hgen).app (n : ℤ)).val.app X
        (Hom.app (sheafifyUnit (toRingCatMap J (𝟙 Osharp.obj)) (extPow n M.val)) X
          (exteriorPower.ιMulti ((Osharp.obj ⋙ forget₂ _ RingCat).obj X) n s)) =
      A.toPresheafGradedAlgebra.homogeneousProd X n fun i => gen.val.app X (s i) := by
  refine Eq.trans (congrArg
    (fun z => ((exteriorDescSq M A gen hgen).app (n : ℤ)).val.app X z)
    (sheafifyUnit_extPow_ιMulti (𝟙 Osharp.obj) M.val n X s)) ?_
  refine Eq.trans (GradedAlgebra.UnitalHom.app_homogeneousProd
    (exteriorDescSq M A gen hgen) X n _) ?_
  exact congrArg (A.toPresheafGradedAlgebra.homogeneousProd X n)
    (funext fun i => exteriorDescSq_gen M A gen hgen X (s i))

end DescOfSquareZero

section SheafificationHomEquivSymm

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {Rs : Sheaf J RingCat.{w}} (α : R₀ ⟶ Rs.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- **The morphism out of a sheafification adjoint to `u`, read on the unit-image of a local
section**, is `u` on that section. This is the `Equiv.symm` companion of
`PresheafOfModules.sheafificationHomEquiv_app`. -/
theorem sheafificationHomEquiv_symm_app {P : PresheafOfModules.{w} R₀}
    {T : SheafOfModules.{w} Rs}
    (u : P ⟶ (SheafOfModules.forget Rs ⋙ PresheafOfModules.restrictScalars α).obj T)
    (X : Cᵒᵖ) (m : P.obj X) :
    ((PresheafOfModules.sheafificationHomEquiv α).symm u).val.app X
        (Hom.app (sheafifyUnit α P) X m) = Hom.app u X m := by
  rw [← PresheafOfModules.sheafificationHomEquiv_app α
    ((PresheafOfModules.sheafificationHomEquiv α).symm u) X m, Equiv.apply_symm_apply]

end SheafificationHomEquivSymm

section SliceUniversal

open _root_.SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (M : SheafOfModules.{w} (toRingCat J Osharp))
  (A : GradedAlgebra.{w, w} (toRingCat J Osharp)) (gen : M ⟶ A.piece 1)
  (hA : GradedAlgebra.IsExteriorAlgebra A gen) (U : C)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]

include hA in
/-- **An exterior algebra has no nonzero sections in negative degrees.** Its negative pieces are
isomorphic to those of the sheafified sectionwise exterior algebra, which is the extension by
zero of a family indexed by the natural numbers. -/
theorem exteriorPiece_eq_zero_of_neg {n : ℤ} (hn : n < 0) (X : Cᵒᵖ)
    (y : (A.piece n).val.obj X) : y = 0 := by
  refine Eq.trans (SheafOfModules.hom_congr_app_apply
    (exteriorPieceIso M A gen hA n).inv_hom_id X y).symm ?_
  refine Eq.trans (congrArg (fun z => (exteriorPieceIso M A gen hA n).hom.val.app X z)
    (sectionwiseExteriorAlgebra_piece_eq_zero_of_neg J (𝟙 Osharp.obj) M.val hn X
      ((exteriorPieceIso M A gen hA n).inv.val.app X y))) ?_
  exact map_zero _

end SliceUniversal

end SheafOfModules

end

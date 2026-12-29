/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.Tags.StacksAttribute

/-! # The stalk of a flat sheaf of modules is flat

Let `(C, O)` be a ringed site and let `p` be a point of `C`. Stacks 05VB says that if `F` is a
flat sheaf of `O`-modules then the stalk `F_p` is a flat module over the stalk `O_p`. This file
proves that.

## The argument

The source deduces 05VB from Stacks 05VD, the statement that a flat module pulls back to a flat
module along a morphism of ringed topoi, by viewing the point as such a morphism. That route is
not taken here: 05VD rests on topos-theoretic input which is not available. Instead the
*equational* criterion is used on both sides.

* Over the site, flatness of `F` gives the local equational criterion of Stacks 08FC, part (2):
  `DCAG.SheafOfModules.hasLocalSingleRelationFactorizations_of_isFlat`. A relation
  `∑ aᵢ sᵢ = 0` among sections over an object `U` admits, on a covering of `U`, a factorisation
  of the `sᵢ` through a finite free module by a matrix annihilating the relation.
* Over the stalk, Mathlib's equational criterion for a module
  (`Module.Flat.of_forall_isTrivialRelation`) says that a module is flat as soon as every
  relation `∑ fᵢ xᵢ = 0` in it is *trivial*, i.e. the `xᵢ` factor through a finite free module by
  a matrix annihilating the relation. This is the direction "factorisations imply flat".

The passage between them is the germ API. A relation in the stalk is lifted to a relation over a
neighbourhood: finitely many germs are represented over one neighbourhood because the category of
neighbourhoods of a point is cofiltered (`DCAG.exists_common_neighborhood`), and the relation
itself holds after shrinking the neighbourhood once more, because a germ vanishes exactly when the
section dies on a smaller neighbourhood. Then 08FC produces a covering of that neighbourhood, and
the defining property of a point — covering sieves are jointly surjective on fibres — selects a
member of the covering which the point's fibre still hits. Taking germs of the factorisation
found on that member gives the triviality of the original relation.

## Main definitions

* `DCAG.moduleStalkGerm` and `DCAG.ringStalkGerm`: the germ maps `F(U) → F_p` and
  `O(U) → O_p` at a neighbourhood `(U, ξ)` of the point, as an additive map and a ring
  homomorphism into the stalk of the structure sheaf taken in commutative rings.
* `DCAG.ringStalkComparison`: the comparison from the stalk of the structure sheaf computed in
  commutative rings to the stalk of its underlying sheaf of rings, along which the module stalk
  is restricted.

## Main results

* `DCAG.exists_common_neighborhood` and `DCAG.exists_common_neighborhood₂`: a finite family,
  respectively two finite families, of neighbourhoods of a point of a site admit a common
  refinement.
* `DCAG.moduleStalkGerm_smul`: the germ map is compatible with the action of the structure
  sheaf, where the stalk is a module over the stalk of the structure sheaf in commutative rings.

## Implementation notes

The universe of the sections is `max v w` rather than an independent `w`, and `HasSheafify` is
required rather than `HasWeakSheafify`. Both are inherited from
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatSingleRelation`, which supplies part (1)
implies part (2) of Stacks 08FC, and ultimately from
`Preliminaries.ModulesOnSites.Sheaf.FlatEquivalence`, where the free presheaf used to
build the relation subpresheaf is free on the index set `V ⟶ U` and so lives in the morphism
universe. The helper lemmas of this file carry no such restriction and are stated for an
independent section universe `w`.

The stalk of a sheaf of modules is a module over the stalk of the structure sheaf by restriction
of scalars along `DCAG.commRingSheafFiberIso`, so its scalar action is only definitionally the
action of the stalk in rings. Instance search runs below default transparency and does not see
through that, so the scalar step is isolated as `DCAG.moduleStalkGerm_smul`, whose binders are
all at the honest types and whose proof crosses the two actions once, by `exact`. Downstream of
it nothing but `DCAG.moduleStalkGerm` and `DCAG.ringStalkGerm` is used, and those are an
`AddMonoidHom` and a `RingHom` into the two stalks as the statement of 05VB sees them.

For the same reason the restriction steps are run as term-mode chains of
`DCAG.moduleStalkGerm_restrict` and `DCAG.ringStalkGerm_restrict` composed with `Eq.trans`,
rather than by `rw` on the hypothesis produced by 08FC: the two spellings of a restricted section
differ in the instances buried in the coercion of a `ModuleCat` morphism to a function, so the
`rw` unifier does not see the pattern although `exact` accepts the term.

## References

* [Stacks Project, Tag 05VB](https://stacks.math.columbia.edu/tag/05VB)
* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 00HK](https://stacks.math.columbia.edu/tag/00HK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace DCAG

/-! ### Common refinements of finite families of neighbourhoods -/

section Neighborhood

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A finite family of neighbourhoods `(U i, ξ i)` of a point `Φ` of a site has a common
refinement: a neighbourhood `(V, η)` with morphisms `V ⟶ U i` carrying `η` to `ξ i`.

This is cofilteredness of the category of neighbourhoods of `Φ`, which is part of the data of a
point of a site. -/
lemma exists_common_neighborhood (Φ : J.Point.{w}) {ι : Type*} [Finite ι] (U : ι → C)
    (ξ : ∀ i, Φ.fiber.obj (U i)) :
    ∃ (V : C) (η : Φ.fiber.obj V) (g : ∀ i, V ⟶ U i), ∀ i, Φ.fiber.map (g i) η = ξ i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (C := Φ.fiber.Elements)
    (Finset.univ.image fun i ↦ Φ.fiber.elementsMk (U i) (ξ i))
  have h : ∀ i, Nonempty (S ⟶ Φ.fiber.elementsMk (U i) (ξ i)) := fun i ↦
    hS (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨S.obj, S.val, fun i ↦ (h i).some.hom, fun i ↦ (h i).some.map_val⟩

/-- Two finite families of neighbourhoods of a point of a site have a common refinement. This is
the form in which `DCAG.exists_common_neighborhood` is used: the two families are the
neighbourhoods carrying germs of sections of the structure sheaf and those carrying germs of
sections of a sheaf of modules. -/
lemma exists_common_neighborhood₂ (Φ : J.Point.{w}) {ι κ : Type*} [Finite ι] [Finite κ]
    (U : ι → C) (U' : κ → C) (ξ : ∀ i, Φ.fiber.obj (U i)) (ξ' : ∀ j, Φ.fiber.obj (U' j)) :
    ∃ (V : C) (η : Φ.fiber.obj V) (g : ∀ i, V ⟶ U i) (g' : ∀ j, V ⟶ U' j),
      (∀ i, Φ.fiber.map (g i) η = ξ i) ∧ ∀ j, Φ.fiber.map (g' j) η = ξ' j := by
  obtain ⟨V, η, g, hg⟩ := exists_common_neighborhood Φ (Sum.elim U U')
    (fun i ↦ match i with | .inl i => ξ i | .inr j => ξ' j)
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ∀ i, V ⟶ U i, ∀ i, Φ.fiber.map (g₁ i) η = ξ i :=
    ⟨fun i ↦ g (.inl i), fun i ↦ hg (.inl i)⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : ∀ j, V ⟶ U' j, ∀ j, Φ.fiber.map (g₂ j) η = ξ' j :=
    ⟨fun j ↦ g (.inr j), fun j ↦ hg (.inr j)⟩
  exact ⟨V, η, g₁, g₂, hg₁, hg₂⟩

end Neighborhood

/-! ### The germ maps into the stalks of a ringed site -/

section Germs

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  (F : SheafOfModules.{w} (commRingSheafToRingSheaf O))

/-- The germ at a neighbourhood `(U, ξ)` of a point `Φ` of a section of `F` over `U`, as an
element of the stalk of `F` at `Φ` viewed as a module over the stalk of the structure sheaf in
commutative rings.

This is `DCAG.toPresheafModuleFiber` read at the restricted scalars: the two have the same
underlying additive map, and the point of restating it is that its codomain is the stalk as the
statement of Stacks 05VB sees it. -/
noncomputable def moduleStalkGerm (U : C) (ξ : Φ.fiber.obj U) :
    F.val.obj (op U) →+ moduleStalk Φ O F :=
  toPresheafModuleFiber Φ F.val U ξ

/-- The germ at a neighbourhood `(U, ξ)` of a point `Φ` of a section of the structure sheaf over
`U`, as an element of the stalk of the structure sheaf taken in commutative rings. -/
noncomputable def ringStalkGerm (U : C) (ξ : Φ.fiber.obj U) :
    (commRingSheafToRingSheaf O).obj.obj (op U) →+*
      (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj :=
  (Φ.toPresheafFiber U ξ O.obj).hom

/-- The comparison from the stalk of the structure sheaf computed in commutative rings to the
stalk of its underlying sheaf of rings. The module stalk is the stalk over the latter with its
scalars restricted along this map. -/
noncomputable def ringStalkComparison :
    (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj →+*
      (Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O).obj :=
  (commRingSheafFiberIso Φ O).inv.hom

/-- The comparison map takes the germ of a section of the structure sheaf computed in commutative
rings to its germ computed in rings. -/
lemma ringStalkComparison_ringStalkGerm (U : C) (ξ : Φ.fiber.obj U)
    (a : (commRingSheafToRingSheaf O).obj.obj (op U)) :
    ringStalkComparison Φ O (ringStalkGerm Φ O U ξ a)
      = Φ.toPresheafFiber U ξ (commRingSheafToRingSheaf O).obj a := by
  have h := Φ.toPresheafFiber_presheafFiberCompIso_hom_app
      (F := forget₂ CommRingCat.{w} RingCat.{w}) U ξ O.obj
  have h2 : (commRingSheafFiberIso Φ O).hom.hom
      (Φ.toPresheafFiber U ξ (commRingSheafToRingSheaf O).obj a)
      = ringStalkGerm Φ O U ξ a := ConcreteCategory.congr_hom h a
  rw [← congrArg (ringStalkComparison Φ O) h2]
  exact ConcreteCategory.congr_hom (commRingSheafFiberIso Φ O).hom_inv_id _

/-- The germ of `a • m` is the germ of `a` acting on the germ of `m`. This is the one step which
crosses between the stalk of the structure sheaf in commutative rings, whose action on the module
stalk is by restriction of scalars, and the stalk in rings, whose action is the one
`DCAG.toPresheafModuleFiber_smul` describes. -/
lemma moduleStalkGerm_smul (U : C) (ξ : Φ.fiber.obj U)
    (a : (commRingSheafToRingSheaf O).obj.obj (op U)) (m : F.val.obj (op U)) :
    moduleStalkGerm Φ O F U ξ (a • m)
      = ringStalkGerm Φ O U ξ a • moduleStalkGerm Φ O F U ξ m := by
  have key : toPresheafModuleFiber Φ F.val U ξ (a • m)
      = ringStalkComparison Φ O (ringStalkGerm Φ O U ξ a) •
          toPresheafModuleFiber Φ F.val U ξ m := by
    rw [ringStalkComparison_ringStalkGerm]
    exact toPresheafModuleFiber_smul Φ F.val U ξ a m
  exact key

/-- Germs of sections of a sheaf of modules are compatible with restriction along a morphism of
neighbourhoods. -/
lemma moduleStalkGerm_restrict {V U : C} (g : V ⟶ U) (η : Φ.fiber.obj V)
    (m : F.val.obj (op U)) :
    moduleStalkGerm Φ O F V η ((F.val.map g.op).hom m)
      = moduleStalkGerm Φ O F U (Φ.fiber.map g η) m :=
  (toPresheafModuleFiber_w Φ F.val g η m).symm

omit [LocallySmall.{w} C] in
/-- Germs of sections of the structure sheaf are compatible with restriction along a morphism of
neighbourhoods. -/
lemma ringStalkGerm_restrict {V U : C} (g : V ⟶ U) (η : Φ.fiber.obj V)
    (a : (commRingSheafToRingSheaf O).obj.obj (op U)) :
    ringStalkGerm Φ O V η (((commRingSheafToRingSheaf O).obj.map g.op).hom a)
      = ringStalkGerm Φ O U (Φ.fiber.map g η) a :=
  Φ.toPresheafFiber_w_apply g η O.obj a

/-- Every element of the stalk of a sheaf of modules is a germ. -/
lemma moduleStalkGerm_jointly_surjective (m : moduleStalk Φ O F) :
    ∃ (U : C) (ξ : Φ.fiber.obj U) (s : F.val.obj (op U)),
      moduleStalkGerm Φ O F U ξ s = m :=
  toPresheafModuleFiber_jointly_surjective Φ F.val m

/-- Every element of the stalk of the structure sheaf is a germ. -/
lemma ringStalkGerm_jointly_surjective
    (r : (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj) :
    ∃ (U : C) (ξ : Φ.fiber.obj U) (a : (commRingSheafToRingSheaf O).obj.obj (op U)),
      ringStalkGerm Φ O U ξ a = r :=
  Φ.toPresheafFiber_jointly_surjective (P := O.obj) r

end Germs

end DCAG

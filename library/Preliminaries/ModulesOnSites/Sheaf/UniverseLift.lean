/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UniverseLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# The universe lift of a ringed site and of its sheaves of modules

This file `ULift`s the structure sheaf of a ringed site and, over the lifted structure sheaf, the
sections of a sheaf of modules, to the universe `max u v w`, and it shows that coherence is
unchanged by the operation.  On a site whose objects live in `Type u` with morphisms in `Type v`,
sheafification of abelian groups is available on every slice at the module universe `max u v w`.

## Main definitions

* `DCAG.SheafOfModules.CoherentLift.relationsEquiv`: the comparison of the presheaves of
  relations among two matching finite families of sections.

## Main results

* `DCAG.SheafOfModules.CoherentLift.relations_isFiniteType_of_sectionwiseEquiv`: finite type of
  the presheaf of relations among a finite family of sections transports along a sectionwise
  additive equivalence which is semilinear over a sectionwise ring equivalence.

## Implementation notes

`liftModule` is the only place where the two spellings of the lifted sheaf of rings have to be
identified: the sections of `Tensor.ringSheaf (liftRingedSite X).O` are, definitionally, the
`ULift` of the sections of `Tensor.ringSheaf X.O`, but the identification passes through
`Tensor.ringSheaf` and `CategoryTheory.sheafCompose`, which instance resolution does not unfold.
The restriction maps therefore restrict scalars with the source and target rings written as the
`ULift`s, so that their `Module` instances resolve; marking `liftRingedSite` and `sheafCompose`
locally `implicit_reducible` lets the functoriality proofs see through the lifted site, and
nothing else in the file needs it.

Finite type of the sections themselves transports by
`DCAG.SheafOfModules.isFiniteType_of_sectionwiseEquiv`, which already allows the ring and the
module universes to differ on the two sides.  The second condition of coherence is about the
presheaf of relations on a slice site, and `relationsEquiv` is the corresponding comparison:
on an object of the slice it reindexes a tuple of scalars by the ring equivalence, the
relation `∑ aᵢ • sᵢ = 0` being preserved because the equivalence is semilinear and natural.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03L6](https://stacks.math.columbia.edu/tag/03L6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules.CoherentLift

universe u v w

attribute [local implicit_reducible] CategoryTheory.sheafCompose

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

universe w' m m'

/-- Comparison of the presheaves of relations among two matching finite families of sections,
along a sectionwise additive equivalence semilinear over a sectionwise ring equivalence. -/
noncomputable def relationsEquiv
    {R : Cᵒᵖ ⥤ RingCat.{w}} {S : Cᵒᵖ ⥤ RingCat.{w'}}
    {M : PresheafOfModules.{m} R} {N : PresheafOfModules.{m'} S}
    (eR : ∀ V, R.obj V ≃+* S.obj V) (e : ∀ V, M.obj V ≃+ N.obj V)
    (he : ∀ V (a : R.obj V) (x : M.obj V), e V (a • x) = eR V a • e V x)
    (hn : ∀ {V W} (f : V ⟶ W) (x : M.obj V),
      e W (M.restrictₛₗ f x) = N.restrictₛₗ f (e V x))
    {U : C} {n : ℕ} (s : Fin n → N.obj (op U)) (V : (Over U)ᵒᵖ) :
    (PresheafOfModules.relations M (fun i ↦ (e (op U)).symm (s i))).obj V ≃+
      (PresheafOfModules.relations N s).obj V where
  toFun a := ⟨fun i ↦ eR (op V.unop.left) (a.val i), by
    have ha := congrArg (e (op V.unop.left)) a.property
    change e (op V.unop.left)
      (∑ i, a.val i • M.restrictₛₗ V.unop.hom.op ((e (op U)).symm (s i))) =
      e (op V.unop.left) 0 at ha
    change (∑ i, eR (op V.unop.left) (a.val i) •
      N.restrictₛₗ V.unop.hom.op (s i)) = 0
    simpa only [map_sum, he, hn, AddEquiv.apply_symm_apply, map_zero] using ha⟩
  invFun a := ⟨fun i ↦ (eR (op V.unop.left)).symm (a.val i), by
    apply (e (op V.unop.left)).injective
    change e (op V.unop.left)
      (∑ i, (eR (op V.unop.left)).symm (a.val i) •
        M.restrictₛₗ V.unop.hom.op ((e (op U)).symm (s i))) = e (op V.unop.left) 0
    have ha := a.property
    change (∑ i, a.val i • N.restrictₛₗ V.unop.hom.op (s i)) = 0 at ha
    simpa only [map_sum, he, hn, AddEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply, map_zero] using ha⟩
  left_inv a := Subtype.ext (funext fun _ ↦ (eR (op V.unop.left)).symm_apply_apply _)
  right_inv a := Subtype.ext (funext fun _ ↦ (eR (op V.unop.left)).apply_symm_apply _)
  map_add' a b := Subtype.ext (funext fun _ ↦ map_add (eR (op V.unop.left)) _ _)

/-- Finite type of the presheaf of relations transports along a sectionwise additive
equivalence semilinear over a sectionwise ring equivalence. -/
theorem relations_isFiniteType_of_sectionwiseEquiv
    {R : Cᵒᵖ ⥤ RingCat.{w}} {S : Cᵒᵖ ⥤ RingCat.{w'}}
    {M : PresheafOfModules.{m} R} {N : PresheafOfModules.{m'} S}
    (eR : ∀ V, R.obj V ≃+* S.obj V)
    (hR : ∀ {V W} (f : V ⟶ W) (a : R.obj V), eR W (R.map f a) = S.map f (eR V a))
    (e : ∀ V, M.obj V ≃+ N.obj V)
    (he : ∀ V (a : R.obj V) (x : M.obj V), e V (a • x) = eR V a • e V x)
    (hn : ∀ {V W} (f : V ⟶ W) (x : M.obj V),
      e W (M.restrictₛₗ f x) = N.restrictₛₗ f (e V x))
    {U : C} {n : ℕ} (s : Fin n → N.obj (op U))
    (h : PresheafOfModules.IsFiniteType (J.over U)
      (PresheafOfModules.relations M (fun i ↦ (e (op U)).symm (s i)))) :
    PresheafOfModules.IsFiniteType (J.over U) (PresheafOfModules.relations N s) := by
  apply DCAG.SheafOfModules.isFiniteType_of_sectionwiseEquiv
    (fun V ↦ eR (op V.unop.left)) (relationsEquiv eR e he hn s) _ _ h
  · intro V a x
    apply Subtype.ext
    funext i
    exact map_mul (eR (op V.unop.left)) a (x.val i)
  · intro V W f x
    apply Subtype.ext
    funext i
    exact hR f.unop.left.op (x.val i)

end Transport

end DCAG.SheafOfModules.CoherentLift

end

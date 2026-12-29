/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.BoundedBelowDescent
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.UnitAndCounitIsomorphisms
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived pullback as an equivalence of bounded below derived categories

Let `f : (Sh(C), 𝒪) ⟶ (Sh(C'), 𝒪')` be a flat morphism of ringed topoi, let
`𝒜 ⊂ Mod(𝒪)` and `𝒜' ⊂ Mod(𝒪')` be weak Serre subcategories, assume that `f^*` induces an
equivalence `𝒜' ⟶ 𝒜`, and that `ℱ' ⟶ Rf_*f^*ℱ'` is an isomorphism for every `ℱ'` of `𝒜'`. Then

  `Lf^* : D⁺_{𝒜'}(𝒪') ⟶ D⁺_𝒜(𝒪)`

is an equivalence of categories, with quasi-inverse `Rf_* : D⁺_𝒜(𝒪) ⟶ D⁺_{𝒜'}(𝒪')`.

## The argument

The two derived functors restrict to the bounded below subcategories: `Lf^*` because it is
degreewise pullback, which is exact and carries `𝒜'` into `𝒜`; `Rf_*` because an object of `𝒜` is
`f^*` of an object of `𝒜'`, whose pushforward is that object again by the hypothesis on the unit,
and because a bounded below object is built from its cohomology objects along the truncation
triangles.

Once restricted, the adjunction restricts (`CategoryTheory.Adjunction.restrictFullyFaithful`), and
the hypothesis on the unit propagates from the heart to all of `D⁺_{𝒜'}(𝒪')` by Tag 0D7T, while
the hypothesis on the counit propagates by Tag 0D7S. So the restricted subcategories are contained
in the two subcategories of Tags 0D7Q and 0D7R where the unit resp. the counit is invertible, on
which the two adjoints are fully faithful — and an adjunction whose two adjoints are fully
faithful is an equivalence.

## Implementation notes

**Flatness and the morphism-of-sites condition are the hypotheses of the source.** As in
`Preliminaries.CohomologyOnSites.CohomologicalDescent.BoundedBelowDescent`, the
statements open with `letI`, because the *type* of `Lf^*` mentions the instance saying that
degreewise pullback has a left derived functor, so nothing about `Lf^*` can be written down before
that instance is in scope. Producing it from flatness inside the statement is what keeps the
statement about a *flat* morphism rather than about a morphism along which pullback happens to be
exact.

**The equivalence is not assembled from the unit and the counit by hand.** It is the restricted
adjunction, whose two adjoints are fully faithful by Tags 0D7Q and 0D7R, read through
`CategoryTheory.Adjunction.unit_isIso_of_L_fully_faithful` and
`counit_isIso_of_R_fully_faithful`. In particular no formula for the unit of the restricted
adjunction is needed anywhere, and the two functors of the equivalence are the restricted adjoints
on the nose, which is what makes `derivedPullbackEquivalence_functor` and
`derivedPullbackEquivalence_inverse` hold by definition.

**Hypothesis (2) is used only through essential surjectivity.** The statements carry the full
equivalence of the source, which is the faithful hypothesis; what the proofs consume is that every
object of `𝒜` is `f^*` of an object of `𝒜'`.

## References

* [Stacks Project, Tag 0D7U](https://stacks.math.columbia.edu/tag/0D7U)
* [Stacks Project, Tag 0D7Q](https://stacks.math.columbia.edu/tag/0D7Q)
* [Stacks Project, Tag 0D7R](https://stacks.math.columbia.edu/tag/0D7R)
* [Stacks Project, Tag 0D7S](https://stacks.math.columbia.edu/tag/0D7S)
* [Stacks Project, Tag 0D7T](https://stacks.math.columbia.edu/tag/0D7T)
* [Stacks Project, Tag 07RB](https://stacks.math.columbia.edu/tag/07RB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

namespace DCAG.Cohomology.CohomologicalDescent

universe w

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedTopos.{w, w, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposSiteHom X Y)
  (A : ObjectProperty (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
  (A' : ObjectProperty (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
  [A.IsWeakSerreClass] [A'.IsWeakSerreClass]

section Exact

variable [PreservesFiniteLimits f.pullbackTopos] [PreservesFiniteColimits f.pullbackTopos]
  [(pullbackOnHomotopy f).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ))]

/-- **`Lf^*` of a module placed in degree zero is `f^*` of it, placed in degree zero.** The
derived pullback is degreewise pullback, which is exact, and an exact functor commutes with
placing an object in a single degree. -/
noncomputable def derivedPullbackSingleFunctorObjIso
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :
    (derivedPullback f).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) 0).obj M) ≅
      (DerivedCategory.singleFunctor
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) 0).obj
        (f.pullbackTopos.obj M) :=
  derivedPullbackObjIso f _ ≪≫ (f.pullbackTopos.mapDerivedCategorySingleFunctor 0).app M

/-- **`H^q(Lf^*K)` is `f^*H^q(K)`**, by the same two facts. -/
noncomputable def derivedPullbackHomologyObjIso
    (K : DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (q : ℤ) :
    (DerivedCategory.homologyFunctor
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) q).obj
        ((derivedPullback f).obj K) ≅
      f.pullbackTopos.obj
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) q).obj K) :=
  (DerivedCategory.homologyFunctor
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) q).mapIso
      (derivedPullbackObjIso f K) ≪≫
    (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      f.pullbackTopos q).app K

/-- Every `ℱ` in `𝒜` placed in degree zero is `Lf^*ℱ'` for some `ℱ'` in `𝒜'` placed in degree
zero, at which the unit is invertible. -/
private theorem exists_isIso_unit_app_and_nonempty_iso_of_mem
    (P : ObjectProperty (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (P' : ObjectProperty (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (hP : ∀ M, P' M → P (f.pullbackTopos.obj M))
    (hEquiv : (P.lift (P'.ι ⋙ f.pullbackTopos) (fun N ↦ hP N.obj N.property)).IsEquivalence)
    (hUnit : ∀ M, P' M → IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app
      ((DerivedCategory.singleFunctor
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) 0).obj M)))
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (hM : P M) :
    ∃ (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)), P' N ∧
      IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) 0).obj N)) ∧
      Nonempty ((derivedPullback f).obj ((DerivedCategory.singleFunctor
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) 0).obj N) ≅
        (DerivedCategory.singleFunctor
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) 0).obj M) := by
  have := hEquiv
  obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (P.lift (P'.ι ⋙ f.pullbackTopos) (fun N ↦ hP N.obj N.property)) ⟨M, hM⟩
  exact ⟨N.obj, N.property, hUnit N.obj N.property, ⟨derivedPullbackSingleFunctorObjIso f N.obj ≪≫
    (DerivedCategory.singleFunctor
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) 0).mapIso
        (P.ι.mapIso e)⟩⟩

variable (hA : ∀ M, A' M → A (f.pullbackTopos.obj M))

variable (hEquiv : (A.lift (A'.ι ⋙ f.pullbackTopos) (fun N ↦ hA N.obj N.property)).IsEquivalence)
  (hUnit : ∀ M, A' M → IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app
    ((DerivedCategory.singleFunctor
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) 0).obj M)))

include hEquiv hUnit

omit [A.IsWeakSerreClass] in
/-- **For `ℱ` in `𝒜` the pushforward `Rf_*ℱ` is the object of `𝒜'` whose pullback is `ℱ`.** Write
`ℱ = f^*ℱ'` using hypothesis (2); the unit `ℱ' ⟶ Rf_*Lf^*ℱ'` is invertible by hypothesis (3), and
`Lf^*ℱ'` is `ℱ` because derived pullback is degreewise pullback. -/
theorem derivedCategoryBPlus_derivedPushforward_singleFunctor_obj_of_exact
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (hM : A M) :
    DerivedCategoryB.derivedCategoryBPlus A'
      ((derivedPushforward f).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) 0).obj M)) := by
  obtain ⟨N, hN', hN, ⟨eL⟩⟩ :=
    exists_isIso_unit_app_and_nonempty_iso_of_mem f A A' hA hEquiv hUnit M hM
  have eR := (@asIso _ _ _ _ _ hN).trans ((derivedPushforward f).mapIso eL)
  exact (DerivedCategoryB.derivedCategoryBPlus_isClosedUnderIsomorphisms A'
    (WeakSerre.isWeakSerre_of_isWeakSerreClass A')).of_iso eR
    (DerivedCategoryB.derivedCategoryBPlus_singleFunctor_obj A'
      (WeakSerre.isWeakSerre_of_isWeakSerreClass A') N hN')

omit [A.IsWeakSerreClass] [A'.IsWeakSerreClass] in
/-- **For `ℱ` in `𝒜` the counit `Lf^*Rf_*ℱ ⟶ ℱ` is invertible.** Write `ℱ = f^*ℱ'`, so that `ℱ`
placed in degree zero is `Lf^*` of `ℱ'` placed in degree zero; the counit at `Lf^*ℱ'` becomes
invertible because composing it with `Lf^*` of the unit at `ℱ'`, which is invertible by hypothesis
(3), gives the identity. -/
theorem isIso_derivedCounit_app_singleFunctor_obj_of_exact
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (hM : A M) :
    IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).counit.app
      ((DerivedCategory.singleFunctor
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) 0).obj M)) := by
  obtain ⟨N, hN', hN, ⟨eL⟩⟩ :=
    exists_isIso_unit_app_and_nonempty_iso_of_mem f A A' hA hEquiv hUnit M hM
  have hcounit := Adjunction.isIso_counit_app_obj_of_isIso_unit_app
    (derivedPullbackPushforwardAdjunctionOfExact f) _ hN
  exact (NatTrans.isIso_app_iff_of_iso
    (derivedPullbackPushforwardAdjunctionOfExact f).counit eL).mp hcounit

omit [A.IsWeakSerreClass] in
/-- `Rf_*` carries `D⁺_𝒜(𝒪)` into `D⁺_{𝒜'}(𝒪')`: it is exact, it preserves boundedness below, and
it carries the cohomology objects of its argument, placed in degree zero, into `D⁺_{𝒜'}(𝒪')`. -/
theorem derivedCategoryBPlus_derivedPushforward_obj_of_exact
    (K : DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hK : DerivedCategoryB.derivedCategoryBPlus A K) :
    DerivedCategoryB.derivedCategoryBPlus A' ((derivedPushforward f).obj K) := by
  let : (derivedPullback f).IsTriangulated :=
    DCAG.Sheaves.RingedToposDerivedPullback.derivedPullback_isTriangulated f
      (DCAG.Sheaves.RingedToposDerivedPullback.pullbackInvertsQuasiIso_isKFlat_of_exact f)
  let : (derivedPushforward f).CommShift ℤ :=
    (derivedPullbackPushforwardAdjunctionOfExact f).rightAdjointCommShift ℤ
  let : (derivedPullbackPushforwardAdjunctionOfExact f).CommShift ℤ :=
    (derivedPullbackPushforwardAdjunctionOfExact f).commShift_of_leftAdjoint ℤ
  let : (derivedPullbackPushforwardAdjunctionOfExact f).IsTriangulated :=
    Adjunction.IsTriangulated.mk' (derivedPullbackPushforwardAdjunctionOfExact f)
  let : (derivedPushforward f).IsTriangulated :=
    (derivedPullbackPushforwardAdjunctionOfExact f).isTriangulated_rightAdjoint
  obtain ⟨a, ha⟩ := (DerivedCategoryB.isBoundedBelow_iff_exists_isGE K).1 hK.1
  refine DerivedCategoryB.derivedCategoryBPlus_map_obj_of_isGE (derivedPushforward f) A'
    (WeakSerre.isWeakSerre_of_isWeakSerreClass A')
    (fun L m h ↦ isGE_derivedPushforward_obj f L m h) K a ha fun q ↦ ?_
  exact derivedCategoryBPlus_derivedPushforward_singleFunctor_obj_of_exact f A A' hA hEquiv hUnit
    _ (hK.2 q)

end Exact

end DCAG.Cohomology.CohomologicalDescent

end

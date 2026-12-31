/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalOnCover/FinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.ModulesOnSites.Colimits

/-!
# Finite presentation is local on a covering

## Main results

* `DCAG.SheafOfModules.isFinitePresentation_iff_exists_cover_isFinitePresentation`: a sheaf of
  modules is of finite presentation if and only if its restrictions to the members of a family of
  objects that covers the site are.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.SheafOfModules

universe u v w

/-- If `U` is terminal, then the equivalence from the site to the slice over `U` is cocontinuous. -/
private theorem isCocontinuous_equivalenceOfIsTerminal_inverse {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {U : C} (hU : Limits.IsTerminal U) :
    (Over.equivalenceOfIsTerminal hU).inverse.IsCocontinuous J (J.over U) :=
  ((Over.equivalenceOfIsTerminal hU).symm.toAdjunction.isCocontinuous_iff_coverPreserving
    J (J.over U)).2
    (J.over_forget_coverPreserving U)

/-- A terminal object covers the site. -/
private theorem coversTop_const_of_isTerminal {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {I : Type*} [Nonempty I] {U : C} (hU : Limits.IsTerminal U) :
    J.CoversTop (fun _ : I ↦ U) := fun X ↦ by
  convert J.top_mem X
  exact top_le_iff.1 fun Y _ _ ↦ (Sieve.mem_ofObjects_iff _ _).2
    ⟨Classical.arbitrary I, ⟨hU.from Y⟩⟩

/-- A sheaf of modules with a finite presentation on a site with a terminal object is of finite
presentation. -/
private theorem isFinitePresentation_of_isFinite_presentation
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}}
    [CategoryTheory.Limits.HasTerminal C]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (U : C), HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [∀ (U : C), (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (N : SheafOfModules.{w} R) (P : N.Presentation) (hP : P.IsFinite) :
    N.IsFinitePresentation := by
  let U : C := CategoryTheory.Limits.terminal C
  have hU : CategoryTheory.Limits.IsTerminal U := CategoryTheory.Limits.terminalIsTerminal
  let : HasSheafify J AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let : HasSheafify (J.over U) AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let eCat := Over.equivalenceOfIsTerminal hU
  let : eCat.inverse.IsCocontinuous J (J.over U) :=
    isCocontinuous_equivalenceOfIsTerminal_inverse J hU
  let : eCat.functor.IsContinuous (J.over U) J :=
    inferInstanceAs ((Over.forget U).IsContinuous (J.over U) J)
  let : eCat.functor.IsCocontinuous (J.over U) J :=
    inferInstanceAs ((Over.forget U).IsCocontinuous (J.over U) J)
  have : eCat.functor.IsLeftAdjoint := eCat.isLeftAdjoint_functor
  have : eCat.inverse.IsLeftAdjoint := eCat.symm.isLeftAdjoint_functor
  let : eCat.inverse.IsContinuous J (J.over U) :=
    eCat.toAdjunction.isContinuous_of_isCocontinuous (J.over U) J
  let e := SheafOfModules.pushforwardPushforwardEquivalence eCat
    (S := R.over U) (R := R) (𝟙 _) (𝟙 _)
    (by ext : 2; exact R.1.map_id _) (by ext : 2; exact R.1.map_id _)
  have : CategoryTheory.Limits.PreservesColimitsOfSize.{w, w} e.functor :=
    CategoryTheory.Adjunction.isEquivalence_preservesColimits e.functor
  let P' : (e.functor.obj N).Presentation := P.map e.functor (.refl _)
  have hP' : P'.IsFinite :=
    ⟨⟨inferInstanceAs (Finite P.generators.I)⟩, ⟨inferInstanceAs (Finite P.relations.I)⟩⟩
  exact ⟨{ I := ULift.{u} Unit
           X := fun _ => U
           coversTop := coversTop_const_of_isTerminal J hU
           presentation _ := P' }, ⟨fun _ => hP'⟩⟩

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}} (M : SheafOfModules.{w} R)
  [∀ (U : C), HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ (U : C), (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A sheaf of modules is of finite presentation in Mathlib's sense if and only if its restrictions
to the members of a family of objects that covers the site are. -/
theorem isFinitePresentation_iff_exists_cover_isFinitePresentation
    [∀ (U : C), ∀ (V : Over U),
      HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
    [∀ (U : C), ∀ (V : Over U),
      ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    M.IsFinitePresentation ↔
      ∃ (I : Type u) (U : I → C), J.CoversTop U ∧
        ∀ i : I, (M.over (U i)).IsFinitePresentation := by
  constructor
  · intro _
    obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
    exact ⟨q.I, q.X, q.coversTop, fun i =>
      isFinitePresentation_of_isFinite_presentation (M.over (q.X i)) (q.presentation i)
        (hq.isFinite_presentation i)⟩
  · rintro ⟨I, U, hU, hM⟩
    let (V : C) : HasSheafify (J.over V) AddCommGrpCat.{w} :=
      AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    let (V : C) (W : Over V) : HasSheafify ((J.over V).over W) AddCommGrpCat.{w} :=
      AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    choose D hD using fun i ↦
      SheafOfModules.IsFinitePresentation.exists_quasicoherentData (M.over (U i))
    let q : M.QuasicoherentData :=
      { I := Σ i, (D i).I
        X ij := ((D ij.1).X ij.2).left
        coversTop := hU.over (fun i => (D i).coversTop)
        presentation ij := by
          letI e := SheafOfModules.pushforwardPushforwardEquivalence
            (Over.iteratedSliceEquiv ((D ij.1).X ij.2))
            (S := (R.over _).over _) (R := R.over _) (𝟙 _) (𝟙 _)
            (by ext : 2; exact R.1.map_id _) (by ext : 2; exact R.1.map_id _)
          exact (((D ij.1).presentation ij.2).map e.inverse (.refl _)).ofIsIso
            (e.fullyFaithfulFunctor.preimageIso
              (by exact e.counitIso.app ((M.over (U ij.1)).over ((D ij.1).X ij.2)))).hom }
    have hq : q.IsFinitePresentation := by
      refine ⟨fun i => ⟨⟨?_⟩, ⟨?_⟩⟩⟩
      · exact inferInstanceAs (Finite ((D i.1).presentation i.2).generators.I)
      · exact inferInstanceAs (Finite ((D i.1).presentation i.2).relations.I)
    exact ⟨q.shrink, ⟨fun i => hq.isFinite_presentation i.2.choose⟩⟩

/-- A sheaf of modules is of finite presentation in Mathlib's sense if and only if its restrictions
to the members of a family of objects that covers the site have finite presentations. -/
theorem isFinitePresentation_iff_exists_cover_finite_presentations :
    M.IsFinitePresentation ↔
      ∃ (I : Type u) (U : I → C), J.CoversTop U ∧
        ∀ i : I, ∃ (p : (M.over (U i)).Presentation), p.IsFinite := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q.I, q.X, q.coversTop, fun i => ⟨q.presentation i, hq.isFinite_presentation i⟩⟩
  · rintro ⟨I, U, hU, hP⟩
    exact ⟨⟨I, U, hU, fun i => (hP i).choose⟩, ⟨fun i => (hP i).choose_spec⟩⟩

end DCAG.SheafOfModules

end

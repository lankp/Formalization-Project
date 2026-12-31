/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackPresentationAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationEncode
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationTransport

/-!
# The pullback preserves finite presentation

Let `f` be a morphism of ringed topoi.

## Main results

* `DCAG.Sheaves.FinitePresentation.isFinitePresentation_pullbackModules`: the pullback of a sheaf of
  modules of finite presentation is of finite presentation.

## References

* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sheaves.PresentationTransport

open DCAG.Sheaves.LocalGeneration DCAG.Topos

universe v u v' u' w w'

section Assembly

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [∀ Z : C, HasWeakSheafify (J.over Z) AddCommGrpCat.{w}]
  [∀ Z : C, (J.over Z).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ Z : D, HasWeakSheafify (K.over Z) AddCommGrpCat.{w'}]
  [∀ Z : D, (K.over Z).WEqualsLocallyBijective AddCommGrpCat.{w'}]

/-- Every object has a covering on whose members the inverse image of a sheaf of modules of finite
presentation has a finite presentation. -/
theorem exists_cover_isFinite_presentation_inverseImage
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
    (R : Sheaf K RingCat.{w'}) (P : ToposPullback.PullbackModuleData J K f R)
    (M : SheafOfModules.{w'} R) [M.IsFinitePresentation] (U : C) :
    ∃ T : J.Cover U, ∀ (V : C) (g : V ⟶ U), T g →
      ∃ Q : ((P.moduleFunctor.obj M).over V).Presentation, Q.IsFinite := by
  obtain ⟨T, hT⟩ := exists_cover_inverseImage_sections f
    (fun q : ℕ × ℕ => presDataSheaf M q.1 q.2) (jointlyLocallyInhabited_presDataSheaf M) U
  refine ⟨T, fun V g hg => ?_⟩
  obtain ⟨q, ⟨p⟩⟩ := hT V g hg
  let _ : ∀ Z : C, HasSheafify (J.over Z) AddCommGrpCat.{w} :=
    fun _ => AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  exact DCAG.SheafOfModules.exists_isFinite_presentation_over_of_isPresentationData
    (P.moduleFunctor.obj M) _ _
    (isPresentationData_pullback f R P M (presentationDataSheaf R M q.1 q.2) p)

end Assembly

end DCAG.Sheaves.PresentationTransport

namespace DCAG.Sheaves.FinitePresentation

open AlgebraicGeometry DCAG.Sheaves.PresentationTransport
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback

universe v u v' u' w

/-- The pullback along a morphism of ringed topoi of a sheaf of modules of finite presentation is of
finite presentation. -/
@[stacks 03DO "part (7), finite presentation: for an arbitrary morphism of ringed topoi",
  ega "0 5.2.5" "more general"]
instance isFinitePresentation_pullbackModules {X : RingedTopos.{v, u, w}}
    {Y : RingedTopos.{v', u', w}}
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [X.J.HasSheafCompose (forget RingCat.{w})]
    [Y.J.HasSheafCompose (forget RingCat.{w})]
    [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify X.J AddCommGrpCat.{w}] [HasWeakSheafify Y.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : Y.C, HasWeakSheafify (Y.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : Y.C, (Y.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (f : RingedToposHom X Y) (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    [F.IsFinitePresentation] : ((f.pullbackModules).obj F).IsFinitePresentation :=
  isFinitePresentation_pullbackModules_of_inverseImage_local f F fun U =>
    exists_cover_isFinite_presentation_inverseImage f.toToposHom
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (pullbackModule X.J Y.J f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) F U

end DCAG.Sheaves.FinitePresentation

end

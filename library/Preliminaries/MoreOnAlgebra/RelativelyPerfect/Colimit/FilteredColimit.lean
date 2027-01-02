/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/FilteredColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.RelativelyPerfectDiagram
import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.TerminalStrictification
import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Triangulated
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.DerivedExtensionPseudofunctor
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.RelativelyPerfectDiagram

/-!
# Relatively perfect complexes over a filtered colimit of rings

Let `R` be the colimit of a filtered diagram of `R₀`-algebras `R_i`, and `R₀ → A₀` flat of finite
presentation. Put `A_i = R_i ⊗ A₀` and `A = R ⊗ A₀`. The category of complexes over `A` that are
perfect relative to `R` is the colimit of the categories of complexes over `A_i` that are perfect
relative to `R_i`, with the derived extension of scalars. Since this is functorial only up to
isomorphism, the colimit is that of a functor equivalent to it.

## Main results

* `PseudoCoherence.relativelyPerfectComplexes_filteredColimit`: the statement, with that on
  morphisms

## References

* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open DCAG.TorAmplitude
open Pseudofunctor.Strictification
open scoped TensorProduct

namespace PseudoCoherence

universe uI uJ uR uA uM

attribute [local instance] HasDerivedCategory.standard

section Descent

variable {R₀ : Type uR} [CommRing R₀] {I : Type uI} [Category.{uJ} I] [IsFiltered I]
  (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F)
  (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
  (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
  [Algebra.FinitePresentation R₀ A₀]
  (D : ∀ i : I, DerivedTensoringDatum.{uR, max uR uA uM} (F.obj i))
  (Dlim : DerivedTensoringDatum.{uR, max uR uA uM} c.pt)

/-- The categories of relatively perfect complexes over the `A_i` and over `A`, in one universe. -/
private abbrev smallRelativelyPerfect :=
  (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).comp
    smallCatPseudofunctor.{max uI uJ, max uR uA uM + 1, max uR uA uM + 1}

omit [IsFiltered I] in
/-- The comparison of `A_i ⟶ A_j ⟶ A` with `A_i ⟶ A` on relatively perfect complexes is that of the
derived extensions of scalars. -/
private theorem mapComp_inv_app_hom_relativelyPerfect {stage later : I} (arrow : stage ⟶ later)
    (object : (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).obj
      ⟨WithTerminal.of stage⟩) :
    let comparison := derivedExtensionScalarsComp.{max uR uA, uM} (stageMap F A₀ arrow)
        (stageToLimitMap c A₀ later) ≪≫
      derivedExtensionScalarsCongr.{max uR uA, uM}
        (RingHom.ext (stageToLimitMap_comp_stageMap c A₀ arrow))
    (ObjectProperty.ι _).mapIso ((Cat.Hom.toNatIso
        ((relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).mapComp
          ((WithTerminal.incl : I ⥤ WithTerminal I).map arrow).toLoc
          (WithTerminal.homFrom later).toLoc)).symm.app object) =
      comparison.app object.obj :=
  Iso.ext (derivedDiagram_mapComp_inv (stageUnderFunctor (WithTerminal.lift F
      (fun stage ↦ c.ι.app stage) (fun _ _ arrow ↦ c.w arrow)) A₀ ⋙
        Under.forget (CommRingCat.of (ULift.{uR} A₀)))
    ((WithTerminal.incl : I ⥤ WithTerminal I).map arrow) (WithTerminal.homFrom later) object.obj)

include hc in
/-- A morphism between complexes over `A` that come from relatively perfect complexes over `A_i`
comes from some `A_j`. -/
private theorem exists_map_eq_relativelyPerfect (stage : I)
    (source target : (terminalRestriction (smallRelativelyPerfect.{uI, uJ, uR, uA, uM} F c A₀ D
      Dlim)).obj ⟨stage⟩)
    (morphism : ((terminalConeData (smallRelativelyPerfect F c A₀ D Dlim)).leg stage).obj source ⟶
      ((terminalConeData (smallRelativelyPerfect F c A₀ D Dlim)).leg stage).obj target) :
    let cone := terminalConeData (smallRelativelyPerfect F c A₀ D Dlim)
    ∃ (later : I) (arrow : stage ⟶ later)
      (model : ((terminalRestriction (smallRelativelyPerfect F c A₀ D Dlim)).map
          arrow.toLoc).toFunctor.obj source ⟶
        ((terminalRestriction (smallRelativelyPerfect F c A₀ D Dlim)).map
          arrow.toLoc).toFunctor.obj target),
      (cone.comparison arrow).inv.app source ≫ (cone.leg later).map model ≫
        (cone.comparison arrow).hom.app target = morphism := by
  let original := relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim
  rcases source with ⟨source⟩
  rcases target with ⟨target⟩
  obtain ⟨later, arrow, model, equality⟩ :=
    exists_stageTail_morphism.{uI, uJ, uR, uA, uM} F c hc A₀ stage (D stage) source.obj target.obj
      source.property.1 target.property.2 (ULift.down morphism).hom
  refine ⟨later, arrow, ULift.up (ObjectProperty.homMk model), ULift.ext ?_⟩
  refine (congrArg₂ (· ≫ ·) (smallTerminalComparison_inv original arrow source)
    (congrArg (_ ≫ ·) (smallTerminalComparison_hom original arrow target))).trans ?_
  refine ObjectProperty.hom_ext _ (Eq.trans ?_ equality)
  have hs := congrArg Iso.inv (mapComp_inv_app_hom_relativelyPerfect F c A₀ D Dlim arrow source)
  have ht := congrArg Iso.hom (mapComp_inv_app_hom_relativelyPerfect F c A₀ D Dlim arrow target)
  exact congrArg₂ (· ≫ ·) hs (congrArg (_ ≫ ·) ht)

include hc in
/-- Two morphisms between relatively perfect complexes over `A_i` that agree over `A` agree over
some `A_j`. -/
private theorem exists_map_eq_map_relativelyPerfect (stage : I)
    (source target : (terminalRestriction (smallRelativelyPerfect.{uI, uJ, uR, uA, uM} F c A₀ D
      Dlim)).obj ⟨stage⟩) (first second : source ⟶ target)
    (equality : ((terminalConeData (smallRelativelyPerfect F c A₀ D Dlim)).leg stage).map first =
      ((terminalConeData (smallRelativelyPerfect F c A₀ D Dlim)).leg stage).map second) :
    ∃ (later : I) (arrow : stage ⟶ later),
      ((terminalRestriction (smallRelativelyPerfect F c A₀ D Dlim)).map
          arrow.toLoc).toFunctor.map first =
        ((terminalRestriction (smallRelativelyPerfect F c A₀ D Dlim)).map
          arrow.toLoc).toFunctor.map second := by
  obtain ⟨later, arrow, equality⟩ :=
    exists_stageTail_morphism_equal.{uI, uJ, uR, uA, uM} F c hc A₀ stage (D stage)
      (ULift.down source).obj (ULift.down target).obj
      (ULift.down source).property.1 (ULift.down target).property.2 (ULift.down first).hom
      (ULift.down second).hom (congrArg (fun morphism ↦ (ULift.down morphism).hom) equality)
  exact ⟨later, arrow, ULift.ext (ObjectProperty.hom_ext _ equality)⟩

include hc in
/-- The morphisms between complexes over `A` that come from relatively perfect complexes over `A_i`
come from some `A_j`, uniquely up to enlarging `j`. -/
private theorem homDescent_relativelyPerfect :
    HomDescent.{uI, uJ, max uR uA uM + 1}
      (terminalRestriction (smallRelativelyPerfect.{uI, uJ, uR, uA, uM} F c A₀ D Dlim))
      (terminalConeData (smallRelativelyPerfect F c A₀ D Dlim)) where
  surjective := exists_map_eq_relativelyPerfect F c hc A₀ D Dlim
  eventually_injective := exists_map_eq_map_relativelyPerfect F c hc A₀ D Dlim

include hc in
/-- Every complex over `A` that is perfect relative to `R` comes from some `A_i`. -/
private theorem objectDescent_relativelyPerfect :
    letI small := (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).comp
      smallCatPseudofunctor.{max uI uJ, max uR uA uM + 1,
        max uR uA uM + 1}
    ∀ object : small.obj ⟨WithTerminal.star⟩,
      ∃ (stage : I) (model : (terminalRestriction small).obj ⟨stage⟩),
        Nonempty (((terminalConeData small).leg stage).obj model ≅
          object) := by
  let Plim : ObjectProperty
      (DerivedCategory (ModuleCat.{max uR uA uM} (c.pt ⊗[R₀] A₀))) :=
    fun object ↦ IsRelativelyPerfect.{uR, max uR uA, uM}
      (R := c.pt) (A := c.pt ⊗[R₀] A₀)
      Dlim.tensor Dlim.comparison Dlim.isLeftDerived object
  intro object
  obtain ⟨stage, model, property, ⟨isomorphism⟩⟩ :=
    exists_relativelyPerfect_stage.{uI, uJ, uR, uA, uM}
      F c hc A₀ D Dlim (ULift.down object).obj (ULift.down object).property
  refine ⟨stage, ULift.up ⟨model, property⟩, ⟨?_⟩⟩
  exact AsSmall.up.{max uR uA uM + 1, max uR uA uM + 1, max uI uJ}.mapIso (ObjectProperty.isoMk
    Plim isomorphism)

omit [IsFiltered I] in
/-- The comparison of the identity of `A_i` with the identity functor, on relatively perfect
complexes, is that of the derived extensions of scalars. -/
private theorem mapId_inv_app_hom_relativelyPerfect (stage : I)
    (object : (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).obj
      ⟨WithTerminal.of stage⟩)
    (h : RingHom.id (stageAlgebra F A₀ stage) = stageMap F A₀ (𝟙 stage)) :
    (((relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).mapId
        ⟨WithTerminal.of stage⟩).inv.toNatTrans.app object).hom =
      (derivedExtensionScalarsId.{max uR uA, uM} (stageAlgebra F A₀ stage)).hom.app object.obj ≫
        (derivedExtensionScalarsCongr.{max uR uA, uM} h).hom.app object.obj :=
  derivedDiagram_mapId_inv (stageUnderFunctor (WithTerminal.lift F
      (fun stage ↦ c.ι.app stage) (fun _ _ arrow ↦ c.w arrow)) A₀ ⋙
        Under.forget (CommRingCat.of (ULift.{uR} A₀))) (WithTerminal.of stage) object.obj

omit [IsFiltered I] in
/-- The comparison of `A_i ⟶ A_j ⟶ A_k` with `A_i ⟶ A_k` on relatively perfect complexes is that of
the derived extensions of scalars. -/
private theorem mapComp_inv_app_hom_relativelyPerfect_stage {source middle target : I}
    (first : source ⟶ middle) (second : middle ⟶ target)
    (object : (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).obj
      ⟨WithTerminal.of source⟩)
    (h : (stageMap F A₀ second).comp (stageMap F A₀ first) = stageMap F A₀ (first ≫ second)) :
    (((relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).mapComp
        ((WithTerminal.incl : I ⥤ WithTerminal I).map first).toLoc
        ((WithTerminal.incl : I ⥤ WithTerminal I).map second).toLoc).inv.toNatTrans.app
          object).hom =
      (derivedExtensionScalarsComp.{max uR uA, uM} (stageMap F A₀ first)
          (stageMap F A₀ second)).hom.app object.obj ≫
        (derivedExtensionScalarsCongr.{max uR uA, uM} h).hom.app object.obj :=
  derivedDiagram_mapComp_inv (stageUnderFunctor (WithTerminal.lift F
      (fun stage ↦ c.ι.app stage) (fun _ _ arrow ↦ c.w arrow)) A₀ ⋙
        Under.forget (CommRingCat.of (ULift.{uR} A₀)))
    ((WithTerminal.incl : I ⥤ WithTerminal I).map first)
    ((WithTerminal.incl : I ⥤ WithTerminal I).map second) object.obj

omit [IsFiltered I] in
/-- `mapComp_inv_app_hom_relativelyPerfect` on morphisms of complexes. -/
private theorem mapComp_inv_app_hom_relativelyPerfect_limit {source target : I}
    (arrow : source ⟶ target)
    (object : (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).obj
      ⟨WithTerminal.of source⟩)
    (h : (stageToLimitMap c A₀ target).comp (stageMap F A₀ arrow) = stageToLimitMap c A₀ source) :
    (((relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).mapComp
        ((WithTerminal.incl : I ⥤ WithTerminal I).map arrow).toLoc
        (WithTerminal.homFrom target).toLoc).inv.toNatTrans.app object).hom =
      (derivedExtensionScalarsComp.{max uR uA, uM} (stageMap F A₀ arrow)
          (stageToLimitMap c A₀ target)).hom.app object.obj ≫
        (derivedExtensionScalarsCongr.{max uR uA, uM} h).hom.app object.obj :=
  congrArg Iso.hom (mapComp_inv_app_hom_relativelyPerfect F c A₀ D Dlim arrow object)

/-- The complexes over `A_i` that are perfect relative to `R_i`. -/
private abbrev stagePerfect (i : I) :
    ObjectProperty (DerivedCategory (ModuleCat.{max uR uA uM} (stageAlgebra F A₀ i))) := fun K ↦
  IsRelativelyPerfect.{uR, max uR uA, uM} (D i).tensor (D i).comparison (D i).isLeftDerived K

/-- The complexes over `A` that are perfect relative to `R`. -/
private abbrev limitPerfect :
    ObjectProperty (DerivedCategory (ModuleCat.{max uR uA uM} (c.pt ⊗[R₀] A₀))) := fun K ↦
  IsRelativelyPerfect.{uR, max uR uA, uM} Dlim.tensor Dlim.comparison Dlim.isLeftDerived K

omit [IsFiltered I] in
/-- The complexes over `A_i` that are perfect relative to `R_i` form a triangulated subcategory. -/
private theorem isTriangulated_stagePerfect (i : I) :
    (stagePerfect.{uI, uJ, uR, uA, uM} F A₀ D i).IsTriangulated :=
  isTriangulated_relativelyPerfect (D i).tensor (D i).comparison (D i).isLeftDerived
    (D i).commShift (D i).triangulated

omit [IsFiltered I] in
/-- The complexes over `A` that are perfect relative to `R` form a triangulated subcategory. -/
private theorem isTriangulated_limitPerfect :
    (limitPerfect.{uI, uJ, uR, uA, uM} F c A₀ Dlim).IsTriangulated :=
  isTriangulated_relativelyPerfect Dlim.tensor Dlim.comparison Dlim.isLeftDerived Dlim.commShift
    Dlim.triangulated

/-- The categories of relatively perfect complexes over the `A_i`, as a functor. -/
private abbrev strictStages : I ⥤ Cat :=
  strictDiagram (terminalRestriction (smallRelativelyPerfect.{uI, uJ, uR, uA, uM} F c A₀ D Dlim))

/-- The category of relatively perfect complexes over `A`, as a cocone. -/
private abbrev strictLimit : Cocone (strictStages.{uI, uJ, uR, uA, uM} F c A₀ D Dlim) :=
  strictCocone _ (terminalConeData (smallRelativelyPerfect.{uI, uJ, uR, uA, uM} F c A₀ D Dlim))

/-- The category of relatively perfect complexes over `A` is the colimit of those over the `A_i`. -/
private def isColimitStrictLimit : IsColimit (strictLimit.{uI, uJ, uR, uA, uM} F c A₀ D Dlim) :=
  isColimitStrictCocone _ _
    (HomDescent.toMorphismDescent _ _ (homDescent_relativelyPerfect F c hc A₀ D Dlim))

/-- The point of `strictLimit` is the category of relatively perfect complexes over `A`. -/
private abbrev strictLimitEquivalence :
    (strictLimit.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).pt ≌
      (limitPerfect.{uI, uJ, uR, uA, uM} F c A₀ Dlim).FullSubcategory :=
  (limitEquivalence _ _ (objectDescent_relativelyPerfect F c hc A₀ D Dlim)).trans
    AsSmall.equiv.{max uR uA uM + 1, max uR uA uM + 1, max uI uJ}.symm

/-- On morphisms, `strictLimitEquivalence` is the evaluation functor of the strict colimit.
At default transparency this comparison unfolds `limitEquivalence`, at great cost. -/
private theorem strictLimitEquivalence_map
    {X Y : (strictLimit.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).pt} (g : X ⟶ Y) :
    ((strictLimitEquivalence.{uI, uJ, uR, uA, uM} F c hc A₀ D Dlim).functor ⋙
        ObjectProperty.ι (limitPerfect.{uI, uJ, uR, uA, uM} F c A₀ Dlim)).map g =
      ((smallTerminalEvaluation (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D
        Dlim)).map g).hom :=
  rfl

/-- Along `f`, the transition functor of `strictStages` is the derived extension of scalars. It is
an abbreviation, since the coherence conditions of Tag 0DHX unfold it. -/
private abbrev strictStagesTransitionIso {i j : I} (f : i ⟶ j) :
    (smallTerminalStageEquivalence
          (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim) i).inverse ⋙
        ((strictStages.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).map f).toFunctor ⋙
        (smallTerminalStageEquivalence
          (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim) j).functor ⋙
        ObjectProperty.ι (stagePerfect.{uI, uJ, uR, uA, uM} F A₀ D j) ≅
      ObjectProperty.ι (stagePerfect.{uI, uJ, uR, uA, uM} F A₀ D i) ⋙
        (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM} (stageMap F A₀ f)).functor :=
  Functor.isoWhiskerRight (smallTerminalTransitionIso
    (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim) f)
    (ObjectProperty.ι (stagePerfect.{uI, uJ, uR, uA, uM} F A₀ D j))

/-- The leg of `strictLimit` at `i` is the derived extension of scalars from `A_i` to `A`. It is
an abbreviation, since the compatibility of the legs unfolds it. -/
private abbrev strictLimitLegIso (i : I) :
    (smallTerminalStageEquivalence
          (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim) i).inverse ⋙
        ((strictLimit.{uI, uJ, uR, uA, uM} F c A₀ D Dlim).ι.app i).toFunctor ⋙
        (strictLimitEquivalence.{uI, uJ, uR, uA, uM} F c hc A₀ D Dlim).functor ⋙
        ObjectProperty.ι (limitPerfect.{uI, uJ, uR, uA, uM} F c A₀ Dlim) ≅
      ObjectProperty.ι (stagePerfect.{uI, uJ, uR, uA, uM} F A₀ D i) ⋙
        (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
          (stageToLimitMap c A₀ i)).functor :=
  Functor.isoWhiskerRight (smallTerminalLegIso
    (relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim) i)
    (ObjectProperty.ι (limitPerfect.{uI, uJ, uR, uA, uM} F c A₀ Dlim))

/-- The morphisms between the derived extensions of scalars of two complexes of `A₀`-modules, for
algebras over the copy of `A₀` in a larger universe. -/
private abbrev uliftDerivedHomFunctor (K L : DerivedCategory (ModuleCat.{max uR uA uM} A₀)) :=
  let W := (ModuleCat.restrictScalars.{max uR uA uM}
    (ULift.ringEquiv.toRingHom : ULift.{uR} A₀ →+* A₀)).mapDerivedCategory
  derivedHomFunctor.{max uR uA, uM} (W.obj K) (W.obj L)

end Descent

/-- Relatively perfect complexes descend through filtered colimits, derived Hom from a
pseudo-coherent complex to a complex of finite Tor-dimension commutes with such a colimit, and
the category of relatively perfect complexes over the limit is the categorical colimit of the
categories at the stages. -/
@[stacks 0DHX]
theorem relativelyPerfectComplexes_filteredColimit
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F)
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀]
    [Module.Flat R₀ A₀] [Algebra.FinitePresentation R₀ A₀]
    (D₀ : DerivedTensoringDatum.{uR, max uR uA uM} R₀)
    (D : ∀ i : I, DerivedTensoringDatum.{uR, max uR uA uM} (F.obj i))
    (Dlim : DerivedTensoringDatum.{uR, max uR uA uM} c.pt) :
    let E := fun {A B : Type (max uR uA)} [CommRing A] [CommRing B] (f : A →+* B) ↦
      totalDerivedExtensionScalars.{max uR uA, max uR uA, uM} f
    let liftBase : ULift.{uR} A₀ →+* A₀ := ULift.ringEquiv.toRingHom
    let W := (ModuleCat.restrictScalars.{max uR uA uM} liftBase).mapDerivedCategory
    let b := fun i : I ↦ (baseToStageMap F A₀ i).comp liftBase
    let blim := (baseToLimitMap c A₀).comp liftBase
    let B := fun i : I ↦ W ⋙ (E (b i)).functor
    let Blim := W ⋙ (E blim).functor
    let S := fun (i : I) ↦ E (stageToLimitMap c A₀ i)
    let P : ∀ i : I, ObjectProperty
        (DerivedCategory (ModuleCat.{max uR uA uM} (stageAlgebra F A₀ i))) := fun i K ↦
      IsRelativelyPerfect.{uR, max uR uA, uM}
        (D i).tensor (D i).comparison (D i).isLeftDerived K
    let Plim : ObjectProperty
        (DerivedCategory (ModuleCat.{max uR uA uM} (c.pt ⊗[R₀] A₀))) := fun K ↦
      IsRelativelyPerfect.{uR, max uR uA, uM}
        Dlim.tensor Dlim.comparison Dlim.isLeftDerived K
    ∃ (comp : ∀ {A B C : Type (max uR uA)} [CommRing A] [CommRing B] [CommRing C]
          (f : A →+* B) (g : B →+* C),
          (E f).functor ⋙ (E g).functor ≅ (E (g.comp f)).functor)
      (unit : ∀ (A : Type (max uR uA)) [CommRing A],
        𝟭 (DerivedCategory (ModuleCat.{max uR uA uM} A)) ≅ (E (RingHom.id A)).functor),
      (∀ {A B C : Type (max uR uA)} [CommRing A] [CommRing B] [CommRing C]
          (f : A →+* B) (g : B →+* C)
          (Q : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ),
        letI : (ModuleCat.extendScalars.{max uR uA, max uR uA, max uR uA uM} f).IsLeftAdjoint :=
          (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM, max uR uA, max uR uA}
            f).isLeftAdjoint
        (E g).functor.map ((E f).comparison.app Q) ≫
            (E g).comparison.app
              (((ModuleCat.extendScalars.{max uR uA, max uR uA, max uR uA uM}
                f).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj Q) ≫
            (extensionOfScalarsComplexComp.{max uR uA, uM} f g).inv.app Q =
          (comp f g).hom.app (DerivedCategory.Q.obj Q) ≫
            (E (g.comp f)).comparison.app Q) ∧
      (∀ {A B C D' : Type (max uR uA)} [CommRing A] [CommRing B] [CommRing C] [CommRing D']
          (f : A →+* B) (g : B →+* C) (h : C →+* D')
          (X : DerivedCategory (ModuleCat.{max uR uA uM} A)),
        (E h).functor.map ((comp f g).hom.app X) ≫ (comp (g.comp f) h).hom.app X =
          (comp g h).hom.app ((E f).functor.obj X) ≫
            (comp f (h.comp g)).hom.app X) ∧
      (∀ {A B : Type (max uR uA)} [CommRing A] [CommRing B] (f : A →+* B)
          (X : DerivedCategory (ModuleCat.{max uR uA uM} A)),
        (E f).functor.map ((unit A).hom.app X) ≫
            (comp (RingHom.id A) f).hom.app X = 𝟙 _) ∧
      (∀ {A B : Type (max uR uA)} [CommRing A] [CommRing B] (f : A →+* B)
          (X : DerivedCategory (ModuleCat.{max uR uA uM} A)),
        (unit B).hom.app ((E f).functor.obj X) ≫
            (comp f (RingHom.id B)).hom.app X = 𝟙 _) ∧
      (∀ (K : DerivedCategory (ModuleCat.{max uR uA uM} (c.pt ⊗[R₀] A₀))), Plim K →
        ∃ (i : I) (Kᵢ : DerivedCategory (ModuleCat.{max uR uA uM} (stageAlgebra F A₀ i))),
          P i Kᵢ ∧ Nonempty ((S i).functor.obj Kᵢ ≅ K)) ∧
      (∀ (K₀ L₀ : DerivedCategory (ModuleCat.{max uR uA uM} A₀)),
        DCAG.PseudoCoherence.IsPseudoCoherent K₀ →
        HasFiniteTorDimension D₀.tensor D₀.comparison D₀.isLeftDerived
            ((ModuleCat.restrictScalars (algebraMap R₀ A₀)).mapDerivedCategory.obj L₀) →
        ∃ (H : I ⥤ Type (max uI uJ (max uR uA uM + 1)))
          (eH : ∀ i : I, H.obj i ≃ ((B i).obj K₀ ⟶ (B i).obj L₀))
          (s : Cocone H)
          (eTarget : s.pt ≃ (Blim.obj K₀ ⟶ Blim.obj L₀))
          (_hs : IsColimit s),
          (∀ {i j : I} (f : i ⟶ j) (x : H.obj i),
            let h : (stageMap F A₀ f).comp (b i) =
                b j := by
              ext a
              simp [b, liftBase, stageMap, baseToStageMap, Algebra.TensorProduct.includeRight_apply,
                Algebra.TensorProduct.map_tmul]
            let stageComp := comp (b i) (stageMap F A₀ f) ≪≫
              derivedExtensionScalarsCongr.{max uR uA, uM} h
            eH j (H.map f x) =
              stageComp.inv.app (W.obj K₀) ≫ (E (stageMap F A₀ f)).functor.map (eH i x) ≫
                stageComp.hom.app (W.obj L₀)) ∧
          (∀ (i : I) (g : (B i).obj K₀ ⟶ (B i).obj L₀),
            let h : (stageToLimitMap c A₀ i).comp (b i) =
                blim := by
              ext a
              simp [b, blim, liftBase, stageToLimitMap, baseToStageMap, baseToLimitMap,
                Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul]
            let limitComp := comp (b i) (stageToLimitMap c A₀ i) ≪≫
              derivedExtensionScalarsCongr.{max uR uA, uM} h
            eTarget (s.ι.app i ((eH i).symm g)) =
              limitComp.inv.app (W.obj K₀) ≫ (S i).functor.map g ≫ limitComp.hom.app (W.obj L₀))) ∧
      (∀ i : I, (P i).IsTriangulated) ∧ Plim.IsTriangulated ∧
      ∃ (G : I ⥤ Cat.{max uI uJ (max uR uA uM + 1), max uI uJ (max uR uA uM + 1)})
        (eG : ∀ i : I, G.obj i ≌ (P i).FullSubcategory)
        (transition : ∀ {i j : I} (f : i ⟶ j),
          (eG i).inverse ⋙ (G.map f).toFunctor ⋙ (eG j).functor ⋙
              ObjectProperty.ι (P j) ≅
            ObjectProperty.ι (P i) ⋙ (E (stageMap F A₀ f)).functor)
        (_transition_id : ∀ (i : I) (X : (P i).FullSubcategory),
          let mapIdIso : (G.map (𝟙 i)).toFunctor ≅ 𝟭 (G.obj i) :=
            eqToIso (congrArg Cat.Hom.toFunctor (G.map_id i))
          let h : RingHom.id (stageAlgebra F A₀ i) = stageMap F A₀ (𝟙 i) := by
            ext <;> simp [stageMap]
          ((eG i).functor ⋙ ObjectProperty.ι (P i)).map
                (mapIdIso.hom.app ((eG i).inverse.obj X)) ≫
              (ObjectProperty.ι (P i)).map ((eG i).counitIso.hom.app X) ≫
              (unit (stageAlgebra F A₀ i)).hom.app ((ObjectProperty.ι (P i)).obj X) ≫
              (derivedExtensionScalarsCongr.{max uR uA, uM} h).hom.app
                ((ObjectProperty.ι (P i)).obj X) =
            (transition (𝟙 i)).hom.app X)
        (_transition_comp : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
            (X : (P i).FullSubcategory),
          let mapCompIso : (G.map (f ≫ g)).toFunctor ≅
              (G.map f).toFunctor ⋙ (G.map g).toFunctor :=
            eqToIso (congrArg Cat.Hom.toFunctor (G.map_comp f g))
          let h : (stageMap F A₀ g).comp (stageMap F A₀ f) =
              stageMap F A₀ (f ≫ g) := by
            ext <;> simp [stageMap, Algebra.TensorProduct.map_tmul]
          let Z := (eG i).inverse.obj X
          let Y := (eG j).functor.obj ((G.map f).toFunctor.obj Z)
          ((eG k).functor ⋙ ObjectProperty.ι (P k)).map (mapCompIso.hom.app Z) ≫
              ((eG k).functor ⋙ ObjectProperty.ι (P k)).map
                ((G.map g).toFunctor.map
                  ((eG j).unitIso.hom.app ((G.map f).toFunctor.obj Z))) ≫
              (transition g).hom.app Y ≫
              (E (stageMap F A₀ g)).functor.map ((transition f).hom.app X) ≫
              (comp (stageMap F A₀ f) (stageMap F A₀ g)).hom.app
                ((ObjectProperty.ι (P i)).obj X) ≫
              (derivedExtensionScalarsCongr.{max uR uA, uM} h).hom.app
                ((ObjectProperty.ι (P i)).obj X) =
            (transition (f ≫ g)).hom.app X)
        (sG : Cocone G) (_hsG : IsColimit sG)
        (eLimit : sG.pt ≌ Plim.FullSubcategory)
        (leg : ∀ i : I,
          (eG i).inverse ⋙ (sG.ι.app i).toFunctor ⋙ eLimit.functor ⋙
                ObjectProperty.ι Plim ≅
            ObjectProperty.ι (P i) ⋙ (S i).functor),
        ∀ {i j : I} (f : i ⟶ j) (X : (P i).FullSubcategory),
          let mapCoconeIso : (G.map f).toFunctor ⋙ (sG.ι.app j).toFunctor ≅
              (sG.ι.app i).toFunctor :=
            eqToIso (congrArg Cat.Hom.toFunctor (sG.w f))
          let h : (stageToLimitMap c A₀ j).comp (stageMap F A₀ f) =
              stageToLimitMap c A₀ i := by
            ext x
            · simp [stageToLimitMap, stageMap]
            · simp [stageToLimitMap, stageMap]
          let limitComp := comp (stageMap F A₀ f) (stageToLimitMap c A₀ j) ≪≫
            derivedExtensionScalarsCongr.{max uR uA, uM} h
          let Z := (eG i).inverse.obj X
          let Y := (eG j).functor.obj ((G.map f).toFunctor.obj Z)
          ((eLimit.functor ⋙ ObjectProperty.ι Plim).map (mapCoconeIso.hom.app Z)) ≫
                (leg i).hom.app X =
            (((sG.ι.app j).toFunctor ⋙ eLimit.functor ⋙ ObjectProperty.ι Plim).map
                ((eG j).unitIso.hom.app ((G.map f).toFunctor.obj Z))) ≫
              (leg j).hom.app Y ≫
              (S j).functor.map ((transition f).hom.app X) ≫
              limitComp.hom.app ((ObjectProperty.ι (P i)).obj X) := by
  let original := relativelyPerfectLimitPseudofunctor.{uI, uJ, uR, uA, uM} F c A₀ D Dlim
  refine ⟨derivedExtensionScalarsComp.{max uR uA, uM}, fun A _ ↦
    derivedExtensionScalarsId.{max uR uA, uM} A,
    fun f g P ↦ (derivedExtensionScalarsComp_fac f g P).symm, derivedExtensionScalarsComp_assoc,
    derivedExtensionScalarsComp_id_left, derivedExtensionScalarsComp_id,
    exists_relativelyPerfect_stage.{uI, uJ, uR, uA, uM} F c hc A₀ D Dlim, fun K₀ L₀ hK hL ↦ ?_,
    isTriangulated_stagePerfect.{uI, uJ, uR, uA, uM} F A₀ D,
    isTriangulated_limitPerfect.{uI, uJ, uR, uA, uM} F c A₀ Dlim,
    strictStages.{uI, uJ, uR, uA, uM} F c A₀ D Dlim, smallTerminalStageEquivalence original,
    strictStagesTransitionIso.{uI, uJ, uR, uA, uM} F c A₀ D Dlim, fun i X ↦ ?_, fun f g X ↦ ?_,
    strictLimit.{uI, uJ, uR, uA, uM} F c A₀ D Dlim,
    isColimitStrictLimit.{uI, uJ, uR, uA, uM} F c hc A₀ D Dlim,
    strictLimitEquivalence.{uI, uJ, uR, uA, uM} F c hc A₀ D Dlim,
    strictLimitLegIso.{uI, uJ, uR, uA, uM} F c hc A₀ D Dlim, fun f X ↦ ?_⟩
  · let U := CategoryTheory.uliftFunctor.{max uI uJ, max uR uA uM + 1}
    let H := uliftDerivedHomFunctor.{uR, uA, uM} A₀ K₀ L₀
    exact ⟨stageUnderFunctor F A₀ ⋙ H ⋙ U, fun _ ↦ Equiv.ulift,
      U.mapCocone (H.mapCocone (stageUnderCocone c A₀)), Equiv.ulift, isColimitOfPreserves U
        (isColimitStageDerivedHomFunctor.{uI, uJ, uR, uA, uM} F c hc A₀ D₀ K₀ L₀ hK hL),
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (mapId_inv_app_hom_relativelyPerfect F c A₀ D Dlim i
      X _).symm)).trans (congrArg (·.hom) (smallTerminalTransition_id original i X))
  · refine .trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (mapComp_inv_app_hom_relativelyPerfect_stage F c A₀ D Dlim f g X _).symm)))) ?_
    exact congrArg (·.hom) (smallTerminalTransition_comp original f g X)
  · refine .trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (mapComp_inv_app_hom_relativelyPerfect_limit F c A₀ D Dlim f X _))))
    exact .trans (congrArg₂ (· ≫ ·) (by with_reducible_and_instances
      exact strictLimitEquivalence_map F c hc A₀ D Dlim _) rfl)
      (congrArg (·.hom) (smallTerminalLeg_compatibility original f X))

end PseudoCoherence

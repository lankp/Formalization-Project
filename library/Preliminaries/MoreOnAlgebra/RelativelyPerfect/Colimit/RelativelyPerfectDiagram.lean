/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/RelativelyPerfectDiagram.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.DerivedExtensionPseudofunctor
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.TerminalStrictification
import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ComplexDescent
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.DerivedExtensionPseudofunctor
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.HomComplexColimit
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.RingColimit

/-!
# The diagram of categories of relatively perfect complexes

Let `R` be the colimit of a filtered diagram of `R₀`-algebras `R_i`, and `R₀ → A₀` flat of finite
presentation. Put `A_i = R_i ⊗ A₀` and `A = R ⊗ A₀`. The categories of complexes over `A_i` that are
perfect relative to `R_i`, and that for `A` and `R`, form a pseudofunctor on the index category with
a terminal object added. The objects and morphisms at the terminal object come from some `A_i`.

## References

* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open DCAG.TorAmplitude
open scoped TensorProduct

namespace PseudoCoherence

universe uI uJ uR uA uM

attribute [local instance] HasDerivedCategory.standard

section RelativePerfectDiagram

open scoped CategoryTheory.Bicategory

/-- The complexes over `A_i` that are perfect relative to `R_i`, as a pseudofunctor on the index
category. -/
private def relativelyPerfectPseudofunctor
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I]
    (F : I ⥤ CommAlgCat.{uR} R₀) (A₀ : Type uA)
    [CommRing A₀] [Algebra R₀ A₀]
    [Module.Flat R₀ A₀] [Algebra.FinitePresentation R₀ A₀]
    (D : ∀ i : I, DerivedTensoringDatum.{uR, max uR uA uM} (F.obj i)) :
    LocallyDiscrete I ⥤ᵖ Cat.{max uR uA uM + 1, max uR uA uM + 1} := by
  let J := stageUnderFunctor F A₀ ⋙ Under.forget (CommRingCat.of (ULift.{uR} A₀))
  let E := J.toPseudofunctor.comp derivedExtensionScalarsPseudofunctor.{max uR uA, uM}
  let P : E.ObjectProperty := ⟨fun i ↦
    (fun K : DerivedCategory (ModuleCat.{max uR uA uM} (stageAlgebra F A₀ i.as)) ↦
      IsRelativelyPerfect.{uR, max uR uA, uM}
        (R := F.obj i.as) (A := stageAlgebra F A₀ i.as)
        (D i.as).tensor (D i.as).comparison (D i.as).isLeftDerived K)⟩
  letI : P.IsClosedUnderMapObj :=
    { map_obj := by
        intro X Y K hK f
        exact isRelativelyPerfect_tensorProduct_map.{uR, uA, uM} (F.map f.as).hom A₀
          (D X.as) (D Y.as) K hK }
  exact P.fullsubcategory

/-- `relativelyPerfectPseudofunctor` for the diagram with its cocone `R` as a value at an added
terminal object. -/
private def relativelyPerfectLimitPseudofunctor
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I]
    (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F) (A₀ : Type uA)
    [CommRing A₀] [Algebra R₀ A₀]
    [Module.Flat R₀ A₀] [Algebra.FinitePresentation R₀ A₀]
    (D : ∀ stage : I, DerivedTensoringDatum.{uR, max uR uA uM} (F.obj stage))
    (Dlim : DerivedTensoringDatum.{uR, max uR uA uM} c.pt) :
    LocallyDiscrete (WithTerminal I) ⥤ᵖ
      Cat.{max uR uA uM + 1, max uR uA uM + 1} := by
  let extended := WithTerminal.lift F (fun stage ↦ c.ι.app stage)
    (fun _ _ arrow ↦ c.w arrow)
  let tensors : ∀ stage : WithTerminal I,
      DerivedTensoringDatum.{uR, max uR uA uM} (extended.obj stage) := fun stage ↦
    match stage with
    | .of stage => D stage
    | .star => Dlim
  exact relativelyPerfectPseudofunctor.{uI, uJ, uR, uA, uM} extended A₀ tensors

end RelativePerfectDiagram

/-- A complex over `A` that is perfect relative to `R` is the derived extension of scalars of a
complex over some `A_i` that is perfect relative to `R_i`. -/
private theorem exists_relativelyPerfect_stage
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F)
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀]
    [Module.Flat R₀ A₀] [Algebra.FinitePresentation R₀ A₀]
    (D : ∀ i : I, DerivedTensoringDatum.{uR, max uR uA uM} (F.obj i))
    (Dlim : DerivedTensoringDatum.{uR, max uR uA uM} c.pt)
    (K : DerivedCategory (ModuleCat.{max uR uA uM} (c.pt ⊗[R₀] A₀)))
    (hK : IsRelativelyPerfect.{uR, max uR uA, uM} Dlim.tensor Dlim.comparison Dlim.isLeftDerived K)
      :
    ∃ (i : I) (Ki : DerivedCategory (ModuleCat.{max uR uA uM} (stageAlgebra F A₀ i))),
      IsRelativelyPerfect.{uR, max uR uA, uM} (D i).tensor (D i).comparison (D i).isLeftDerived Ki ∧
      Nonempty ((totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        (stageToLimitMap c A₀ i)).functor.obj Ki ≅ K) := by
  let DL := toKFlatDerivedTensorProduct.{uR, max uR uA uM} Dlim
  obtain ⟨P, ⟨a, ha⟩, ⟨b, hb⟩, hP, ⟨eP⟩⟩ :=
    (isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation_bundled.{uR, max uR uA, uM}
      DL K).mp hK
  let := ha
  let := hb
  obtain ⟨i, Q, hQa, hQb, hQ, ⟨eQ⟩⟩ :=
    exists_stage_bounded_flat_finitePresentation_complex.{uI, uJ, uR, uA, uM} hc A₀ P a b hP
  let := hQa
  let := hQb
  let := fun n ↦ (hQ n).1
  let Di := toKFlatDerivedTensorProduct.{uR, max uR uA uM} (D i)
  have hQi : IsRelativelyPerfect.{uR, max uR uA, uM} (D i).tensor (D i).comparison (D
    i).isLeftDerived
      (DerivedCategory.Q.obj Q) :=
    (isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation_bundled.{uR, max uR uA, uM}
      Di (DerivedCategory.Q.obj Q)).mpr ⟨Q, ⟨a, hQa⟩, ⟨b, hQb⟩, hQ, ⟨Iso.refl _⟩⟩
  let S := totalDerivedExtensionScalars.{max uR uA, max uR uA, uM} (stageToLimitMap c A₀ i)
  let : IsIso (S.comparison.app Q) := isIso_stage_comparison_app_of_flat c A₀ i Q b
  exact ⟨i, DerivedCategory.Q.obj Q, hQi,
    ⟨asIso (S.comparison.app Q) ≪≫ DerivedCategory.Q.mapIso eQ ≪≫ eP⟩⟩

section StageTailHomColimit

/-- The rings `A_j` for `i ⟶ j` as a diagram of rings under `A_i`. -/
private def stageTailUnderFunctor
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I]
    (F : I ⥤ CommAlgCat.{uR} R₀) (A₀ : Type uA)
    [CommRing A₀] [Algebra R₀ A₀] (stage : I) :
    Under stage ⥤ Under (CommRingCat.of (stageAlgebra F A₀ stage)) :=
  Under.post (stageUnderFunctor F A₀ ⋙
    Under.forget (CommRingCat.of (ULift.{uR} A₀)))

/-- The ring `A` as a cocone of `stageTailUnderFunctor`. -/
private def stageTailUnderCocone
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I]
    {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F) (A₀ : Type uA)
    [CommRing A₀] [Algebra R₀ A₀] (stage : I) :
    Cocone (stageTailUnderFunctor F A₀ stage) where
  pt := Under.mk (CommRingCat.ofHom (stageToLimitMap c A₀ stage))
  ι.app item := Under.homMk (CommRingCat.ofHom (stageToLimitMap c A₀ item.right)) (by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro element
    exact stageToLimitMap_comp_stageMap c A₀ item.hom element)
  ι.naturality first second arrow := by
    apply Under.UnderMorphism.ext
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro element
    exact stageToLimitMap_comp_stageMap c A₀ arrow.right element

/-- The set `A` is the colimit of the sets `A_j` for `i ⟶ j`. -/
private def isColimitForgetStageTailUnderCocone
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    {F : I ⥤ CommAlgCat.{uR} R₀} {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    (stage : I) :
    IsColimit (((commAlgCatEquivUnder (CommRingCat.of (stageAlgebra F A₀ stage))).inverse ⋙
      forget (CommAlgCat.{max uR uA} (stageAlgebra F A₀ stage))).mapCocone
        (stageTailUnderCocone c A₀ stage)) :=
  (Functor.Final.isColimitWhiskerEquiv (Under.forget stage) _).symm
    (isColimitForgetStageUnderCocone hc A₀)

/-- On a complex over `A_i` that is bounded above and flat over `R_i`, the derived extension of
scalars to `A_j` is the extension of scalars. -/
lemma isIso_stageMap_comparison_app_of_flat
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] {F : I ⥤ CommAlgCat.{uR} R₀}
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    {source target : I} (arrow : source ⟶ target)
    (complex : CochainComplex (ModuleCat.{max uR uA uM} (stageAlgebra F A₀ source)) ℤ)
    (bound : ℤ) [complex.IsStrictlyLE bound]
    [∀ degree, Module.Flat (F.obj source) ((ModuleCat.restrictScalars
      (algebraMap (F.obj source) (stageAlgebra F A₀ source))).obj (complex.X degree))] :
    IsIso ((totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
      (stageMap F A₀ arrow)).comparison.app complex) := by
  let diagram : Discrete PUnit.{1} ⥤ CommAlgCat.{uR} R₀ := (Functor.const _).obj (F.obj source)
  let cone : Cocone diagram := ⟨F.obj target, (Functor.const _).map (F.map arrow)⟩
  have (degree : ℤ) : Module.Flat (diagram.obj ⟨PUnit.unit⟩)
      ((ModuleCat.restrictScalars
        (algebraMap (diagram.obj ⟨PUnit.unit⟩) (stageAlgebra diagram A₀ ⟨PUnit.unit⟩))).obj
          (complex.X degree)) := inferInstanceAs (Module.Flat (F.obj source)
    ((ModuleCat.restrictScalars (algebraMap (F.obj source) (stageAlgebra F A₀ source))).obj
      (complex.X degree)))
  exact isIso_stage_comparison_app_of_flat cone A₀ ⟨PUnit.unit⟩ complex bound

/-- For a pseudo-coherent complex and one of finite Tor dimension over `R_i`, both over `A_i`, the
morphisms between their extensions of scalars to `A` are the colimit of those between the extensions
to the `A_j`. -/
private def isColimitStageTailDerivedHomFunctor
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F)
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    (stage : I) (tensor : DerivedTensoringDatum.{uR, max uR uA uM} (F.obj stage))
    (source target : DerivedCategory (ModuleCat.{max uR uA uM} (stageAlgebra F A₀ stage)))
    (source_pc : DCAG.PseudoCoherence.IsPseudoCoherent source)
    (target_tor : HasFiniteTorDimension tensor.tensor tensor.comparison tensor.isLeftDerived
      ((ModuleCat.restrictScalars (algebraMap (F.obj stage) (stageAlgebra F A₀
        stage))).mapDerivedCategory.obj target)) :
    IsColimit ((derivedHomFunctor.{max uR uA, uM} source target).mapCocone
      (stageTailUnderCocone c A₀ stage)) := by
  apply Classical.choice
  obtain ⟨P, Q, ⟨eP⟩, ⟨eQ⟩, ⟨d, _⟩, hP, ⟨a, b, _, _⟩, hQ⟩ :=
    exists_bounded_homComplex_representatives.{uR, max uR uA, uM}
      tensor source target source_pc target_tor
  refine ⟨?_⟩
  have (n : ℤ) : Module.Finite (stageAlgebra F A₀ stage) (P.X n) := (hP n).1
  have (n : ℤ) : Module.Free (stageAlgebra F A₀ stage) (P.X n) := (hP n).2
  have hstage (item : Under stage) :
      IsIso ((totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        (stageMap F A₀ item.hom)).comparison.app Q) :=
    isIso_stageMap_comparison_app_of_flat A₀ item.hom Q b
  have : IsIso ((totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
      (stageTailUnderCocone c A₀ stage).pt.hom.hom).comparison.app Q) :=
    isIso_stage_comparison_app_of_flat c A₀ stage Q b
  apply isColimitDerivedHomFunctorOfIso.{max uI uJ, uJ, max uR uA, uM}
    (stageTailUnderFunctor F A₀ stage) (stageTailUnderCocone c A₀ stage) eP eQ
  exact isColimitDerivedHomFunctorOfRepresentatives.{max uI uJ, uJ, max uR uA, uM}
    (stageTailUnderFunctor F A₀ stage) (stageTailUnderCocone c A₀ stage)
    (isColimitForgetStageTailUnderCocone hc A₀ stage)
    P Q a b d hstage inferInstance

section BaseMorphism

universe w

/-- `derivedHomFunctor` maps the extension of scalars of a morphism to its extension of scalars. -/
private lemma derivedHomFunctor_map_baseMorphism
    {algebra : Type w} [CommRing algebra]
    {source target : DerivedCategory (ModuleCat.{max w uM} algebra)}
    {first second : Under (CommRingCat.of algebra)} (arrow : first ⟶ second)
    (morphism : source ⟶ target) :
    (derivedHomFunctor.{w, uM} source target).map arrow
        ((totalDerivedExtensionScalars.{w, w, uM}
          first.hom.hom).functor.map morphism) =
      (totalDerivedExtensionScalars.{w, w, uM}
        second.hom.hom).functor.map morphism :=
  NatIso.naturality_1
    (derivedExtensionScalarsComp.{w, uM} first.hom.hom arrow.right.hom ≪≫
      derivedExtensionScalarsCongr.{w, uM} (congrArg CommRingCat.Hom.hom (Under.w arrow))) morphism

end BaseMorphism

/-- A morphism between the extensions of scalars to `A` comes from some `A_j`. -/
private theorem exists_stageTail_morphism
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F)
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    (stage : I) (tensor : DerivedTensoringDatum.{uR, max uR uA uM} (F.obj stage))
    (source target : DerivedCategory (ModuleCat.{max uR uA uM} (stageAlgebra F A₀ stage)))
    (source_pc : DCAG.PseudoCoherence.IsPseudoCoherent source)
    (target_tor : HasFiniteTorDimension tensor.tensor tensor.comparison tensor.isLeftDerived
      ((ModuleCat.restrictScalars (algebraMap (F.obj stage) (stageAlgebra F A₀
        stage))).mapDerivedCategory.obj target))
    (morphism : (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
      (stageToLimitMap c A₀ stage)).functor.obj source ⟶
      (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        (stageToLimitMap c A₀ stage)).functor.obj target) :
    ∃ (later : I) (arrow : stage ⟶ later)
      (model : (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        (stageMap F A₀ arrow)).functor.obj source ⟶
        (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
          (stageMap F A₀ arrow)).functor.obj target),
      derivedHomBaseChangeAlong (stageMap F A₀ arrow) (stageToLimitMap c A₀ later)
        (stageToLimitMap c A₀ stage) (RingHom.ext (stageToLimitMap_comp_stageMap c A₀ arrow)) model
          =
          morphism := by
  obtain ⟨item, model, equality⟩ := Types.jointly_surjective_of_isColimit
    (isColimitStageTailDerivedHomFunctor.{uI, uJ, uR, uA, uM}
      F c hc A₀ stage tensor source target source_pc target_tor) morphism
  exact ⟨item.right, item.hom, model, equality⟩

/-- Two morphisms over `A_i` that agree over `A` agree over some `A_j`. -/
private theorem exists_stageTail_morphism_equal
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F)
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    (stage : I) (tensor : DerivedTensoringDatum.{uR, max uR uA uM} (F.obj stage))
    (source target : DerivedCategory (ModuleCat.{max uR uA uM} (stageAlgebra F A₀ stage)))
    (source_pc : DCAG.PseudoCoherence.IsPseudoCoherent source)
    (target_tor : HasFiniteTorDimension tensor.tensor tensor.comparison tensor.isLeftDerived
      ((ModuleCat.restrictScalars (algebraMap (F.obj stage) (stageAlgebra F A₀
        stage))).mapDerivedCategory.obj target))
    (first second : source ⟶ target)
    (equality : (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        (stageToLimitMap c A₀ stage)).functor.map first =
      (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        (stageToLimitMap c A₀ stage)).functor.map second) :
    ∃ (later : I) (arrow : stage ⟶ later),
      (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        (stageMap F A₀ arrow)).functor.map first =
      (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        (stageMap F A₀ arrow)).functor.map second := by
  let item : Under stage := Under.mk (𝟙 stage)
  let firstModel := (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
    (stageTailUnderFunctor F A₀ stage |>.obj item).hom.hom).functor.map first
  let secondModel := (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
    (stageTailUnderFunctor F A₀ stage |>.obj item).hom.hom).functor.map second
  have key {target' : Under (CommRingCat.of (stageAlgebra F A₀ stage))}
      (step : (stageTailUnderFunctor F A₀ stage).obj item ⟶ target') :
      (derivedHomFunctor.{max uR uA, uM} source target).map step firstModel =
        (derivedHomFunctor.{max uR uA, uM} source target).map step secondModel ↔
      (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        target'.hom.hom).functor.map first =
      (totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        target'.hom.hom).functor.map second := by
    have h₁ := derivedHomFunctor_map_baseMorphism.{uM, max uR uA} step first
    have h₂ := derivedHomFunctor_map_baseMorphism.{uM, max uR uA} step second
    exact ⟨fun h ↦ h₁.symm.trans (h.trans h₂), fun h ↦ h₁.trans (h.trans h₂.symm)⟩
  obtain ⟨later, arrow, eventualEquality⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitStageTailDerivedHomFunctor.{uI, uJ, uR, uA, uM}
        F c hc A₀ stage tensor source target source_pc target_tor)
      firstModel secondModel).mp ((key ((stageTailUnderCocone c A₀ stage).ι.app item)).mpr equality)
  exact ⟨later.right, later.hom, (key ((stageTailUnderFunctor F A₀ stage).map arrow)).mp
    eventualEquality⟩

end StageTailHomColimit

end PseudoCoherence

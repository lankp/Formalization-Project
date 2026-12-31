/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiberRank/LocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation

/-!
# Local freeness from a locally constant fibre rank

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_over_iso_free_of_span_germs`: sections over an open
  whose germs generate every stalk, and whose number is the rank of the stalks, trivialize the
  module.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_free_stalk_of_isLocallyConstant`: a
  module of finite type with free stalks and locally constant fibre rank is finite locally free.
* `AlgebraicGeometry.Scheme.Modules.flat_finitePresentation_locallyFree_fiberRank_tfae`: five
  equivalent conditions for a module to be finite locally free.

## References

* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Trivialisation

variable {X : Scheme.{u}} (F : X.Modules) {I : Type u} [Fintype I] {U : X.Opens}
  (s : I → F.val.presheaf.obj (op U))

/-- Sections whose germs generate every stalk over `U`, and whose number is the rank of the stalks,
have linearly independent germs. -/
private theorem linearIndependent_germs
    (hspan : ∀ (y : X) (hy : y ∈ U),
      letI : Module (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val y
      ⊤ ≤ Submodule.span (X.presheaf.stalk y)
        (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U y hy (s i)))
    (hcard : ∀ (y : X), y ∈ U →
      letI : Module (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val y
      Fintype.card I = Module.finrank (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y))
    (y : X) (hy : y ∈ U) (c : I → X.presheaf.stalk y)
    (hc :
      letI : Module (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val y
      ∑ i, c i • TopCat.Presheaf.germ F.val.presheaf U y hy (s i) = 0) :
    ∀ i, c i = 0 := by
  let : Module (X.presheaf.stalk y)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val y
  exact Fintype.linearIndependent_iff.mp
    (linearIndependent_of_top_le_span_of_card_eq_finrank (hspan y hy) (hcard y hy)) c hc

/-- If the germs of the sections `s` generate every stalk and their number is the rank of the
stalks, then a combination of them that vanishes on an open inside `U` has vanishing
coefficients. -/
private theorem eq_zero_of_sum_smul_res_eq_zero
    (hspan : ∀ (y : X) (hy : y ∈ U),
      letI : Module (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val y
      ⊤ ≤ Submodule.span (X.presheaf.stalk y)
        (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U y hy (s i)))
    (hcard : ∀ (y : X), y ∈ U →
      letI : Module (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val y
      Fintype.card I = Module.finrank (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y))
    {V : X.Opens} (f : V ⟶ U) (a : I → X.ringCatSheaf.obj.obj (op V))
    (ha : ∑ i, a i • DCAG.SheafOfModules.res F f (s i) = 0) : a = 0 := by
  funext i
  have hz : ∀ (y : X) (hy : y ∈ V), X.presheaf.germ V y hy (a i) = 0 := by
    intro y hy
    let : Module (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val y
    have hsum : ∑ j, X.presheaf.germ V y hy (a j) •
        TopCat.Presheaf.germ F.val.presheaf U y (f.le hy) (s j) = 0 :=
      (germ_sum_smul_map_section F f.le y hy a s).symm.trans
        ((congrArg (ConcreteCategory.hom
          (TopCat.Presheaf.germ F.val.presheaf V y hy)) ha).trans (map_zero _))
    exact linearIndependent_germs F s hspan hcard y (f.le hy)
      (fun j ↦ X.presheaf.germ V y hy (a j)) hsum i
  exact TopCat.Presheaf.section_ext X.sheaf V (a i) 0 fun y hy ↦
    (hz y hy).trans (map_zero _).symm

omit [Fintype I] in
/-- The germs of the restrictions of the sections `s` to a smaller open generate a stalk that the
germs of `s` generate. -/
private theorem top_le_span_germ_map_of_le {Z : X.Opens} (hZU : Z ≤ U) {y : X} (hy : y ∈ Z)
    (h :
      letI : Module (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val y
      ⊤ ≤ Submodule.span (X.presheaf.stalk y)
        (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U y (hZU hy) (s i))) :
    letI : Module (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val y
    ⊤ ≤ Submodule.span (X.presheaf.stalk y) (Set.range fun i ↦
      TopCat.Presheaf.germ F.val.presheaf Z y hy (F.val.presheaf.map (homOfLE hZU).op (s i))) := by
  simpa only [germ_map_section F (homOfLE hZU) y hy] using h

/-- If the germs of the sections `s` over `U` generate the stalks at the points of `U`, and their
number is the rank of the stalks, then the module is free on `I` over `U`. -/
theorem nonempty_over_iso_free_of_span_germs
    (hspan : ∀ (y : X) (hy : y ∈ U),
      letI : Module (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val y
      ⊤ ≤ Submodule.span (X.presheaf.stalk y)
        (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U y hy (s i)))
    (hcard : ∀ (y : X), y ∈ U →
      letI : Module (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val y
      Fintype.card I = Module.finrank (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y)) :
    Nonempty (F.over U ≅ _root_.SheafOfModules.free (R := X.ringCatSheaf.over U) I) := by
  classical
  refine DCAG.SheafOfModules.nonempty_over_iso_free_of_inj_of_surj F s
    (fun V f a a' haa ↦ ?_) (fun V f t y hy ↦ ?_)
  · refine sub_eq_zero.mp (eq_zero_of_sum_smul_res_eq_zero F s hspan hcard f (a - a') ?_)
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [show (∑ i, a i • DCAG.SheafOfModules.res F f (s i))
      = ∑ i, a' i • DCAG.SheafOfModules.res F f (s i) from haa, sub_self]
  · let : Module (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val y
    obtain ⟨W, hWV, hWU, hyW, c, hc⟩ := exists_combination_of_germ_mem_span F s t y (f.le hy) hy
      (hspan y (f.le hy) Submodule.mem_top)
    refine ⟨W, homOfLE hWV, hyW, c, ?_⟩
    rwa [show homOfLE hWV ≫ f = homOfLE hWU from Subsingleton.elim _ _]

end Trivialisation

section Implication

/-- Let the stalk at `x` of a module of finite type be free. Then there are sections near `x`, as
many as the fibre rank at `x`, whose germs generate every stalk near `x`. -/
private theorem exists_sections_span_germs {X : Scheme.{u}} (F : X.Modules) [F.IsFiniteType] (x : X)
    (hfree :
      letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)) :
    ∃ (I : Type u) (_ : Fintype I) (W : X.Opens) (s : I → F.val.presheaf.obj (op W)),
      x ∈ W ∧ Fintype.card I = fiberRank F x ∧ ∀ (y : X) (hy : y ∈ W),
        letI : Module (X.presheaf.stalk y)
            (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := X.presheaf) F.val y
        ⊤ ≤ Submodule.span (X.presheaf.stalk y)
          (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf W y hy (s i)) := by
  let A := ToType (X.presheaf.stalk x)
  let M := ToType (F.presheaf.stalk x)
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  have : Module.Free A M := hfree
  have : Module.Finite A M := _root_.SheafOfModules.finite_stalk X.sheaf F x
  let b := Module.Free.chooseBasis A M
  have := Module.Finite.finite_basis b
  let : Fintype (Module.Free.ChooseBasisIndex A M) := Fintype.ofFinite _
  obtain ⟨U, -, hxU, s, hs⟩ := finite_germ_lifts F.val.presheaf x (fun i ↦ (b i : M))
    (V := (⊤ : X.Opens)) (Set.mem_univ x)
  have hspan : ⊤ ≤ Submodule.span A
      (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U x hxU (s i)) := by
    simp only [hs]
    exact b.span_eq.ge
  obtain ⟨W, hWU, hxW, hW⟩ := span_germs_near F s x hxU hspan
  exact ⟨_, inferInstance, W, fun i ↦ F.val.presheaf.map (homOfLE hWU).op (s i), hxW,
    (Module.finrank_eq_card_basis b).symm.trans (fiberRank_eq_finrank_stalk F x hfree).symm,
    fun y hy ↦ top_le_span_germ_map_of_le F s hWU hy (hW y hy)⟩

/-- A module of finite type with free stalks and locally constant fibre rank is free of finite rank
near every point. -/
theorem pointwise_isFiniteLocallyFree_of_free_stalk_of_isLocallyConstant {X : Scheme.{u}}
    (F : X.Modules) [F.IsFiniteType]
    (hfree : ∀ x : X,
      letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x))
    (hconst : IsLocallyConstant (fiberRank F)) :
    Scheme.Modules.IsFiniteLocallyFree F := by
  intro x
  obtain ⟨I, _, W, s, hxW, hcard, hspan⟩ := exists_sections_span_germs F x (hfree x)
  obtain ⟨V, hVopen, hxV, hVeq⟩ := (IsLocallyConstant.iff_exists_open _).mp hconst x
  let Z : X.Opens := W ⊓ ⟨V, hVopen⟩
  obtain ⟨e⟩ := nonempty_over_iso_free_of_span_germs F
    (fun i ↦ F.val.presheaf.map (homOfLE (inf_le_left : Z ≤ W)).op (s i))
    (fun y hy ↦ top_le_span_germ_map_of_le F s inf_le_left hy (hspan y hy.1))
    fun y hy ↦ hcard.trans ((hVeq y hy.2).symm.trans (fiberRank_eq_finrank_stalk F y (hfree y)))
  exact ⟨Z, ⟨hxW, hxV⟩, I, inferInstance, ⟨DCAG.Modules.restrictIsoFree Z F I e.symm⟩⟩

/-- A module of finite type with free stalks and locally constant fibre rank is finite locally
free. -/
theorem isFiniteLocallyFree_of_free_stalk_of_isLocallyConstant {X : Scheme.{u}}
    (F : X.Modules) (hft : _root_.SheafOfModules.IsFiniteType.{u, u, u} F)
    (hfree : ∀ x : X,
      letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x))
    (hconst : IsLocallyConstant (fiberRank F)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F :=
  have := hft
  (DCAG.Modules.isFiniteLocallyFree_iff_localGenerators F).mp
    (pointwise_isFiniteLocallyFree_of_free_stalk_of_isLocallyConstant F hfree hconst)

/-- A locally free module of finite type is finite locally free. -/
private theorem isFiniteLocallyFree_of_isLocallyFree {X : Scheme.{u}} (F : X.Modules)
    (hfree : _root_.SheafOfModules.IsLocallyFree.{u, u, u} F)
    (htype : _root_.SheafOfModules.IsFiniteType.{u, u, u} F) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F :=
  have := htype
  DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree F
    (hM := isFiniteLocallyFree_of_isLocallyFree_of_isFiniteType F
      ((isLocallyFree_iff_pointwise F).mp hfree))

/-- For a module `F` on a scheme the following are equivalent: `F` is flat and of finite
presentation; `F` is of finite presentation with free stalks; `F` is locally free and of finite
type; `F` is finite locally free; `F` is of finite type with free stalks and locally constant fibre
rank. -/
@[stacks 05P2,
  ega "III 7.3.4",
  ega "0 5.4.1" "partial, special case",
  ega "IV 19.7.4" "more general",
  ega "IV 2.1.12" "special case"]
theorem flat_finitePresentation_locallyFree_fiberRank_tfae {X : Scheme.{u}} (F : X.Modules) :
    List.TFAE [
      AlgebraicGeometry.SheafOfModules.IsFlat
          (C := TopologicalSpace.Opens X.toTopCat)
          (J := Opens.grothendieckTopology X.toTopCat) (O := X.sheaf) F ∧
        F.IsFinitePresentation,
      F.IsFinitePresentation ∧
        (∀ x : X,
          letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
            PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
              (R := X.presheaf) F.val x
          Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)),
      _root_.SheafOfModules.IsLocallyFree.{u, u, u} F ∧
        _root_.SheafOfModules.IsFiniteType.{u, u, u} F,
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F,
      _root_.SheafOfModules.IsFiniteType.{u, u, u} F ∧
        (∀ x : X,
          letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
            PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
              (R := X.presheaf) F.val x
          Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)) ∧
        IsLocallyConstant (fiberRank F)] := by
  tfae_have 1 → 2 := fun ⟨hflat, hfp⟩ ↦ ⟨hfp, SheafOfModules.free_stalk_of_isFlat F hflat⟩
  tfae_have 2 → 3 := fun ⟨hfp, hstalk⟩ ↦
    ⟨(isLocallyFree_iff_pointwise F).mpr (pointwise_isLocallyFree_of_free_stalks F hfp hstalk),
      isFiniteType_of_isFinitePresentation F hfp⟩
  tfae_have 3 → 4 := fun ⟨hfree, htype⟩ ↦ isFiniteLocallyFree_of_isLocallyFree F hfree htype
  tfae_have 4 → 1 := by
    intro h
    let := DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree F (hM := h)
    exact ⟨isFlat_of_isFiniteLocallyFree F, DCAG.FiniteLocallyFree.isFinitePresentation F⟩
  tfae_have 4 → 5 := by
    intro h
    let := DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree F (hM := h)
    exact isFiniteType_and_free_stalks_and_isLocallyConstant_fiberRank F
  tfae_have 5 → 4 := fun ⟨hft, hfree, hconst⟩ ↦
    isFiniteLocallyFree_of_free_stalk_of_isLocallyConstant F hft hfree hconst
  tfae_finish

end Implication

end AlgebraicGeometry.Scheme.Modules

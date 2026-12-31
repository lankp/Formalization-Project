/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/RelativeFinitePresentationApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartNeighborhood
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationLimitArrowSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FullyFaithfulLimitDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SmallApproximationOverBase
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ModificationsHenselianLocalRing
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.RelativeApproximation
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.TorIndependence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationArrowIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType

/-!
# Approximating a morphism by morphisms of finite presentation, from a relative approximation

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S` with `Y` quasi-separated, and let `V` be
a quasi-compact open subspace of the view of `Y` over `Spec ℤ` through which `f` factors. If `X ⟶ V`
is the limit of a system of morphisms of quasi-separated algebraic spaces of finite type over
`Spec ℤ` with affine transition morphisms, then `X` is a directed limit of algebraic spaces of
finite presentation over `Y` with affine transition morphisms.

## Main results

* `AlgebraicGeometry.Space.exists_isLimit_finitePresentation_of_hasRelativeApproximation`: let
  `f : X ⟶ Y` be a morphism of algebraic spaces over `S` with `Y` quasi-separated, and let `V` be a
  quasi-compact open subspace of the view of `Y` over `Spec ℤ` through which the view of `f` factors
  as `f_V`. If `f_V` has a relative approximation over `Spec ℤ`, then `f` is a directed limit of
  morphisms of finite presentation `X_i ⟶ Y` with affine transition morphisms.
* `AlgebraicGeometry.Space.isAffineHom_pullbackMap`: the comparison of two fibre products along a
  morphism of cospans is affine when the morphism of the left-hand corners is affine and that of the
  bottom corners is separated.
* `AlgebraicGeometry.Space.isFinitePresentation_of_isFiniteType_terminal`: a morphism between
  quasi-separated algebraic spaces of finite type over `Spec ℤ` is of finite presentation.

## References

* [Stacks Project, Tag 09NS](https://stacks.math.columbia.edu/tag/09NS)
* [Stacks Project, Tag 0GS3](https://stacks.math.columbia.edu/tag/0GS3)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Presheaves on the big fppf site over `S` have small products. -/
instance (priority := high) hasProducts_presheaf_relativeFinitePresentationApproximation
    (J : Type) : HasLimitsOfShape (Discrete J) ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  @functorCategoryHasLimitsOfShape _ _ _ _ _ _
    (Types.hasLimitsOfShape : HasLimitsOfShape (Discrete J) (Type u))

/-- The comparison of two fibre products along a morphism of cospans is affine when the morphism of
the left-hand corners is affine and that of the bottom corners is separated. -/
theorem isAffineHom_pullbackMap
    {X X' Z Z' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Z) (f' : X' ⟶ Z') (a : X ⟶ X') (b : Z ⟶ Z') (q : Y ⟶ Z) (q' : Y ⟶ Z')
    (ha : f ≫ b = a ≫ f') (hb : q ≫ b = q') (haff : IsAffineHom B S hS a)
    (hsep : IsSeparated B S hS b) :
    IsAffineHom B S hS (pullback.map f q f' q' a (𝟙 _) b ha (by simpa using hb)) := by
  let m := pullback.map (f ≫ b) (q ≫ b) f' q' a (𝟙 _) (𝟙 _)
    (by simpa using ha) (by simpa using hb)
  have hm : IsPullback (pullback.fst (f ≫ b) (q ≫ b)) m a (pullback.fst f' q') := by
    have outer : IsPullback (pullback.fst (f ≫ b) (q ≫ b))
        (m ≫ pullback.snd f' q') (a ≫ f') q' := by
      simpa only [m, pullback.map, pullback.lift_snd, Category.comp_id, ← ha, ← hb] using
        (IsPullback.of_hasPullback (f ≫ b) (q ≫ b))
    exact outer.of_bot (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback f' q')
  have hmAff : IsAffineHom B S hS m := isAffineHom_of_isPullback hm haff
  have hd : IsAffineHom B S hS (pullback.mapDesc f q b) :=
    isAffineHom_of_isClosedImmersion B S hS _ (isClosedImmersion_mapDesc B S hS f q b hsep)
  have heq : pullback.map f q f' q' a (𝟙 _) b ha (by simpa using hb) =
      pullback.mapDesc f q b ≫ m := by
    apply pullback.hom_ext <;> simp [m, pullback.mapDesc]
  rw [heq]
  exact isAffineHom_comp B S hS _ _ hd hmAff

/-- The terminal presheaf over `Spec ℤ` is locally Noetherian, in the étale-local sense of [Stacks
Project, Tag 03E6]. -/
theorem hasEtaleLocalProperty_isLocallyNoetherian_terminal :
    HasEtaleLocalProperty B (⊤_ Scheme.{u}) B.contains_terminal
      (⊤_ ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u))
      (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) := by
  have hterm : IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj B.contains_terminal))) :
      (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) :=
    (Over.mkIdTerminal (X := B.obj B.contains_terminal)).isTerminalObj yoneda _
  let e := hterm.uniqueUpToIso terminalIsTerminal
  refine ⟨Over.mk (𝟙 (B.obj B.contains_terminal)), e.hom, ?_, ?_, ?_⟩
  · exact presheaf_of_isIso B (⊤_ Scheme.{u}) B.contains_terminal
      (MorphismProperty.RespectsIso.inverseImage _ _)
      (fun U ↦ by
        change Surjective ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (𝟙 U))
        rw [CategoryTheory.Functor.map_id]
        infer_instance) _
  · exact presheaf_of_isIso B (⊤_ Scheme.{u}) B.contains_terminal
      (MorphismProperty.RespectsIso.inverseImage _ _)
      (fun U ↦ by
        change Etale ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (𝟙 U))
        rw [CategoryTheory.Functor.map_id]
        infer_instance) _
  · exact inferInstanceAs (IsLocallyNoetherian (⊤_ Scheme.{u}))

/-- A morphism between quasi-separated algebraic spaces of finite type over `Spec ℤ` is of finite
presentation. -/
theorem isFinitePresentation_of_isFiniteType_terminal
    {F G : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal F)
    (hG : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal G)
    (hFft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from F))
    (hGft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from G))
    (hFqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal F)
    (hGqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal G) (k : F ⟶ G) :
    IsFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal k := by
  have hT := isAlgebraicSpace_terminal B (⊤_ Scheme.{u}) B.contains_terminal
  have hFlfp : IsLocallyOfFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal
    (k ≫ terminal.from G) := by
    rw [terminal.hom_ext (k ≫ terminal.from G) (terminal.from F)]
    exact isLocallyOfFinitePresentation_of_isLocallyOfFiniteType B
      (⊤_ Scheme.{u}) B.contains_terminal hF hT _
      (hasEtaleLocalProperty_isLocallyNoetherian_terminal B) hFft.1
  exact ⟨isLocallyOfFinitePresentation_of_comp B (⊤_ Scheme.{u}) B.contains_terminal hF hG hT k _
    hFlfp hGft.1,
    isQuasiCompact_of_isQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal hG hGqs
      (isQuasiCompactSpace_of_isFiniteType_terminal B hFft) k,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B
      (⊤_ Scheme.{u}) B.contains_terminal hF hFqs k⟩

/-- The members of a relative approximation over `Spec ℤ` are morphisms of finite presentation. -/
private theorem RelativeApproximation.isFinitePresentation_diagram_obj_hom
    {X Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} (R : RelativeApproximation B f) (i : R.Iᵒᵖ) :
    let _ := R.preorder
    IsFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal (R.diagram.obj i).hom :=
  isFinitePresentation_of_isFiniteType_terminal B (R.isAlgebraicSpace_left i)
    (R.isAlgebraicSpace_right i)
    (isFiniteType_terminal_of_isFiniteType_viewOverIntegers B
      (R.isFiniteTypeOverIntegers_left i))
    (isFiniteType_terminal_of_isFiniteType_viewOverIntegers B
      (R.isFiniteTypeOverIntegers_right i))
    (R.isAbsolutelyQuasiSeparated_left i) (R.isAbsolutelyQuasiSeparated_right i) _

/-- Let `Y` be a quasi-separated algebraic space over `Spec ℤ`, `V ⊆ Y` a quasi-compact open
subspace and `f : X ⟶ V` a morphism with a relative approximation. Then the composition `X ⟶ Y` is a
directed limit of morphisms of finite presentation `X_i ⟶ Y` with affine transition morphisms. -/
theorem exists_isLimit_finitePresentation_over_integers
    {X Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal Y)
    (hYqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal Y) (V : Subfunctor Y)
    (hV : IsOpenSubspace B (⊤_ Scheme.{u}) B.contains_terminal V)
    (hVqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal V.toFunctor)
    (f : X ⟶ V.toFunctor) (R : RelativeApproximation B f) :
    let _ := R.preorder
    ∃ (E : R.Iᵒᵖ ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)
      (q : E ⟶ (Functor.const R.Iᵒᵖ).obj Y) (s : (Functor.const R.Iᵒᵖ).obj X ⟶ E),
      Nonempty (IsLimit (Cone.mk X s)) ∧ (∀ i, s.app i ≫ q.app i = f ≫ V.ι) ∧
        (∀ i, IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (E.obj i)) ∧
        (∀ i, IsFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal (q.app i)) ∧
        (∀ {i j : R.Iᵒᵖ} (g : i ⟶ j),
          IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (E.map g)) := by
  let := R.preorder
  have := R.isDirected
  have := R.nonempty
  let c : Cone R.diagram := Cone.mk (Arrow.mk f) R.π
  let e : c.pt ≅ Arrow.mk f := Iso.refl _
  have hE : ∀ i, IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal
    ((arrowPullbackSystem f c e).obj i) :=
    fun i ↦ isAlgebraicSpace_pullback B (⊤_ Scheme.{u}) B.contains_terminal _ _
      (R.isAlgebraicSpace_left i) hV.1
      (R.isAlgebraicSpace_right i)
  have hVfp : IsFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal V.ι :=
    ⟨isLocallyOfFinitePresentation_of_isOpenImmersion B (⊤_ Scheme.{u}) B.contains_terminal hV.2,
      isQuasiCompact_of_isQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal hY hYqs hVqc V.ι,
      isQuasiSeparated_of_mono B (⊤_ Scheme.{u}) B.contains_terminal V.ι inferInstance⟩
  refine ⟨arrowPullbackSystem f c e,
    { app := fun i ↦ arrowPullbackSystemSnd f c e i ≫ V.ι
      naturality := fun i j a ↦ (arrowPullbackSystem_map_snd_assoc f c e a V.ι).trans
        (Category.comp_id _).symm },
    (arrowPullbackCone f c e).π, ⟨isLimitArrowPullbackCone f c e R.isLimit⟩, fun i ↦ ?_, hE,
    fun i ↦ ?_, fun {i j} a ↦ ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ V.ι) (arrowPullbackProj_snd f c e i))
  · exact isFinitePresentation_comp B (⊤_ Scheme.{u}) B.contains_terminal (hE i) hV.1 hY _ _
      (isFinitePresentation_pullback_snd B (⊤_ Scheme.{u}) B.contains_terminal _ _
        (R.isAlgebraicSpace_left i)
        (R.isAlgebraicSpace_right i) hV.1
        (R.isFinitePresentation_diagram_obj_hom B i)) hVfp
  · exact isAffineHom_pullbackMap B (⊤_ Scheme.{u}) B.contains_terminal _ _ _ _ _ _
      (R.diagram.map a).w.symm (arrowBaseMap_comp_right f c e a) (R.isAffineHom_left a)
      (isSeparated_of_isAffineHom B (⊤_ Scheme.{u}) B.contains_terminal _
        (R.isAlgebraicSpace_right i)
        (R.isAlgebraicSpace_right j) (R.isAffineHom_right a))

/-- A morphism of algebraic spaces over `S` is of finite presentation if the morphism of their views
over a scheme `T` to which `S` maps is. -/
theorem isFinitePresentation_of_relocalizeMap (T : Scheme.{u}) (hT : B.Contains T)
    (g : B.obj hS ⟶ B.obj hT) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (t : F ⟶ G)
    (h : IsFinitePresentation B T hT ((OverShriek.relocalizePresheafFunctor g).map t)) :
    IsFinitePresentation B S hS t :=
  ⟨(Space.holdsOnEveryEtaleChart_relocalizeMap_iff B S T hS hT g _ t).1 h.1,
    (isQuasiCompact_relocalize_iff B S hS T hT g t).1 h.2.1,
    (isQuasiSeparated_relocalize_iff B S hS T hT g t).1 h.2.2⟩

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S` with `Y` quasi-separated, and let `V`
be a quasi-compact open subspace of the view of `Y` over `Spec ℤ` through which the view of `f`
factors as `f_V`. If `f_V` has a relative approximation over `Spec ℤ`, then `f` is a directed limit
of morphisms of finite presentation `X_i ⟶ Y` with affine transition morphisms. -/
theorem exists_isLimit_finitePresentation_of_hasRelativeApproximation
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hY : IsAlgebraicSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (V : Subfunctor (viewOverIntegers B S hS Y))
    (hV : IsOpenSubspace B (⊤_ Scheme.{u}) B.contains_terminal V)
    (hVqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal V.toFunctor)
    (fV : viewOverIntegers B S hS X ⟶ V.toFunctor)
    (hfV : fV ≫ V.ι = (OverShriek.relocalizePresheafFunctor
      (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal)).map f)
    (hR : HasRelativeApproximation B fV) :
    ∃ (I : Type (u + 1)) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirectedOrder I)
      (D : Iᵒᵖ ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u))
      (t : D ⟶ (Functor.const Iᵒᵖ).obj Y) (p : (Functor.const Iᵒᵖ).obj X ⟶ D)
      (_ : IsLimit (Cone.mk X p)),
      (p ≫ t = (Functor.const Iᵒᵖ).map f) ∧
        (∀ i, IsAlgebraicSpace B S hS (D.obj i)) ∧
        (∀ i, IsFinitePresentation B S hS (t.app i)) ∧
        (∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsAffineHom B S hS (D.map g)) := by
  let g : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  obtain ⟨R⟩ := hR
  let := R.preorder
  let := R.nonempty
  let := R.isDirected
  obtain ⟨E, q, s, ⟨hs⟩, hsq, hE, hq, hEaff⟩ := exists_isLimit_finitePresentation_over_integers B
    (isAlgebraicSpace_viewOver B S (⊤_ Scheme.{u}) hS B.contains_terminal g Y hY)
    (isAbsolutelyQuasiSeparated_viewOverIntegers B S hS Y hYqs) V hV hVqc fV R
  obtain ⟨D, t, p, e, ⟨hp⟩, hpt, ht⟩ := Functor.exists_isLimit_of_isLimit_over
    (smallerBasePresheafEquivalence B S (⊤_ Scheme.{u}) hS B.contains_terminal g).functor
    (smallerBasePresheafForgetIso B S (⊤_ Scheme.{u}) hS B.contains_terminal g) f q s hs
    (fun i ↦ (hsq i).trans hfV)
  refine ⟨R.I, inferInstance, inferInstance, inferInstance, D, t, p, hp, hpt, fun i ↦ ?_,
    fun i ↦ ?_, fun {i j} a ↦ ?_⟩
  · exact (isAlgebraicSpace_viewOver_iff B S (⊤_ Scheme.{u}) hS B.contains_terminal g _).1
      (AlgebraicGeometry.isAlgebraicSpace_of_iso B (⊤_ Scheme.{u}) B.contains_terminal (e.app i)
        (hE i))
  · exact isFinitePresentation_of_relocalizeMap B S hS (⊤_ Scheme.{u}) B.contains_terminal g _
      (isFinitePresentation_of_arrowIso B (⊤_ Scheme.{u}) B.contains_terminal (q.app i) _
        (e.inv.app i) (𝟙 _)
        (by rw [ht i, Iso.inv_hom_id_app_assoc, Category.comp_id]) (hq i))
  · refine isAffineHom_of_isAffineHom_relocalizeMap B S
      (⊤_ Scheme.{u}) hS B.contains_terminal g _ ?_
    have h := NatIso.naturality_2 e a
    exact h ▸ isAffineHom_iso_comp (e.hom.app i) (isAffineHom_comp_iso (e.inv.app j) (hEaff a))

end AlgebraicGeometry.Space

end

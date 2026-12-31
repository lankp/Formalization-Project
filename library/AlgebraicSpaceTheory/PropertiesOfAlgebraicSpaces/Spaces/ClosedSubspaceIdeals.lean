/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceIdeals.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZeroScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap

/-!
# The ideal of a closed subspace on an étale chart

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces over `S`.  The kernel of the
structure map `𝒪_Y ⟶ f_*𝒪_X` over an étale chart `V` of `Y` is the kernel of pullback of functions
along `X ×_Y V ⟶ V`.  So the ideal of a closed subspace `Z` of `X` over a chart `U` is the kernel of
`Γ(U) ⟶ Γ(Z ×_X U)`.

## Main results

* `AlgebraicGeometry.Space.mem_ker_structureSharp_iff`: a function is in the kernel of the structure
  map exactly when all its pullbacks to charts are zero.
* `AlgebraicGeometry.Space.ker_structureSharp_eq`: the kernel for a representable morphism.
* `AlgebraicGeometry.Space.definingIdealAt_eq_ker`: the ideal of a closed subspace.
* `AlgebraicGeometry.Space.definingIdealAt_antitone`: a smaller closed subspace has a larger ideal.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The kernel of the structure map -/

section ChartKernel

variable {X Y : AlgebraicSpaces B S hS}

/-- The projections of the zero section of the direct image of `𝒪_X` are zero. -/
theorem chartProjection_ringZeroObj (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    (chartProjection B S hS f V j).app (structureSetSheaf B S hS X)
        (ringZeroObj (structureRingSheaf B S hS X) (directImageSections B S hS f V)) = 0 :=
  (ringZeroObj_naturality (structureRingSheaf B S hS X)
    (chartProjection B S hS f V j)).trans
      (sectionsFunctor_map_ringZeroHom (structureRingSheaf B S hS X) j.right default)

/-- The comparison of the direct image with its right Kan extension form is injective on sections.
-/
theorem injective_smallEtaleDirectImageRanIso_app (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    Function.Injective
      (((pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
        (structureRingSheaf B S hS X)
        (smallEtaleDirectImageRanIso B S hS f).inv).hom.app (op V)).hom) :=
  ((isIso_iff_bijective ((sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).map
    ((smallEtaleDirectImageRanIso B S hS f).inv.app
      (structureSetSheaf B S hS X)))).1 inferInstance).1

/-- The structure map sends a function on `V` to zero exactly when all its pullbacks to charts are
zero. -/
theorem structureMapApp_eq_zero_iff (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (a : ToType ((structureRingSheaf B S hS Y).obj.obj (op V))) :
    structureMapApp B S hS f V a =
        ringZeroObj (structureRingSheaf B S hS X) (directImageSections B S hS f V) ↔
      ∀ j, chartPullbackRingHom B S hS f V j a = 0 :=
  ⟨fun h j ↦ (chartProjection_structureMapApp B S hS f V j a).symm.trans
      (h ▸ chartProjection_ringZeroObj B S hS f V j),
    fun h ↦ chartProjection_ext B S hS f V fun j ↦
      (chartProjection_structureMapApp B S hS f V j a).trans
        ((h j).trans (chartProjection_ringZeroObj B S hS f V j).symm)⟩

/-- A function on `V` is in the kernel of the structure map exactly when all its pullbacks to the
étale charts of `X` over `X ×_Y V` are zero. -/
theorem mem_ker_structureSharp_iff (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (a : ToType ((structureRingSheaf B S hS Y).obj.obj (op V))) :
    a ∈ RingHom.ker ((structureSharp B S hS f).hom.app (op V)).hom ↔
      ∀ j, a ∈ RingHom.ker (chartPullbackRingHom B S hS f V j) := by
  refine Iff.trans ?_ (structureMapApp_eq_zero_iff B S hS f V a)
  exact map_eq_zero_iff _ (injective_smallEtaleDirectImageRanIso_app B S hS f V)

/-! ### Representable morphisms -/

/-- A function whose pullback to `X ×_Y V` is zero has zero pullback to every étale chart of `X`
over `X ×_Y V`. -/
theorem ker_chartBaseChangeArrow_le (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    RingHom.ker (chartPullbackRingHom B S hS f V (chartBaseChangeArrow B S hS f hf V)) ≤
      RingHom.ker (chartPullbackRingHom B S hS f V j) := by
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  refine (congrArg (fun g ↦ g a) (chartPullback_comp B S hS f V
    (chartBaseChangeArrowHom B S hS f hf V j))).trans ?_
  change ((structureRingSheaf B S hS X).obj.map
      (chartBaseChangeArrowHom B S hS f hf V j).right).hom
      (chartPullbackRingHom B S hS f V (chartBaseChangeArrow B S hS f hf V) a) = 0
  rw [ha, map_zero]

/-- Let `f` be a representable morphism. The kernel of the structure map over `V` is the kernel of
pullback of functions to `X ×_Y V`. -/
theorem ker_structureSharp_eq (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    RingHom.ker ((structureSharp B S hS f).hom.app (op V)).hom =
      RingHom.ker (chartPullbackRingHom B S hS f V (chartBaseChangeArrow B S hS f hf V)) :=
  le_antisymm (fun a ha ↦ (mem_ker_structureSharp_iff B S hS f V a).1 ha _)
    fun a ha ↦ (mem_ker_structureSharp_iff B S hS f V a).2
      fun j ↦ ker_chartBaseChangeArrow_le B S hS f hf V j ha

/-- Pullback of functions to the base change of `V` is pullback along the projection `X ×_Y V ⟶ V`.
-/
theorem chartPullbackRingHom_chartBaseChangeArrow (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    chartPullbackRingHom B S hS f V (chartBaseChangeArrow B S hS f hf V) =
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hf.snd V.1.hom)).op).hom :=
  congrArg (fun m ↦ (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op).hom)
    (chartBaseChangeMap_chartBaseChangeArrow B S hS f hf V)

end ChartKernel

/-! ### The ideal of a closed subspace -/

section DefiningIdeal

/-- The ideal of a closed subspace `Z` of `X` over an étale chart `U` is the kernel of pullback of
functions along `Z ×_X U ⟶ U`. -/
theorem definingIdealAt_eq_ker (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (U : SmallEtale B S hS X.1) :
    definingIdealAt B S hS X Z (op U) =
      RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        (Z.2.2.rep.snd U.1.hom)).op).hom := by
  rw [show definingIdealAt B S hS X Z (op U) =
      RingHom.ker ((structureSharp B S hS (ObjectProperty.homMk Z.1.ι :
        (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X)).hom.app (op U)).hom from rfl,
    ker_structureSharp_eq B S hS _ Z.2.2.rep U,
    chartPullbackRingHom_chartBaseChangeArrow]
  rfl

/-- The kernel of pullback of functions along `n` is contained in that along `m ≫ n`. -/
theorem ker_le_ker_comp {T₁ T₂ T₃ : BigFppfOver B S hS} (m : T₁ ⟶ T₂) (n : T₂ ⟶ T₃) :
    RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map n).op).hom ≤
      RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (m ≫ n)).op).hom := by
  intro a ha
  refine RingHom.mem_ker.mpr ?_
  rw [Functor.map_comp, op_comp, Functor.map_comp, CommRingCat.hom_comp,
    RingHom.coe_comp, Function.comp_apply, RingHom.mem_ker.mp ha, map_zero]

/-- A smaller closed subspace has a larger ideal over every étale chart. -/
theorem definingIdealAt_antitone (X : AlgebraicSpaces B S hS)
    (Z W : ClosedSubspaces B S hS X.1) (hZW : Z.1 ≤ W.1) (U : SmallEtale B S hS X.1) :
    definingIdealAt B S hS X W (op U) ≤ definingIdealAt B S hS X Z (op U) := by
  rw [definingIdealAt_eq_ker, definingIdealAt_eq_ker]
  have hcond : (Z.2.2.rep.fst U.1.hom ≫ Subfunctor.homOfLe hZW) ≫ W.1.ι =
      yoneda.map (Z.2.2.rep.snd U.1.hom) ≫ U.1.hom := by
    rw [Category.assoc, Subfunctor.homOfLe_ι]
    exact Z.2.2.rep.w U.1.hom
  refine le_of_le_of_eq (ker_le_ker_comp B S hS (W.2.2.rep.lift
      (Z.2.2.rep.fst U.1.hom ≫ Subfunctor.homOfLe hZW) (Z.2.2.rep.snd U.1.hom) hcond)
      (W.2.2.rep.snd U.1.hom))
    (congrArg (fun t ↦ RingHom.ker
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map t).op).hom)
      (W.2.2.rep.lift_snd _ _ hcond))

end DefiningIdeal

end AlgebraicGeometry.Space

end

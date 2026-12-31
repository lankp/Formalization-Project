/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionStructureMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp

/-!
# The structure map of a closed immersion of algebraic spaces

Let `f : X ⟶ Y` be a closed immersion of algebraic spaces over `S`.  Then the structure map `f♯ :
𝒪_Y ⟶ f_*𝒪_X` is locally surjective.

For a representable morphism, the sections of `f_*𝒪_X` over an étale chart `V` of `Y` are the
functions on the scheme `X ×_Y V`, and the structure map is pullback of functions along `X ×_Y V ⟶
V`.

## Main definitions

* `AlgebraicGeometry.Space.chartBaseChangeArrow`: the scheme `X ×_Y V` as an étale chart of `X` over
  itself.

## Main results

* `AlgebraicGeometry.Space.chartBaseChangeArrowIsInitial`: it is initial among the étale charts of
  `X` over `X ×_Y V`.
* `AlgebraicGeometry.Space.chartBaseChangeMap_chartBaseChangeArrow`: its morphism to `V` is the
  projection.
* `AlgebraicGeometry.Space.isLocallySurjective_structureSharp`: the structure map of a closed
  immersion is locally surjective.

## Implementation notes

`AlgebraicGeometry.Space.chartBaseChangeArrow` is an `abbrev`, since statements about it use its
underlying chart.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The base change of a chart -/

/-- The base change of an étale chart `V` of `Y` along a representable morphism, as an étale chart
of `X` over `X ×_Y V`. -/
abbrev chartBaseChangeArrow (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1) :
    StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op :=
  StructuredArrow.mk (Y := op ((smallBaseChange B S hS f hf).obj V))
    (smallBaseChangeComparisonIso B S hS f hf V).hom.op

/-- The morphism from `chartBaseChangeArrow` to an étale chart of `X` over `X ×_Y V`. -/
def chartBaseChangeArrowHom (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    chartBaseChangeArrow B S hS f hf V ⟶ j :=
  haveI := comparisonFunctor_full B S hS X
  StructuredArrow.homMk
    ((comparisonFunctor B S hS X).preimage
      (j.hom.unop ≫ (smallBaseChangeComparisonIso B S hS f hf V).inv)).op (by
    apply Quiver.Hom.unop_inj
    change (comparisonFunctor B S hS X).map ((comparisonFunctor B S hS X).preimage
          (j.hom.unop ≫ (smallBaseChangeComparisonIso B S hS f hf V).inv)) ≫
        (smallBaseChangeComparisonIso B S hS f hf V).hom = j.hom.unop
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The base change of `V` is initial among the étale charts of `X` over `X ×_Y V`. -/
def chartBaseChangeArrowIsInitial (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1) : IsInitial (chartBaseChangeArrow B S hS f hf V) := by
  have := comparisonFunctor_faithful B S hS X
  have : IsIso ((chartBaseChangeArrow B S hS f hf V).hom.unop) :=
    inferInstanceAs (IsIso (smallBaseChangeComparisonIso B S hS f hf V).hom)
  refine IsInitial.ofUniqueHom (chartBaseChangeArrowHom B S hS f hf V) (fun j m ↦ ?_)
  apply StructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply (comparisonFunctor B S hS X).map_injective
  have hm := congrArg Quiver.Hom.unop (StructuredArrow.w m)
  have hd := congrArg Quiver.Hom.unop
    (StructuredArrow.w (chartBaseChangeArrowHom B S hS f hf V j))
  change (comparisonFunctor B S hS X).map m.right.unop ≫ _ = j.hom.unop at hm
  change (comparisonFunctor B S hS X).map
    (chartBaseChangeArrowHom B S hS f hf V j).right.unop ≫ _ = j.hom.unop at hd
  exact (cancel_mono _).mp (hm.trans hd.symm)

/-- The morphism from the base change of `V` to `V` is the projection. -/
theorem chartBaseChangeMap_chartBaseChangeArrow (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    chartBaseChangeMap B S hS f V (chartBaseChangeArrow B S hS f hf V) = hf.snd V.1.hom := by
  apply yoneda.map_injective
  rw [yoneda_map_chartBaseChangeMap]
  exact congrArg (·.hom) (smallBaseChangeComparisonIso_hom_projection B S hS f hf V)

/-! ### Surjectivity over a chart -/

/-- The projections `chartProjection` are compatible with morphisms of étale charts of `X` over `X
×_Y V`. -/
theorem chartProjection_naturality (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {j₁ j₂ : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op}
    (φ : j₁ ⟶ j₂)
    (t : ((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj).obj
      (op (chartBaseChange B S hS f V))) :
    (chartProjection B S hS f V j₂).app (structureSetSheaf B S hS X) t =
      (structureSetSheaf B S hS X).obj.map φ.right
        ((chartProjection B S hS f V j₁).app (structureSetSheaf B S hS X) t) := by
  rw [chartProjection_app_apply, chartProjection_app_apply]
  exact (congrArg (fun k ↦ k t) (((Functor.RightExtension.mk _
    ((comparisonFunctor B S hS X).op.ranCounit.app
      (structureSetSheaf B S hS X).obj)).coneAt
    (op (chartBaseChange B S hS f V))).w φ)).symm

/-- The projection to the base change of `V` is injective on sections of the direct image. -/
private theorem injective_chartProjection_chartBaseChangeArrow_aux (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    Function.Injective ((chartProjection B S hS f V (chartBaseChangeArrow B S hS f hf V)).app
      (structureSetSheaf B S hS X)) := by
  intro a b hab
  refine chartProjection_ext B S hS f V fun j ↦ ?_
  refine (chartProjection_naturality B S hS f V
    (chartBaseChangeArrowHom B S hS f hf V j) a).trans ?_
  refine Eq.trans ?_ (chartProjection_naturality B S hS f V
    (chartBaseChangeArrowHom B S hS f hf V j) b).symm
  exact congrArg ((structureSetSheaf B S hS X).obj.map
    (chartBaseChangeArrowHom B S hS f hf V j).right) hab

/-- Let `f` be a representable morphism. The structure map is surjective over `V` if pullback of
functions along `X ×_Y V ⟶ V` is surjective. -/
theorem surjective_structureMapApp (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1)
    (h : Function.Surjective
      (chartPullback B S hS f V (chartBaseChangeArrow B S hS f hf V))) :
    Function.Surjective (structureMapApp B S hS f V) := by
  intro t
  obtain ⟨g, hg⟩ := h ((chartProjection B S hS f V (chartBaseChangeArrow B S hS f hf V)).app
    (structureSetSheaf B S hS X) t)
  exact ⟨g, injective_chartProjection_chartBaseChangeArrow_aux B S hS f hf V
    ((chartProjection_structureMapApp B S hS f V _ g).trans hg)⟩

/-- The structure map of a closed immersion is surjective over an affine étale chart. -/
theorem surjective_structureMapApp_of_isAffine (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)) :
    Function.Surjective (structureMapApp B S hS f V) := by
  have : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hf.rep.snd V.1.hom)) := hf.property_snd V.1.hom
  refine surjective_structureMapApp B S hS f hf.rep V ?_
  rw [chartPullback, chartBaseChangeMap_chartBaseChangeArrow, Scheme.Γ_map_op]
  exact (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine
    ((BigFppfOver.toScheme B S hS).map (hf.rep.snd V.1.hom))).2

/-! ### Local surjectivity -/

/-- The structure map of a closed immersion, with values in the right Kan extension form of the
direct image, is locally surjective. -/
theorem isLocallySurjective_structureSharpRan (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) :
    Sheaf.IsLocallySurjective (structureSharpRan B S hS f) := by
  have : (AffineEtale.inclusion B S hS Y.1).IsCoverDense (SmallEtale.topology B S hS Y.1) :=
    (AffineEtale.inclusion_isSpecialCocontinuous B S hS Y.1 Y.2).2.isCoverDense'
  refine ⟨fun {V} s ↦ ?_⟩
  refine (SmallEtale.topology B S hS Y.1).superset_covering ?_
    ((AffineEtale.inclusion B S hS Y.1).is_cover_of_isCoverDense
      (SmallEtale.topology B S hS Y.1) V)
  rintro W g ⟨⟨A, l, m, hfac⟩⟩
  refine hfac ▸ (Presheaf.imageSieve (structureSharpRan B S hS f).hom s).downward_closed ?_ l
  exact surjective_structureMapApp_of_isAffine B S hS f hf A.1 A.2 _

/-- The structure map `𝒪_Y ⟶ f_*𝒪_X` of a closed immersion of algebraic spaces is locally
surjective. -/
theorem isLocallySurjective_structureSharp (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) :
    Sheaf.IsLocallySurjective (structureSharp B S hS f) := by
  have := isLocallySurjective_structureSharpRan B S hS f hf
  have : Sheaf.IsLocallySurjective (pullbackRingSheafMapOfNatTrans
      (SmallEtale.topology B S hS Y.1) (structureRingSheaf B S hS X)
      (smallEtaleDirectImageRanIso B S hS f).inv) := by
    refine (Presheaf.isLocallySurjective_iff_whisker_forget _ _).2 ?_
    change Presheaf.IsLocallySurjective _ ((sheafCompose (SmallEtale.topology B S hS Y.1)
      (forget RingCat.{u})).map (pullbackRingSheafMapOfNatTrans
        (SmallEtale.topology B S hS Y.1) (structureRingSheaf B S hS X)
        (smallEtaleDirectImageRanIso B S hS f).inv)).hom
    rw [ringSheafMap_pullbackRingSheafMapOfNatTrans]
    exact Sheaf.isLocallySurjective_of_iso ((smallEtaleDirectImageRanIso B S hS f).inv.app
      ((structureRingSheaf B S hS X).ringSheaf))
  exact Sheaf.isLocallySurjective_comp _ _

end AlgebraicGeometry.Space

end

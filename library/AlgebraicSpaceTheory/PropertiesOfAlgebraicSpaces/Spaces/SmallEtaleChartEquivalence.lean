/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving

/-!
# The slice of the small étale site at a chart

Let `X` be an étale chart of a presheaf `F` with source `U`.  The small étale site of `U` is
equivalent to the slice of the small étale site of `F` at `X`.

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence`: this equivalence, given by the
  functors `AlgebraicGeometry.Space.SmallEtale.chartLocalization` and
  `AlgebraicGeometry.Space.SmallEtale.chartLocalizationInverse`.

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

namespace SmallEtale

variable (X : SmallEtale B S hS F)

/-- A morphism of the site between two étale charts of a presheaf is itself an étale chart of its
target. -/
theorem presheaf_etale_yoneda_map {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {V U : BigFppfOver B S hS} {a : yoneda.obj V ⟶ G} {c : yoneda.obj U ⟶ G} (l : V ⟶ U)
    (ha : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hc : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c)
    (hl : yoneda.map l ≫ c = a) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map l) :=
  presheaf_yoneda_map_of_inverseImage B S hS (P := @AlgebraicGeometry.Etale.{u}) inferInstance l
    (etale_of_comp_etale_chart B S hS ha hc hl)

/-- The étale chart of `F` over `X` given by an étale chart of the source of `X`. -/
noncomputable def chartLocalizationObj
    (A : SmallEtale B S hS (yoneda.obj ((toOver B S hS F).obj X))) : Over X := by
  let φ := X.obj.hom
  let α := A.obj.hom
  let f := yonedaEquiv α
  have hα : yoneda.map f = α := yonedaEquiv.injective rfl
  have hA : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf α := A.property
  rw [← hα] at hA
  have hf : Etale ((BigFppfOver.toScheme B S hS).map f) :=
    MorphismProperty.of_relative_map (P := MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) (F := yoneda) hA
  have hcomp : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (α ≫ φ) := by
    simpa [hα] using etale_comp_of_scheme B S hS f φ hf X.property
  exact Over.mk (Y := ⟨CostructuredArrow.mk (α ≫ φ), hcomp⟩)
    (ObjectProperty.homMk (CostructuredArrow.homMk f (by rw [hα]; rfl)))

/-- The functor from the small étale site of the source of `X` to the slice of the small étale site
of `F` at `X`, given by composition with `X`. -/
noncomputable def chartLocalization :
    SmallEtale B S hS (yoneda.obj ((toOver B S hS F).obj X)) ⥤ Over X where
  obj A := chartLocalizationObj B S hS F X A
  map {A A'} m := by
    dsimp only [chartLocalizationObj]
    refine Over.homMk (ObjectProperty.homMk
      (CostructuredArrow.homMk m.hom.left ?_)) ?_
    · change (yoneda.map m.hom.left ≫ A'.obj.hom) ≫ X.obj.hom = A.obj.hom ≫ X.obj.hom
      rw [CostructuredArrow.w m.hom]
    · apply InducedCategory.hom_ext
      apply CostructuredArrow.ext
      simp only [Over.mk_hom, ObjectProperty.homMk_hom, CostructuredArrow.homMk_left]
      change m.hom.left ≫ yonedaEquiv A'.obj.hom = yonedaEquiv A.obj.hom
      calc
        m.hom.left ≫ yonedaEquiv A'.obj.hom =
            (yoneda.obj ((toOver B S hS F).obj X)).map m.hom.left.op
              (yonedaEquiv A'.obj.hom) := by simp
        _ = yonedaEquiv (yoneda.map m.hom.left ≫ A'.obj.hom) :=
          yonedaEquiv_naturality A'.obj.hom m.hom.left
        _ = yonedaEquiv A.obj.hom := congrArg yonedaEquiv (CostructuredArrow.w m.hom)
  map_id A := by ext; rfl
  map_comp f g := by ext; rfl

/-- The étale chart of the source of `X` given by an étale chart of `F` over `X`. -/
noncomputable def chartLocalizationInverseObj (Z : Over X) :
    SmallEtale B S hS (yoneda.obj ((toOver B S hS F).obj X)) :=
  ⟨CostructuredArrow.mk (yoneda.map Z.hom.hom.left),
    presheaf_etale_yoneda_map B S hS Z.hom.hom.left Z.left.property X.property
      (CostructuredArrow.w Z.hom.hom)⟩

/-- The functor from the slice of the small étale site of `F` at `X` to the small étale site of the
source of `X`. -/
noncomputable def chartLocalizationInverse :
    Over X ⥤ SmallEtale B S hS (yoneda.obj ((toOver B S hS F).obj X)) where
  obj Z := chartLocalizationInverseObj B S hS F X Z
  map {Z Z'} f := by
    dsimp only [chartLocalizationInverseObj]
    refine ObjectProperty.homMk (CostructuredArrow.homMk f.left.hom.left ?_)
    have hw : f.left.hom.left ≫ Z'.hom.hom.left = Z.hom.hom.left :=
      congrArg (fun g ↦ g.hom.left) (Over.w f)
    change yoneda.map f.left.hom.left ≫ yoneda.map Z'.hom.hom.left =
      yoneda.map Z.hom.hom.left
    rw [← Functor.map_comp, hw]
  map_id Z := by ext; rfl
  map_comp f g := by ext; rfl

/-- The unit of the equivalence `chartLocalizationEquivalence`. -/
noncomputable def chartLocalizationUnitIso :
    𝟭 (SmallEtale B S hS (yoneda.obj ((toOver B S hS F).obj X))) ≅
      chartLocalization B S hS F X ⋙ chartLocalizationInverse B S hS F X := by
  refine NatIso.ofComponents (fun A ↦ ?_) ?_
  · refine ObjectProperty.isoMk
      (P := IsEtaleChart B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      (CostructuredArrow.isoMk (Iso.refl A.obj.left) ?_)
    change yoneda.map (𝟙 A.obj.left) ≫ yoneda.map (yonedaEquiv A.obj.hom) = A.obj.hom
    have hα : yoneda.map (yonedaEquiv A.obj.hom) = A.obj.hom := yonedaEquiv.injective rfl
    simp [hα]
  · intro A A' f
    ext
    rfl

/-- The counit of the equivalence `chartLocalizationEquivalence`. -/
noncomputable def chartLocalizationCounitIso :
    chartLocalizationInverse B S hS F X ⋙ chartLocalization B S hS F X ≅ 𝟭 (Over X) := by
  refine NatIso.ofComponents (fun Z ↦ ?_) ?_
  · refine Over.isoMk (ObjectProperty.isoMk (P := IsEtaleChart B S hS F)
      (CostructuredArrow.isoMk (Iso.refl _) ?_)) ?_
    · exact (CostructuredArrow.w Z.hom.hom).symm
    · apply InducedCategory.hom_ext
      apply CostructuredArrow.ext
      exact (yonedaEquiv_yoneda_map Z.hom.hom.left).symm
  · intro Z Z' f
    ext
    rfl

/-- The small étale site of the source of an étale chart `X` of `F` is equivalent to the slice of
the small étale site of `F` at `X`. -/
@[stacks 04M0]
noncomputable def chartLocalizationEquivalence :
    SmallEtale B S hS (yoneda.obj ((toOver B S hS F).obj X)) ≌ Over X :=
  CategoryTheory.Equivalence.mk (chartLocalization B S hS F X) (chartLocalizationInverse B S hS F X)
    (chartLocalizationUnitIso B S hS F X) (chartLocalizationCounitIso B S hS F X)

end SmallEtale

end Space

end AlgebraicGeometry

end

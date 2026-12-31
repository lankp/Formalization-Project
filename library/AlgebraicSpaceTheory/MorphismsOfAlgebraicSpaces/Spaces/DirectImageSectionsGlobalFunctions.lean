/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageSectionsGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageChartProjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedGlobalFunctionsIntegral
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionRan
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.SelfProduct
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The direct image of the structure sheaf along a universally closed morphism

Let $f \colon X \to Y$ be a morphism of algebraic spaces and `V` an étale chart of `Y`.  A section
of $f_*\mathcal{O}_X$ over `V` is a global function on $X \times_Y V$.  If `f` is universally
closed, these functions are integral over `V`.

## Main definitions

* `AlgebraicGeometry.Space.baseChangeSpaceChart`: an étale chart of $X \times_Y V$, as one of `X`.
* `AlgebraicGeometry.Space.directImageSectionsToGlobalFunctions`: the ring map from the sections of
  $f_*\mathcal{O}_X$ over `V` to the global functions on $X \times_Y V$.

## Main results

* `AlgebraicGeometry.Space.injective_directImageSectionsToGlobalFunctions`: the ring map is
  injective.
* `AlgebraicGeometry.Space.isIntegral_pushforwardAlgebra_of_universallyClosed`: if `f` is
  universally closed, then $f_*\mathcal{O}_X$ is integral over $\mathcal{O}_Y$.

## References

* [Stacks Project, Tag 0A0Q](https://stacks.math.columbia.edu/tag/0A0Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- An étale chart of $X \times_Y V$, as an étale chart of `X`. -/
noncomputable def baseChangeSpaceChart (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (c : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj) : SmallEtale B S hS X.1 :=
  ⟨CostructuredArrow.mk (c.obj.hom ≫
      ((SpacesEtale.inclusion B S hS X).obj (chartBaseChange B S hS f V)).hom.hom),
    presheaf_etale_of_isEtale B S hS (isEtale_comp B S hS
      (isEtale_of_presheaf_etale B S hS c.2) (chartBaseChange B S hS f V).property)⟩

/-- The morphism over `X` from an étale chart of $X \times_Y V$ to $X \times_Y V$. -/
noncomputable def baseChangeSpaceChartHom (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (c : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj) :
    (comparisonFunctor B S hS X).obj (baseChangeSpaceChart B S hS f V c) ⟶
      chartBaseChange B S hS f V :=
  ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk c.obj.hom) rfl)

/-- An étale chart of $X \times_Y V$, as an index of the limit of sections over the étale charts of
`X`. -/
noncomputable def baseChangeSpaceChartIndex (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (c : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj) :
    StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op :=
  StructuredArrow.mk (baseChangeSpaceChartHom B S hS f V c).op

/-- A morphism of étale charts of $X \times_Y V$, as one of étale charts of `X`. -/
noncomputable def baseChangeSpaceChartMap (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {c c' : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj} (g : c ⟶ c') :
    baseChangeSpaceChart B S hS f V c ⟶ baseChangeSpaceChart B S hS f V c' :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    ((SmallEtale.toOver B S hS (chartBaseChangeSpace B S hS f V).obj).map g)
    (congrArg (· ≫ ((SpacesEtale.inclusion B S hS X).obj (chartBaseChange B S hS f V)).hom.hom)
      (CostructuredArrow.w g.hom)))

/-- The morphism of the site of a morphism of étale charts of $X \times_Y V$ is the same for `X`. -/
theorem toOver_map_baseChangeSpaceChartMap (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {c c' : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj} (g : c ⟶ c') :
    (SmallEtale.toOver B S hS X.1).map (baseChangeSpaceChartMap B S hS f V g) =
      (SmallEtale.toOver B S hS (chartBaseChangeSpace B S hS f V).obj).map g :=
  rfl

/-- The morphisms from the étale charts to $X \times_Y V$ commute with the morphisms of charts. -/
theorem comparisonFunctor_map_baseChangeSpaceChartMap_comp (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1)
    {c c' : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj} (g : c ⟶ c') :
    (comparisonFunctor B S hS X).map (baseChangeSpaceChartMap B S hS f V g) ≫
        baseChangeSpaceChartHom B S hS f V c' = baseChangeSpaceChartHom B S hS f V c := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (ObjectProperty.hom_ext _ ?_))
  change ((SpacesEtale.toSpaces B S hS X).map
      ((comparisonFunctor B S hS X).map (baseChangeSpaceChartMap B S hS f V g))).hom ≫
    c'.obj.hom = c.obj.hom
  rw [toSpaces_comparisonFunctor_map_hom B S hS X (baseChangeSpaceChartMap B S hS f V g),
    toOver_map_baseChangeSpaceChartMap]
  exact CostructuredArrow.w g.hom

/-- The morphism of indices of a morphism of étale charts of $X \times_Y V$. -/
noncomputable def baseChangeSpaceChartIndexMap (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {c c' : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj} (g : c ⟶ c') :
    baseChangeSpaceChartIndex B S hS f V c' ⟶ baseChangeSpaceChartIndex B S hS f V c :=
  StructuredArrow.homMk (baseChangeSpaceChartMap B S hS f V g).op
    (congrArg Quiver.Hom.op
      (comparisonFunctor_map_baseChangeSpaceChartMap_comp B S hS f V g))

/-- The projections of the direct image to the charts of `X` are natural in the chart. -/
theorem directImageChartProjection_naturality (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {j₁ j₂ : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op}
    (φ : j₁ ⟶ j₂)
    (a : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj
        (structureSetSheaf B S hS X)) :
    (structureSetSheaf B S hS X).obj.map φ.right
        ((directImageChartProjection B S hS f V j₁).app (structureSetSheaf B S hS X) a) =
      (directImageChartProjection B S hS f V j₂).app (structureSetSheaf B S hS X) a := by
  rw [directImageChartProjection_app_apply, directImageChartProjection_app_apply]
  exact (chartProjection_naturality B S hS f V φ _).symm

/-- A surjective étale chart of $X \times_Y V$ covers it in the étale site of `X`. -/
theorem singleton_baseChangeSpaceChartHom_mem_topology (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (c : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj)
    (hc : IsSurjective B S hS c.obj.hom) :
    Sieve.generate (Presieve.singleton (baseChangeSpaceChartHom B S hS f V c)) ∈
      SpacesEtale.topology B S hS X (chartBaseChange B S hS f V) := by
  have hE : SpacesEtale.IsCovering B S hS X
      ⟨chartBaseChange B S hS f V,
        PreZeroHypercover.singleton (baseChangeSpaceChartHom B S hS f V c)⟩ := by
    intro x
    obtain ⟨y, hy⟩ := hc x
    exact ⟨default, y, hy⟩
  rw [show Presieve.singleton (baseChangeSpaceChartHom B S hS f V c) =
    (PreZeroHypercover.singleton (baseChangeSpaceChartHom B S hS f V c)).presieve₀ from
    (PreZeroHypercover.presieve₀_singleton _).symm]
  exact Precoverage.generate_mem_toGrothendieck ⟨_, rfl, hE⟩

/-- A section of $f_*\mathcal{O}_X$ over `V` is determined by its value on one étale chart of `X`
that covers $X \times_Y V$. -/
theorem injective_directImageChartProjection_of_singleton_covering (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (hj : Sieve.generate (Presieve.singleton j.hom.unop) ∈
      SpacesEtale.topology B S hS X (chartBaseChange B S hS f V)) :
    Function.Injective ((directImageChartProjection B S hS f V j).app
      (structureSetSheaf B S hS X)) := by
  have hcancel : ∀ z : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj
        (structureSetSheaf B S hS X),
      ((smallEtaleDirectImageRanIso B S hS f).inv.app (structureSetSheaf B S hS X)).hom.app
          (op V)
        (((smallEtaleDirectImageRanIso B S hS f).hom.app
          (structureSetSheaf B S hS X)).hom.app (op V) z) = z := fun z ↦
    Sheaf.hom_congr_app_apply
      (((smallEtaleDirectImageRanIso B S hS f).app (structureSetSheaf B S hS X)).hom_inv_id)
      (op V) z
  intro a b h
  rw [directImageChartProjection_app_apply, directImageChartProjection_app_apply] at h
  exact Function.LeftInverse.injective hcancel
    (injective_chartProjection_of_singleton_covering B S hS f V j hj h)

/-- The ring map from the sections of $f_*\mathcal{O}_X$ over an étale chart `V` of `Y` to the
global functions on $X \times_Y V$. -/
noncomputable def directImageSectionsToGlobalFunctions (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1) :
    (pushforwardAlgebra B S hS (Over.mk f)).right.obj.obj (op V) →+*
      globalFunctions B S hS (chartBaseChangeSpace B S hS f V).obj where
  toFun a := ⟨fun c ↦ (directImageChartProjectionRingHom B S hS f V
      (baseChangeSpaceChartIndex B S hS f V c.unop)).hom a,
    fun {_ _} g ↦ directImageChartProjection_naturality B S hS f V
      (baseChangeSpaceChartIndexMap B S hS f V g.unop) a⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

/-- The value of the global function of a section on an étale chart of $X \times_Y V$ is the
projection of the section to the chart. -/
@[simp]
theorem directImageSectionsToGlobalFunctions_val (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (a : (pushforwardAlgebra B S hS (Over.mk f)).right.obj.obj (op V))
    (c : (SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj)ᵒᵖ) :
    (directImageSectionsToGlobalFunctions B S hS f V a).val c =
      (directImageChartProjectionRingHom B S hS f V
        (baseChangeSpaceChartIndex B S hS f V c.unop)).hom a :=
  rfl

/-- The ring map from the sections of $f_*\mathcal{O}_X$ over `V` to the global functions on $X
\times_Y V$ is injective. -/
theorem injective_directImageSectionsToGlobalFunctions (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1) :
    Function.Injective (directImageSectionsToGlobalFunctions B S hS f V) := by
  obtain ⟨T, a, hsurj, hetale⟩ := (chartBaseChangeSpace B S hS f V).property.exists_atlas
  obtain ⟨c₀, hc₀⟩ : ∃ c : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj,
      IsSurjective B S hS c.obj.hom :=
    ⟨⟨CostructuredArrow.mk a, hetale⟩,
      (presheafSurjective_iff_isSurjective_yoneda B S hS (chartBaseChangeSpace B S hS f V).obj
        (chartBaseChangeSpace B S hS f V).property T a).1 hsurj⟩
  intro x y h
  exact injective_directImageChartProjection_of_singleton_covering B S hS f V
    (baseChangeSpaceChartIndex B S hS f V c₀)
    (singleton_baseChangeSpaceChartHom_mem_topology B S hS f V c₀ hc₀)
    (congrFun (congrArg Subtype.val h) (op c₀))

/-- The morphism from an étale chart of $X \times_Y V$ to `V` is induced by the projection to `V`.
-/
theorem chartBaseChangeMap_baseChangeSpaceChartIndex (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (c : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj) :
    chartBaseChangeMap B S hS f V (baseChangeSpaceChartIndex B S hS f V c) =
      smallEtaleChartMapToBase B S hS (chartBaseChangeProjection B S hS f V).hom c :=
  rfl

/-- The global function on $X \times_Y V$ of a function on `V` is its pullback along the projection.
-/
theorem directImageSectionsToGlobalFunctions_algebraMap (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1)
    (c : SmallEtale B S hS (chartBaseChangeSpace B S hS f V).obj)
    (r : (structureSheaf B S hS Y.1 Y.2).obj.obj (op V)) :
    (directImageSectionsToGlobalFunctions B S hS f V
        ((pushforwardAlgebra B S hS (Over.mk f)).algebraMap (op V) r)).val (op c) =
      ((BigFppfOver.toScheme B S hS).map (smallEtaleChartMapToBase B S hS
        (chartBaseChangeProjection B S hS f V).hom c)).appTop.hom r := by
  have h1 : (pushforwardAlgebra B S hS (Over.mk f)).algebraMap (op V) r =
      ((structureSharp B S hS f).hom.app (op V)).hom r :=
    (congrArg (fun φ : (structureSheaf B S hS Y.1 Y.2).obj.obj (op V) →+*
        (pushforwardAlgebra B S hS (Over.mk f)).right.obj.obj (op V) ↦ φ r)
      (pushforwardAlgebra_algebraMap B S hS (Over.mk f) (op V))).trans
      (fSharp_app_apply B S hS f (op V) r)
  rw [directImageSectionsToGlobalFunctions_val, h1]
  refine Eq.trans (congrArg (fun φ : (structureRingSheaf B S hS Y).obj.obj (op V) →+*
      (structureRingSheaf B S hS X).obj.obj
        (baseChangeSpaceChartIndex B S hS f V c).right ↦ φ r)
    (hom_structureSharp_comp_directImageChartProjectionRingHom B S hS f V
      (baseChangeSpaceChartIndex B S hS f V c))) ?_
  exact congrArg (fun k ↦ ((BigFppfOver.toScheme B S hS).map k).appTop.hom r)
    (chartBaseChangeMap_baseChangeSpaceChartIndex B S hS f V c)

/-- If `f` is universally closed, then so is the projection $X \times_Y V \to V$. -/
theorem universallyClosed_chartBaseChangeProjection (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (huc : UniversallyClosed B S hS f.hom) :
    UniversallyClosed B S hS (chartBaseChangeProjection B S hS f V).hom :=
  universallyClosed_of_isPullback B S hS (chartBaseChangeSpace B S hS f V).property
    X.property ((SpacesEtale.toSpaces B S hS Y).obj
      ((comparisonFunctor B S hS Y).obj V)).property Y.property f.hom _ huc
    (isPullback_chartBaseChangeProjection B S hS f V)

/-- The direct image of the structure sheaf along a universally closed morphism of algebraic spaces
is an integral algebra. -/
@[stacks 0A0Q "first sentence: f_*O_X is integral over O_Y; only universal closedness of f \
  is used", ega "II 7.3.11" "Integrality of Γ(X"]
theorem isIntegral_pushforwardAlgebra_of_universallyClosed (f : X ⟶ Y)
    (huc : UniversallyClosed B S hS f.hom) :
    (pushforwardAlgebra B S hS (Over.mk f)).IsIntegral := by
  intro V hV
  refine RingHom.IsIntegral.tower_bot _ (directImageSectionsToGlobalFunctions B S hS f V)
    (injective_directImageSectionsToGlobalFunctions B S hS f V) ?_
  refine isIntegral_globalFunctions_of_universallyClosed B S hS
    (W := chartBaseChangeSpace B S hS f V) (V := (SmallEtale.toOver B S hS Y.1).obj V) hV
    (chartBaseChangeProjection B S hS f V).hom
    (universallyClosed_chartBaseChangeProjection B S hS f V huc) _ ?_
  intro c
  exact RingHom.ext fun r ↦ directImageSectionsToGlobalFunctions_algebraMap B S hS f V c r

end AlgebraicGeometry.Space

end

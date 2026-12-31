/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionChartBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtalePushforwardFullyFaithful
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal

/-!
# Base change of étale charts along an open immersion

Let `j : U ⟶ X` be an open immersion of algebraic spaces. Every étale chart `W` of `U` is an étale
chart of `X`, and its base change `W ×_X U` is `W`. So the base change functor on small étale sites
is cover dense and locally full, and the direct image of sheaves of sets along `j` is fully
faithful.

## Main definitions

* `AlgebraicGeometry.Space.openImmersionChart`: a chart of `U` as a chart of `X`.
* `AlgebraicGeometry.Space.baseChangeOpenImmersionChartIso`: the isomorphism `W ×_X U ≅ W`.
* `AlgebraicGeometry.Space.fullyFaithfulSmallEtalePushforwardOfIsOpenImmersion`: full faithfulness
  of the direct image.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 04FV](https://stacks.math.columbia.edu/tag/04FV)
-/

@[expose] public noncomputable section

open CategoryTheory

universe w v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U X : AlgebraicSpaces B S hS} (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom)

/-! ### Charts of an open subspace as charts of the ambient space -/

/-- An étale chart of `U` as an étale chart of `X`, by composition with the open immersion `j : U ⟶
X`. -/
abbrev openImmersionChart (W : SmallEtale B S hS U.1) : SmallEtale B S hS X.1 :=
  ⟨CostructuredArrow.mk (W.1.hom ≫ j.hom),
    isEtale_of_isOpenImmersion B S hS hj W.1.left W.1.hom W.2⟩

/-- A morphism of étale charts of `U` as a morphism of étale charts of `X`. -/
def openImmersionChartMap {W W' : SmallEtale B S hS U.1} (k : W ⟶ W') :
    openImmersionChart B S hS j hj W ⟶ openImmersionChart B S hS j hj W' :=
  ObjectProperty.homMk (CostructuredArrow.homMk k.hom.left (by
    change yoneda.map k.hom.left ≫ W'.1.hom ≫ j.hom = W.1.hom ≫ j.hom
    rw [← Category.assoc, CostructuredArrow.w k.hom]))

/-- The projection `W ×_X U ⟶ U` is the composite of `W ×_X U ⟶ W` and the structure morphism `W ⟶
U`. -/
theorem fst_openImmersionChart_eq (W : SmallEtale B S hS U.1) :
    hj.rep.fst (openImmersionChart B S hS j hj W).1.hom =
      yoneda.map (hj.rep.snd (openImmersionChart B S hS j hj W).1.hom) ≫ W.1.hom := by
  have hmono : Mono j.hom := mono_of_presheaf_isOpenImmersion hj
  exact (cancel_mono j.hom).mp ((hj.rep.w _).trans (Category.assoc _ _ _).symm)

/-- The projection `W ×_X U ⟶ W` as a morphism of étale charts of `U`. -/
def openImmersionChartProjection (W : SmallEtale B S hS U.1) :
    (smallBaseChange B S hS j hj.rep).obj (openImmersionChart B S hS j hj W) ⟶ W :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (hj.rep.snd (openImmersionChart B S hS j hj W).1.hom)
    (fst_openImmersionChart_eq B S hS j hj W).symm)

/-- The section `W ⟶ W ×_X U` of the projection given by the structure morphism of `W`. -/
def openImmersionChartSection (W : SmallEtale B S hS U.1) :
    W ⟶ (smallBaseChange B S hS j hj.rep).obj (openImmersionChart B S hS j hj W) :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (hj.rep.lift W.1.hom (𝟙 W.1.left) (by simp)) (hj.rep.lift_fst _ _ _))

/-- The isomorphism `W ×_X U ≅ W` for an étale chart `W` of `U`. -/
def baseChangeOpenImmersionChartIso (W : SmallEtale B S hS U.1) :
    (smallBaseChange B S hS j hj.rep).obj (openImmersionChart B S hS j hj W) ≅ W where
  hom := openImmersionChartProjection B S hS j hj W
  inv := openImmersionChartSection B S hS j hj W
  hom_inv_id := by
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (hj.rep.hom_ext ?_ ?_))
    · exact (CostructuredArrow.w _).trans (CostructuredArrow.w _).symm
    · change (hj.rep.snd _ ≫ hj.rep.lift _ _ _) ≫ _ = _
      rw [Category.assoc, hj.rep.lift_snd]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  inv_hom_id :=
    ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (hj.rep.lift_snd _ _ _))

/-- The isomorphism `W ×_X U ≅ W` is natural in `W`. -/
theorem openImmersionChartProjection_naturality {W W' : SmallEtale B S hS U.1} (k : W ⟶ W') :
    (smallBaseChange B S hS j hj.rep).map (openImmersionChartMap B S hS j hj k) ≫
        openImmersionChartProjection B S hS j hj W' =
      openImmersionChartProjection B S hS j hj W ≫ k :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (smallBaseChange_map_snd B S hS j hj.rep (openImmersionChartMap B S hS j hj k)))

/-! ### Cover density -/

/-- Base change of étale charts along an open immersion is cover dense. -/
theorem smallBaseChange_isCoverDense_of_isOpenImmersion :
    (smallBaseChange B S hS j hj.rep).IsCoverDense (SmallEtale.topology B S hS U.1) := by
  refine ⟨fun W ↦ (SmallEtale.topology B S hS U.1).covering_of_eq_top
    (Sieve.id_mem_iff_eq_top.1 ⟨⟨openImmersionChart B S hS j hj W,
      (baseChangeOpenImmersionChartIso B S hS j hj W).inv,
      (baseChangeOpenImmersionChartIso B S hS j hj W).hom,
      (baseChangeOpenImmersionChartIso B S hS j hj W).inv_hom_id⟩⟩)⟩

/-! ### Local fullness -/

/-- The projection `V ×_X U ⟶ V` as a morphism of étale charts of `X`. -/
def openImmersionChartToChart (V : SmallEtale B S hS X.1) :
    openImmersionChart B S hS j hj ((smallBaseChange B S hS j hj.rep).obj V) ⟶ V :=
  ObjectProperty.homMk (CostructuredArrow.homMk (hj.rep.snd V.1.hom) (hj.rep.w V.1.hom).symm)

/-- The base change along `j` of the projection `V ×_X U ⟶ V` is the projection
`(V ×_X U) ×_X U ⟶ V ×_X U`. -/
theorem smallBaseChange_map_openImmersionChartToChart (V : SmallEtale B S hS X.1) :
    (smallBaseChange B S hS j hj.rep).map (openImmersionChartToChart B S hS j hj V) =
      openImmersionChartProjection B S hS j hj
        ((smallBaseChange B S hS j hj.rep).obj V) := by
  refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (hj.rep.hom_ext ?_ ?_))
  · exact (CostructuredArrow.w _).trans (CostructuredArrow.w _).symm
  · exact smallBaseChange_map_snd B S hS j hj.rep (openImmersionChartToChart B S hS j hj V)

/-- Let `V` and `V'` be étale charts of `X` and `φ : V ×_X U ⟶ V' ×_X U` a morphism over `U`. There
is a morphism `a : W ⟶ V` of étale charts of `X` whose base change is an isomorphism, such that the
composite of the base change of `a` with `φ` is the base change of a morphism `W ⟶ V'`. -/
theorem exists_isIso_smallBaseChange_map_of_isOpenImmersion (V V' : SmallEtale B S hS X.1)
    (φ : (smallBaseChange B S hS j hj.rep).obj V ⟶
      (smallBaseChange B S hS j hj.rep).obj V') :
    ∃ (W : SmallEtale B S hS X.1) (a : W ⟶ V),
      IsIso ((smallBaseChange B S hS j hj.rep).map a) ∧
        ((smallBaseChange B S hS j hj.rep).imageSieve φ).arrows a := by
  refine ⟨openImmersionChart B S hS j hj ((smallBaseChange B S hS j hj.rep).obj V),
    openImmersionChartToChart B S hS j hj V, ?_,
    openImmersionChartMap B S hS j hj φ ≫ openImmersionChartToChart B S hS j hj V', ?_⟩
  · rw [smallBaseChange_map_openImmersionChartToChart]
    exact (baseChangeOpenImmersionChartIso B S hS j hj
      ((smallBaseChange B S hS j hj.rep).obj V)).isIso_hom
  · rw [Functor.map_comp, smallBaseChange_map_openImmersionChartToChart,
      openImmersionChartProjection_naturality,
      smallBaseChange_map_openImmersionChartToChart]

/-- Base change of étale charts along an open immersion is locally full. -/
theorem smallBaseChange_isLocallyFull_of_isOpenImmersion :
    (smallBaseChange B S hS j hj.rep).IsLocallyFull (SmallEtale.topology B S hS U.1) := by
  refine ⟨fun {V V'} φ ↦ ?_⟩
  obtain ⟨W, a, hiso, ha⟩ :=
    exists_isIso_smallBaseChange_map_of_isOpenImmersion B S hS j hj V V' φ
  refine (SmallEtale.topology B S hS U.1).covering_of_eq_top (Sieve.id_mem_iff_eq_top.1 ?_)
  simpa only [IsIso.inv_hom_id] using
    (((smallBaseChange B S hS j hj.rep).imageSieve φ).functorPushforward
      (smallBaseChange B S hS j hj.rep)).downward_closed
        (Sieve.image_mem_functorPushforward (smallBaseChange B S hS j hj.rep)
          ((smallBaseChange B S hS j hj.rep).imageSieve φ) ha)
        (inv ((smallBaseChange B S hS j hj.rep).map a))

/-! ### Full faithfulness of the direct image -/

/-- The direct image of sheaves of sets along an open immersion is fully faithful. -/
def fullyFaithfulSmallEtalePushforwardOfIsOpenImmersion :
    (smallToposMorphismTypeU B S hS j).pushforward.FullyFaithful :=
  fullyFaithfulSmallEtalePushforward B S hS j hj.rep
    (smallBaseChange_isCoverDense_of_isOpenImmersion B S hS j hj)
    (smallBaseChange_isLocallyFull_of_isOpenImmersion B S hS j hj)

end AlgebraicGeometry.Space

end

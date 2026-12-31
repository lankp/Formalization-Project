/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupEquivalenceRelationTransitivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupEquivalenceRelationNormalisation
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition

/-!
# The glueing relation of a blowup is an equivalence relation

Let `(U, R)` be an étale presentation of an algebraic space `X`, `𝓘` a quasi-coherent sheaf of
ideals of `𝒪_X`, and `P_U`, `P_R` the relative `Proj` of the Rees algebras of `𝓘|_U` and `𝓘|_R`. The
composition `R ×_U R ⟶ R` of the relation induces a morphism of relative `Proj` which makes
`P_R ⇉ P_U` transitive, so that it is an equivalence relation.

## Main definitions

* `AlgebraicGeometry.Space.presentationDouble` is the scheme `R ×_U R` of composable pairs of the
  relation, and `AlgebraicGeometry.Space.presentationComp` its composition `R ×_U R ⟶ R`.
* `AlgebraicGeometry.Space.reesProjDouble` is the relative `Proj` of the Rees algebra of
  `𝓘|_(R ×_U R)`.

## Main results

* `AlgebraicGeometry.Space.isPullback_reesProjDoubleRho`: the relative `Proj` over `R ×_U R` is the
  base change of `P_U`.
* `AlgebraicGeometry.Space.transitivity_post_reesProj`: `P_R ⇉ P_U` is transitive.
* `AlgebraicGeometry.Space.isEquivalenceRelation_post_reesProj`: `P_R ⇉ P_U` is an equivalence
  relation.

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-! ### The composable pairs of the relation -/

/-- The scheme `R ×_U R` of composable pairs of the relation of an étale presentation. -/
def presentationDouble (P : Presentation B S hS X.obj X.property) : BigFppfOver B S hS :=
  pullback P.source P.target

/-- The first projection `R ×_U R ⟶ R`. -/
def presentationDoubleFst (P : Presentation B S hS X.obj X.property) :
    presentationDouble P ⟶ P.R := pullback.fst P.source P.target

/-- The second projection `R ×_U R ⟶ R`. -/
def presentationDoubleSnd (P : Presentation B S hS X.obj X.property) :
    presentationDouble P ⟶ P.R := pullback.snd P.source P.target

/-- The composable pairs are the fibre product of the source and the target of the relation. -/
theorem isPullback_presentationDouble (P : Presentation B S hS X.obj X.property) :
    IsPullback (presentationDoubleFst P) (presentationDoubleSnd P) P.source P.target :=
  IsPullback.of_hasPullback _ _

/-- The source of the first member of a composable pair is the target of the second. -/
theorem presentationDoubleFst_comp_source (P : Presentation B S hS X.obj X.property) :
    presentationDoubleFst P ≫ P.source = presentationDoubleSnd P ≫ P.target :=
  (isPullback_presentationDouble P).w

/-- The square of composable pairs is cartesian on the underlying schemes. -/
theorem isPullback_toScheme_map_presentationDouble
    (P : Presentation B S hS X.obj X.property) :
    IsPullback ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P))
      ((BigFppfOver.toScheme B S hS).map (presentationDoubleSnd P))
      ((BigFppfOver.toScheme B S hS).map P.source)
      ((BigFppfOver.toScheme B S hS).map P.target) :=
  (isPullback_presentationDouble P).map (BigFppfOver.toScheme B S hS)

/-- The first projection `R ×_U R ⟶ R` is étale. -/
theorem etale_toScheme_map_presentationDoubleFst
    (P : Presentation B S hS X.obj X.property) :
    Etale ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P)) :=
  MorphismProperty.of_isPullback (P := @Etale)
    (isPullback_toScheme_map_presentationDouble P).flip
    (etale_toScheme_map_presentation_target P)

/-- The second projection `R ×_U R ⟶ R` is étale. -/
theorem etale_toScheme_map_presentationDoubleSnd
    (P : Presentation B S hS X.obj X.property) :
    Etale ((BigFppfOver.toScheme B S hS).map (presentationDoubleSnd P)) :=
  MorphismProperty.of_isPullback (P := @Etale)
    (isPullback_toScheme_map_presentationDouble P)
    (etale_toScheme_map_presentation_source P)

/-- The first projection `R ×_U R ⟶ R` is flat. -/
instance flat_toScheme_map_presentationDoubleFst
    (P : Presentation B S hS X.obj X.property) :
    AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P)) :=
  have := etale_toScheme_map_presentationDoubleFst P
  inferInstance

/-- The second projection `R ×_U R ⟶ R` is flat. -/
instance flat_toScheme_map_presentationDoubleSnd
    (P : Presentation B S hS X.obj X.property) :
    AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map (presentationDoubleSnd P)) :=
  have := etale_toScheme_map_presentationDoubleSnd P
  inferInstance

/-! ### The composition -/

/-- The target of the first and the source of the second member of a composable pair agree in
`X`. -/
theorem yoneda_map_presentationDouble_comp_toSpace
    (P : Presentation B S hS X.obj X.property) :
    yoneda.map (presentationDoubleFst P ≫ P.target) ≫ P.toSpace =
      yoneda.map (presentationDoubleSnd P ≫ P.source) ≫ P.toSpace := by
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    Category.assoc, P.isPullback.w, ← Category.assoc, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    presentationDoubleFst_comp_source, CategoryTheory.Functor.map_comp, Category.assoc,
    P.isPullback.w, CategoryTheory.Functor.map_comp, Category.assoc]

/-- The composition `R ×_U R ⟶ R` of the relation. -/
def presentationComp (P : Presentation B S hS X.obj X.property) :
    presentationDouble P ⟶ P.R :=
  yoneda.preimage (P.isPullback.lift (yoneda.map (presentationDoubleFst P ≫ P.target))
    (yoneda.map (presentationDoubleSnd P ≫ P.source))
    (yoneda_map_presentationDouble_comp_toSpace P))

/-- The target of a composite is the target of the first member. -/
theorem presentationComp_comp_target (P : Presentation B S hS X.obj X.property) :
    presentationComp P ≫ P.target = presentationDoubleFst P ≫ P.target := by
  refine yoneda.map_injective ?_
  rw [CategoryTheory.Functor.map_comp, presentationComp, yoneda.map_preimage,
    P.isPullback.lift_fst]

/-- The source of a composite is the source of the second member. -/
theorem presentationComp_comp_source (P : Presentation B S hS X.obj X.property) :
    presentationComp P ≫ P.source = presentationDoubleSnd P ≫ P.source := by
  refine yoneda.map_injective ?_
  rw [CategoryTheory.Functor.map_comp, presentationComp, yoneda.map_preimage,
    P.isPullback.lift_snd]

/-- The structure morphism `R ×_U R ⟶ U` is étale. -/
theorem etale_toScheme_map_presentationDoubleRho
    (P : Presentation B S hS X.obj X.property) :
    Etale ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P ≫ P.source)) := by
  have := etale_toScheme_map_presentationDoubleFst P
  have := etale_toScheme_map_presentation_source P
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

/-- The structure morphism `R ×_U R ⟶ U` is flat. -/
instance flat_toScheme_map_presentationDoubleRho
    (P : Presentation B S hS X.obj X.property) :
    AlgebraicGeometry.Flat
      ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P ≫ P.source)) :=
  have := etale_toScheme_map_presentationDoubleRho P
  inferInstance

/-- The composition `R ×_U R ⟶ R` is étale. -/
theorem etale_toScheme_map_presentationComp (P : Presentation B S hS X.obj X.property) :
    Etale ((BigFppfOver.toScheme B S hS).map (presentationComp P)) := by
  have := etale_toScheme_map_presentationDoubleFst P
  have := etale_toScheme_map_presentation_target P
  have : Etale ((BigFppfOver.toScheme B S hS).map (presentationComp P) ≫
      (BigFppfOver.toScheme B S hS).map P.target) := by
    rw [← CategoryTheory.Functor.map_comp, presentationComp_comp_target,
      CategoryTheory.Functor.map_comp]
    infer_instance
  exact Etale.of_comp _ ((BigFppfOver.toScheme B S hS).map P.target)

/-- The composition `R ×_U R ⟶ R` is flat. -/
instance flat_toScheme_map_presentationComp (P : Presentation B S hS X.obj X.property) :
    AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map (presentationComp P)) :=
  have := etale_toScheme_map_presentationComp P
  inferInstance

/-! ### The composable pairs as an étale chart -/

/-- The scheme `R ×_U R` as an étale chart of `X`. -/
def presentationDoubleChart (P : Presentation B S hS X.obj X.property) :
    SmallEtale B S hS X.obj :=
  ⟨CostructuredArrow.mk (yoneda.map (presentationDoubleFst P ≫ P.source) ≫ P.toSpace),
    etale_comp_of_scheme B S hS (presentationDoubleFst P ≫ P.source) P.toSpace
      (etale_toScheme_map_presentationDoubleRho P) P.etale⟩

/-- The first projection as a morphism of étale charts. -/
def presentationDoubleFstHom (P : Presentation B S hS X.obj X.property) :
    presentationDoubleChart P ⟶ presentationRelationChart P :=
  ObjectProperty.homMk (CostructuredArrow.homMk (presentationDoubleFst P) (by
    change yoneda.map (presentationDoubleFst P) ≫ yoneda.map P.source ≫ P.toSpace =
      yoneda.map (presentationDoubleFst P ≫ P.source) ≫ P.toSpace
    rw [CategoryTheory.Functor.map_comp, Category.assoc]))

/-- The second projection as a morphism of étale charts. -/
def presentationDoubleSndHom (P : Presentation B S hS X.obj X.property) :
    presentationDoubleChart P ⟶ presentationRelationChart P :=
  ObjectProperty.homMk (CostructuredArrow.homMk (presentationDoubleSnd P) (by
    change yoneda.map (presentationDoubleSnd P) ≫ yoneda.map P.source ≫ P.toSpace =
      yoneda.map (presentationDoubleFst P ≫ P.source) ≫ P.toSpace
    rw [presentationDoubleFst_comp_source, CategoryTheory.Functor.map_comp, Category.assoc,
      P.isPullback.w]))

/-- The composition as a morphism of étale charts. -/
def presentationCompHom (P : Presentation B S hS X.obj X.property) :
    presentationDoubleChart P ⟶ presentationRelationChart P :=
  ObjectProperty.homMk (CostructuredArrow.homMk (presentationComp P) (by
    change yoneda.map (presentationComp P) ≫ yoneda.map P.source ≫ P.toSpace =
      yoneda.map (presentationDoubleFst P ≫ P.source) ≫ P.toSpace
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, presentationComp_comp_source,
      presentationDoubleFst_comp_source, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, P.isPullback.w]))

variable (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
  (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
  (P : Presentation B S hS X.obj X.property)

/-- The sheaf of ideals `𝓘|_(R ×_U R)`. -/
abbrev reesDoubleIdeal :
    ((BigFppfOver.toScheme B S hS).obj (presentationDouble P)).IdealSheafData :=
  idealSheafDataOfChart B S hS X N hN (presentationDoubleChart P)

/-- The Rees algebra of `𝓘|_(R ×_U R)`, as a relative `Proj` situation. -/
abbrev reesDoubleSituation : DCAG.RelativeProj.Situation.{u} :=
  DCAG.Blowup.reesSituation (reesDoubleIdeal N hN P)

/-- The inverse image of `𝓘|_R` along the first projection is `𝓘|_(R ×_U R)`. -/
theorem comap_reesRelationIdeal_doubleFst :
    (reesRelationIdeal N hN P).comap
        ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P))
      = reesDoubleIdeal N hN P :=
  comap_idealSheafDataOfChart B S hS X N hN (presentationDoubleFstHom P)

/-- The inverse image of `𝓘|_R` along the second projection is `𝓘|_(R ×_U R)`. -/
theorem comap_reesRelationIdeal_doubleSnd :
    (reesRelationIdeal N hN P).comap
        ((BigFppfOver.toScheme B S hS).map (presentationDoubleSnd P))
      = reesDoubleIdeal N hN P :=
  comap_idealSheafDataOfChart B S hS X N hN (presentationDoubleSndHom P)

/-- The inverse image of `𝓘|_R` along the composition is `𝓘|_(R ×_U R)`. -/
theorem comap_reesRelationIdeal_comp :
    (reesRelationIdeal N hN P).comap ((BigFppfOver.toScheme B S hS).map (presentationComp P))
      = reesDoubleIdeal N hN P :=
  comap_idealSheafDataOfChart B S hS X N hN (presentationCompHom P)

/-- The inverse image of `𝓘|_U` along `R ×_U R ⟶ U` is `𝓘|_(R ×_U R)`. -/
theorem comap_reesChartIdeal_doubleRho :
    (reesChartIdeal N hN P).comap
        ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P ≫ P.source))
      = reesDoubleIdeal N hN P := by
  rw [CategoryTheory.Functor.map_comp, Scheme.IdealSheafData.comap_comp,
    comap_reesChartIdeal_source N hN P, comap_reesRelationIdeal_doubleFst N hN P]

/-- The inverse image of `𝓘|_U` along the first projection followed by the target is
`𝓘|_(R ×_U R)`. -/
theorem comap_reesChartIdeal_doubleFstTarget :
    (reesChartIdeal N hN P).comap
        ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P) ≫
          (BigFppfOver.toScheme B S hS).map P.target)
      = reesDoubleIdeal N hN P := by
  rw [Scheme.IdealSheafData.comap_comp, comap_reesChartIdeal_target N hN P,
    comap_reesRelationIdeal_doubleFst N hN P]

/-- The inverse image of `𝓘|_U` along the second projection followed by the source is
`𝓘|_(R ×_U R)`. -/
theorem comap_reesChartIdeal_doubleSndSource :
    (reesChartIdeal N hN P).comap
        ((BigFppfOver.toScheme B S hS).map (presentationDoubleSnd P) ≫
          (BigFppfOver.toScheme B S hS).map P.source)
      = reesDoubleIdeal N hN P := by
  rw [Scheme.IdealSheafData.comap_comp, comap_reesChartIdeal_source N hN P,
    comap_reesRelationIdeal_doubleSnd N hN P]

/-! ### The relative `Proj` over the composable pairs -/

variable (hcU : B.Contains (reesChartSituation N hN P).relativeProj)
  (hcR : B.Contains (reesRelationSituation N hN P).relativeProj)
  (hcRR : B.Contains (reesDoubleSituation N hN P).relativeProj)

/-- The relative `Proj` of the Rees algebra of `𝓘|_(R ×_U R)`, as an object of the site. -/
def reesProjDouble : BigFppfOver B S hS :=
  siteObject B S hS hcRR
    ((reesDoubleSituation N hN P).relativeProjToBase ≫
      B.inclusion.map (presentationDouble P).hom)

/-- The structure morphism of the relative `Proj` over `R ×_U R`. -/
def reesProjDoubleHom : reesProjDouble N hN P hcRR ⟶ presentationDouble P :=
  Over.homMk (ObjectProperty.homMk (reesDoubleSituation N hN P).relativeProjToBase)
    (ObjectProperty.hom_ext _ rfl)

/-- The morphism to `P_R` over the first projection `R ×_U R ⟶ R`. -/
def reesProjDoubleFst : reesProjDouble N hN P hcRR ⟶ reesProjRelation N hN P hcR :=
  BigFppfOver.homMk B S hS hcR
    ((reesRelationSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.R.hom)
    (DCAG.Blowup.reesSituationBaseChange
      ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P))
      (reesRelationIdeal N hN P) (comap_reesRelationIdeal_doubleFst N hN P))
    (reesSituationBaseChange_comp_str (reesRelationIdeal N hN P) (presentationDoubleFst P)
      (comap_reesRelationIdeal_doubleFst N hN P))

/-- The morphism to `P_R` over the second projection `R ×_U R ⟶ R`. -/
def reesProjDoubleSnd : reesProjDouble N hN P hcRR ⟶ reesProjRelation N hN P hcR :=
  BigFppfOver.homMk B S hS hcR
    ((reesRelationSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.R.hom)
    (DCAG.Blowup.reesSituationBaseChange
      ((BigFppfOver.toScheme B S hS).map (presentationDoubleSnd P))
      (reesRelationIdeal N hN P) (comap_reesRelationIdeal_doubleSnd N hN P))
    (reesSituationBaseChange_comp_str (reesRelationIdeal N hN P) (presentationDoubleSnd P)
      (comap_reesRelationIdeal_doubleSnd N hN P))

/-- The morphism to `P_R` over the composition `R ×_U R ⟶ R`. -/
def reesProjDoubleComp : reesProjDouble N hN P hcRR ⟶ reesProjRelation N hN P hcR :=
  BigFppfOver.homMk B S hS hcR
    ((reesRelationSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.R.hom)
    (DCAG.Blowup.reesSituationBaseChange
      ((BigFppfOver.toScheme B S hS).map (presentationComp P))
      (reesRelationIdeal N hN P) (comap_reesRelationIdeal_comp N hN P))
    (reesSituationBaseChange_comp_str (reesRelationIdeal N hN P) (presentationComp P)
      (comap_reesRelationIdeal_comp N hN P))

/-- The morphism to `P_U` over the structure morphism `R ×_U R ⟶ U`. -/
def reesProjDoubleRho : reesProjDouble N hN P hcRR ⟶ reesProjChart N hN P hcU :=
  BigFppfOver.homMk B S hS hcU
    ((reesChartSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.U.hom)
    (DCAG.Blowup.reesSituationBaseChange
      ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P ≫ P.source))
      (reesChartIdeal N hN P) (comap_reesChartIdeal_doubleRho N hN P))
    (reesSituationBaseChange_comp_str (reesChartIdeal N hN P)
      (presentationDoubleFst P ≫ P.source) (comap_reesChartIdeal_doubleRho N hN P))

/-- The relative `Proj` over `R ×_U R` is the base change of `P_U` along `R ×_U R ⟶ U`. -/
theorem isPullback_reesProjDoubleRho :
    IsPullback (reesProjDoubleRho N hN P hcU hcRR) (reesProjDoubleHom N hN P hcRR)
      (reesProjChartHom N hN P hcU) (presentationDoubleFst P ≫ P.source) :=
  IsPullback.of_map_of_faithful (BigFppfOver.toScheme B S hS)
    (@DCAG.Blowup.isPullback_reesSituationBaseChange _ _
      ((BigFppfOver.toScheme B S hS).map (presentationDoubleFst P ≫ P.source)) _
      (reesChartIdeal N hN P) _ (comap_reesChartIdeal_doubleRho N hN P))

/-- The morphism to `P_R` over the first projection commutes with the structure morphisms. -/
theorem reesProjDoubleFst_comp_reesProjRelationHom :
    reesProjDoubleFst N hN P hcR hcRR ≫ reesProjRelationHom N hN P hcR =
      reesProjDoubleHom N hN P hcRR ≫ presentationDoubleFst P := by
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact DCAG.Blowup.reesSituationBaseChange_comp_relativeProjToBase _ _
    (comap_reesRelationIdeal_doubleFst N hN P)

/-- The morphism to `P_R` over the second projection commutes with the structure morphisms. -/
theorem reesProjDoubleSnd_comp_reesProjRelationHom :
    reesProjDoubleSnd N hN P hcR hcRR ≫ reesProjRelationHom N hN P hcR =
      reesProjDoubleHom N hN P hcRR ≫ presentationDoubleSnd P := by
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact DCAG.Blowup.reesSituationBaseChange_comp_relativeProjToBase _ _
    (comap_reesRelationIdeal_doubleSnd N hN P)

/-! ### Composites with the projections to `P_U` -/

/-- The morphism over the first projection followed by the source is the morphism to `P_U`. -/
theorem reesProjDoubleFst_comp_reesProjSource :
    reesProjDoubleFst N hN P hcR hcRR ≫ reesProjSource N hN P hcU hcR =
      reesProjDoubleRho N hN P hcU hcRR := by
  have := flat_toScheme_map_presentation_source P
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp]
  exact DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _
    (CategoryTheory.Functor.map_comp _ _ _).symm _
    (comap_reesChartIdeal_source N hN P) (comap_reesRelationIdeal_doubleFst N hN P)
    (comap_reesChartIdeal_doubleRho N hN P)

/-- The morphism over the second projection followed by the target is the morphism to `P_U`. -/
theorem reesProjDoubleSnd_comp_reesProjTarget :
    reesProjDoubleSnd N hN P hcR hcRR ≫ reesProjTarget N hN P hcU hcR =
      reesProjDoubleRho N hN P hcU hcRR := by
  have := flat_toScheme_map_presentation_target P
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp]
  exact DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _
    (by rw [← CategoryTheory.Functor.map_comp, presentationDoubleFst_comp_source]) _
    (comap_reesChartIdeal_target N hN P) (comap_reesRelationIdeal_doubleSnd N hN P)
    (comap_reesChartIdeal_doubleRho N hN P)

/-- The morphisms over the composition and over the first projection have the same target. -/
theorem reesProjDoubleComp_comp_reesProjTarget :
    reesProjDoubleComp N hN P hcR hcRR ≫ reesProjTarget N hN P hcU hcR =
      reesProjDoubleFst N hN P hcR hcRR ≫ reesProjTarget N hN P hcU hcR := by
  have := flat_toScheme_map_presentation_target P
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact (DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _
      (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        presentationComp_comp_target]) _
      (comap_reesChartIdeal_target N hN P) (comap_reesRelationIdeal_comp N hN P)
      (comap_reesChartIdeal_doubleFstTarget N hN P)).trans
    (DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _ rfl _ (comap_reesChartIdeal_target N hN P)
      (comap_reesRelationIdeal_doubleFst N hN P)
      (comap_reesChartIdeal_doubleFstTarget N hN P)).symm

/-- The morphisms over the composition and over the second projection have the same source. -/
theorem reesProjDoubleComp_comp_reesProjSource :
    reesProjDoubleComp N hN P hcR hcRR ≫ reesProjSource N hN P hcU hcR =
      reesProjDoubleSnd N hN P hcR hcRR ≫ reesProjSource N hN P hcU hcR := by
  have := flat_toScheme_map_presentation_source P
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact (DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _
      (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        presentationComp_comp_source]) _
      (comap_reesChartIdeal_source N hN P) (comap_reesRelationIdeal_comp N hN P)
      (comap_reesChartIdeal_doubleSndSource N hN P)).trans
    (DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _ rfl _ (comap_reesChartIdeal_source N hN P)
      (comap_reesRelationIdeal_doubleSnd N hN P)
      (comap_reesChartIdeal_doubleSndSource N hN P)).symm

/-! ### Transitivity -/

/-- The morphism from the composable pairs of `P_R ⇉ P_U` to those of `R ⇉ U`. -/
def reesProjTransitivityBase :
    (reesProjTransitivityCone N hN P hcU hcR).pt ⟶
      (Over.post B.inclusion).obj (presentationDouble P) :=
  (RelativeProjGlueingData.isPullback_post (isPullback_presentationDouble P)).lift
    ((reesProjTransitivityCone N hN P hcU hcR).fst ≫
      (Over.post B.inclusion).map (reesProjRelationHom N hN P hcR))
    ((reesProjTransitivityCone N hN P hcU hcR).snd ≫
      (Over.post B.inclusion).map (reesProjRelationHom N hN P hcR))
    (DCAG.Descent.transBase_condition (isPullback_post_reesProjTarget N hN P hcU hcR)
      (isPullback_post_reesProjSource N hN P hcU hcR)
      (reesProjTransitivityCone N hN P hcU hcR))

/-- The image in `R` of the first member of a composable pair of `P_R ⇉ P_U`. -/
theorem reesProjTransitivityBase_comp_fst :
    reesProjTransitivityBase N hN P hcU hcR ≫
        (Over.post B.inclusion).map (presentationDoubleFst P) =
      (reesProjTransitivityCone N hN P hcU hcR).fst ≫
        (Over.post B.inclusion).map (reesProjRelationHom N hN P hcR) :=
  (RelativeProjGlueingData.isPullback_post (isPullback_presentationDouble P)).lift_fst _ _ _

/-- The image in `R` of the second member of a composable pair of `P_R ⇉ P_U`. -/
theorem reesProjTransitivityBase_comp_snd :
    reesProjTransitivityBase N hN P hcU hcR ≫
        (Over.post B.inclusion).map (presentationDoubleSnd P) =
      (reesProjTransitivityCone N hN P hcU hcR).snd ≫
        (Over.post B.inclusion).map (reesProjRelationHom N hN P hcR) :=
  (RelativeProjGlueingData.isPullback_post (isPullback_presentationDouble P)).lift_snd _ _ _

/-- The morphism from the composable pairs of `P_R ⇉ P_U` to the relative `Proj` over `R ×_U R`. -/
def reesProjTransitivityLift :
    (reesProjTransitivityCone N hN P hcU hcR).pt ⟶
      (Over.post B.inclusion).obj (reesProjDouble N hN P hcRR) :=
  (RelativeProjGlueingData.isPullback_post
      (isPullback_reesProjDoubleRho N hN P hcU hcRR)).lift
    ((reesProjTransitivityCone N hN P hcU hcR).fst ≫
      (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR))
    (reesProjTransitivityBase N hN P hcU hcR)
    (by
      rw [Category.assoc, (isPullback_post_reesProjSource N hN P hcU hcR).w, ← Category.assoc,
        ← reesProjTransitivityBase_comp_fst N hN P hcU hcR, Category.assoc,
        ← CategoryTheory.Functor.map_comp])

/-- The lift followed by the morphism to `P_U` is the source of the first member. -/
theorem reesProjTransitivityLift_comp_reesProjDoubleRho :
    reesProjTransitivityLift N hN P hcU hcR hcRR ≫
        (Over.post B.inclusion).map (reesProjDoubleRho N hN P hcU hcRR) =
      (reesProjTransitivityCone N hN P hcU hcR).fst ≫
        (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) :=
  (RelativeProjGlueingData.isPullback_post
    (isPullback_reesProjDoubleRho N hN P hcU hcRR)).lift_fst _ _ _

/-- The lift lies over the morphism to `R ×_U R`. -/
theorem reesProjTransitivityLift_comp_reesProjDoubleHom :
    reesProjTransitivityLift N hN P hcU hcR hcRR ≫
        (Over.post B.inclusion).map (reesProjDoubleHom N hN P hcRR) =
      reesProjTransitivityBase N hN P hcU hcR :=
  (RelativeProjGlueingData.isPullback_post
    (isPullback_reesProjDoubleRho N hN P hcU hcRR)).lift_snd _ _ _

/-- The lift followed by the morphism over the first projection is the first member of the pair. -/
theorem reesProjTransitivityLift_comp_reesProjDoubleFst :
    reesProjTransitivityLift N hN P hcU hcR hcRR ≫
        (Over.post B.inclusion).map (reesProjDoubleFst N hN P hcR hcRR) =
      (reesProjTransitivityCone N hN P hcU hcR).fst := by
  refine (isPullback_post_reesProjSource N hN P hcU hcR).hom_ext ?_ ?_
  · rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
      reesProjDoubleFst_comp_reesProjSource]
    exact reesProjTransitivityLift_comp_reesProjDoubleRho N hN P hcU hcR hcRR
  · rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
      reesProjDoubleFst_comp_reesProjRelationHom, CategoryTheory.Functor.map_comp,
      ← Category.assoc, reesProjTransitivityLift_comp_reesProjDoubleHom,
      reesProjTransitivityBase_comp_fst]

/-- The lift followed by the morphism over the second projection is the second member of the
pair. -/
theorem reesProjTransitivityLift_comp_reesProjDoubleSnd :
    reesProjTransitivityLift N hN P hcU hcR hcRR ≫
        (Over.post B.inclusion).map (reesProjDoubleSnd N hN P hcR hcRR) =
      (reesProjTransitivityCone N hN P hcU hcR).snd := by
  refine (isPullback_post_reesProjTarget N hN P hcU hcR).hom_ext ?_ ?_
  · rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
      reesProjDoubleSnd_comp_reesProjTarget]
    exact (reesProjTransitivityLift_comp_reesProjDoubleRho N hN P hcU hcR hcRR).trans
      (reesProjTransitivityCone N hN P hcU hcR).condition
  · rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
      reesProjDoubleSnd_comp_reesProjRelationHom, CategoryTheory.Functor.map_comp,
      ← Category.assoc, reesProjTransitivityLift_comp_reesProjDoubleHom,
      reesProjTransitivityBase_comp_snd]

/-- The composition of the relation `P_R ⇉ P_U`. -/
def reesProjTransitivityHom :
    (reesProjTransitivityCone N hN P hcU hcR).pt ⟶
      (Over.post B.inclusion).obj (reesProjRelation N hN P hcR) :=
  reesProjTransitivityLift N hN P hcU hcR hcRR ≫
    (Over.post B.inclusion).map (reesProjDoubleComp N hN P hcR hcRR)

/-- The target of a composite in `P_R` is the target of the first member. -/
theorem reesProjTransitivityHom_comp_reesProjTarget :
    reesProjTransitivityHom N hN P hcU hcR hcRR ≫
        (Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR) =
      (reesProjTransitivityCone N hN P hcU hcR).fst ≫
        (Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR) := by
  rw [reesProjTransitivityHom, Category.assoc, ← CategoryTheory.Functor.map_comp,
    reesProjDoubleComp_comp_reesProjTarget, CategoryTheory.Functor.map_comp, ← Category.assoc,
    reesProjTransitivityLift_comp_reesProjDoubleFst]

/-- The source of a composite in `P_R` is the source of the second member. -/
theorem reesProjTransitivityHom_comp_reesProjSource :
    reesProjTransitivityHom N hN P hcU hcR hcRR ≫
        (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) =
      (reesProjTransitivityCone N hN P hcU hcR).snd ≫
        (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) := by
  rw [reesProjTransitivityHom, Category.assoc, ← CategoryTheory.Functor.map_comp,
    reesProjDoubleComp_comp_reesProjSource, CategoryTheory.Functor.map_comp, ← Category.assoc,
    reesProjTransitivityLift_comp_reesProjDoubleSnd]

include hcRR in
/-- The relation `P_R ⇉ P_U` is transitive. -/
theorem transitivity_post_reesProj
    (e : EquivalenceRelation ((Over.post B.inclusion).map P.target)
      ((Over.post B.inclusion).map P.source)) :
    DCAG.Descent.transHom e.toTransitiveRelation
        (isPullback_post_reesProjTarget N hN P hcU hcR)
        (isPullback_post_reesProjSource N hN P hcU hcR)
        (reesProjTransitivityCone N hN P hcU hcR) ≫
      (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) =
    (reesProjTransitivityCone N hN P hcU hcR).snd ≫
      (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) := by
  rw [← DCAG.Descent.eq_transHom e.toTransitiveRelation
    (isPullback_post_reesProjTarget N hN P hcU hcR)
    (isPullback_post_reesProjSource N hN P hcU hcR)
    (reesProjTransitivityCone N hN P hcU hcR)
    (reesProjTransitivityHom_comp_reesProjTarget N hN P hcU hcR hcRR)
    (reesProjTransitivityHom_comp_reesProjSource N hN P hcU hcR hcRR)]
  exact reesProjTransitivityHom_comp_reesProjSource N hN P hcU hcR hcRR

/-! ### The equivalence relation -/

include hcRR in
/-- The relation `P_R ⇉ P_U` between the relative `Proj` of the Rees algebras of `𝓘|_R` and `𝓘|_U`
is an equivalence relation. -/
theorem isEquivalenceRelation_post_reesProj :
    CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR)) :=
  isEquivalenceRelation_post_reesProj_of_normalisation N hN P hcU hcR
    (presentationEquivalenceRelation P)
    (reflexivity_post_reesProj N hN P hcU hcR (presentationEquivalenceRelation P))
    (symmetry_post_reesProj N hN P hcU hcR (presentationEquivalenceRelation P))
    (transitivity_post_reesProj N hN P hcU hcR hcRR (presentationEquivalenceRelation P))

end AlgebraicGeometry.Space

end

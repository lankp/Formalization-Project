/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSheafConditionOneElement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The sheaf condition for a covering by one chart

## Main definitions

* `CategoryTheory.Presheaf.isLimitForkOfSingletonCovering`: the sections of a sheaf over `X` are the
  equalizer of those over `Y` and `Y ×_X Y`, for a covering `Y ⟶ X`.
* `AlgebraicGeometry.Space.isLimitForkOfEtaleChartCovering`: the sections of a sheaf over `U` are
  the equalizer of those over the charts `V` and `V ×_U V`, for a covering `V ⟶ U`.

## Main results

* `AlgebraicGeometry.Space.exists_etaleChart_singleton_covering`: every algebraic space étale over
  `X` has a surjective étale morphism from a chart.
* `AlgebraicGeometry.Space.SpacesEtale.generate_singleton_mem_topology`: a one-element covering
  family generates a covering sieve.
* `AlgebraicGeometry.Space.exists_isPullback_yoneda_self_of_isEtale`: the fibre product of a scheme
  with itself over an algebraic space is a scheme, with étale projections if the morphism is étale.
* `AlgebraicGeometry.Space.exists_etaleChart_isPullback_self`: the fibre product of a chart with
  itself over an étale space over `X` is a chart.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Presheaf

universe w w' v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {A : Type w} [Category.{w'} A]

/-- The sections of a sheaf over `X` are the equalizer of those over `Y` and `Y ×_X Y`, for a
covering `Y ⟶ X`. -/
@[sga "4 II 6.2" "special case"]
noncomputable def isLimitForkOfSingletonCovering (P : Cᵒᵖ ⥤ A) (hP : IsSheaf J P)
    {W V U : C} {f : V ⟶ U} {p q : W ⟶ V} (hpb : IsPullback p q f f)
    (hf : Sieve.generate (Presieve.singleton f) ∈ J U)
    (w : P.map f.op ≫ P.map p.op = P.map f.op ≫ P.map q.op) :
    IsLimit (Fork.ofι (P.map f.op) w) := by
  apply coyonedaJointlyReflectsLimits
  intro E
  have hsheaf : Presieve.IsSheafFor (P ⋙ coyoneda.obj E) (Presieve.singleton f) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact hP E.unop _ hf
  rw [Equalizer.Presieve.isSheafFor_singleton_iff
    (PullbackCone.mk p q hpb.w) hpb.isLimit] at hsheaf
  exact (isLimitMapConeForkEquiv (coyoneda.obj E) w).symm hsheaf.some

end CategoryTheory.Presheaf

namespace AlgebraicGeometry.Space

universe w w' u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The one-element covering by a scheme chart -/

/-- Every algebraic space étale over `X` has a surjective étale morphism from a chart. -/
@[stacks 03H7 "the one-element covering by a scheme"]
theorem exists_etaleChart_singleton_covering (U : SpacesEtale B S hS X) :
    ∃ (V : SmallEtale B S hS X.1) (f : (comparisonFunctor B S hS X).obj V ⟶ U),
      IsEtale B S hS ((SpacesEtale.toSpaces B S hS X).map f).hom ∧
      IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map f).hom ∧
      SpacesEtale.IsCovering B S hS X ⟨U, PreZeroHypercover.singleton.{u + 1} f⟩ := by
  set Usp := (SpacesEtale.toSpaces B S hS X).obj U
  obtain ⟨T, a, hasurj, haetale⟩ := Usp.property.exists_atlas
  have haEtale : IsEtale B S hS a := isEtale_of_presheaf_etale B S hS haetale
  have hbEtale : IsEtale B S hS (a ≫ (((SpacesEtale.inclusion B S hS X).obj U).hom.hom)) :=
    isEtale_comp B S hS haEtale U.property
  have hsurj : IsSurjective B S hS a :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS Usp.1 Usp.property T a).mp hasurj
  refine ⟨⟨CostructuredArrow.mk (a ≫ (((SpacesEtale.inclusion B S hS X).obj U).hom.hom)),
      presheaf_etale_of_isEtale B S hS hbEtale⟩,
    ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk a) rfl), haEtale, hsurj,
    fun x ↦ ⟨default, (hsurj x).choose, (hsurj x).choose_spec⟩⟩

/-- A one-element covering family of the étale site of spaces generates a covering sieve. -/
theorem SpacesEtale.generate_singleton_mem_topology {X : AlgebraicSpaces B S hS}
    {W Z : SpacesEtale B S hS X} (g : Z ⟶ W)
    (hg : SpacesEtale.IsCovering B S hS X ⟨W, PreZeroHypercover.singleton.{u + 1} g⟩) :
    Sieve.generate (Presieve.singleton g) ∈ SpacesEtale.topology B S hS X W := by
  rw [show Presieve.singleton g = (PreZeroHypercover.singleton.{u + 1} g).presieve₀ from
    (PreZeroHypercover.presieve₀_singleton g).symm]
  exact Precoverage.generate_mem_toGrothendieck ⟨_, rfl, hg⟩

/-! ### The fibre product of a scheme chart with itself -/

/-- The fibre product of a scheme with itself over an algebraic space is a scheme, with étale
projections if the morphism is étale. -/
theorem exists_isPullback_yoneda_self_of_isEtale (V' : BigFppfOver B S hS)
    (Y : AlgebraicSpaces B S hS) (u : yoneda.obj V' ⟶ Y.1) (hu : IsEtale B S hS u) :
    ∃ (W' : BigFppfOver B S hS) (p' q' : W' ⟶ V'),
      IsPullback (yoneda.map p') (yoneda.map q') u u ∧ IsEtale B S hS (yoneda.map p') := by
  have huPre : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf u :=
    presheaf_etale_of_isEtale B S hS hu
  have hrep : yoneda.relativelyRepresentable u := Y.property.diagonal_representable.of_diag u
  have hpb : IsPullback (yoneda.map (hrep.fst' u)) (yoneda.map (hrep.snd u)) u u :=
    hrep.isPullback' u
  refine ⟨hrep.pullback u, hrep.fst' u, hrep.snd u, hpb, isEtale_of_presheaf_etale B S hS ?_⟩
  exact (MorphismProperty.relative_isStableUnderBaseChange (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS))).of_isPullback hpb.flip huPre

/-- The fibre product of a chart with itself over an étale space over `X` is a chart. -/
@[stacks 03H7 "the fibre product is a scheme"]
theorem exists_etaleChart_isPullback_self (U : SpacesEtale B S hS X)
    (V : SmallEtale B S hS X.1) (f : (comparisonFunctor B S hS X).obj V ⟶ U) :
    ∃ (W : SmallEtale B S hS X.1) (p q : W ⟶ V),
      IsPullback ((comparisonFunctor B S hS X).map p)
        ((comparisonFunctor B S hS X).map q) f f := by
  have hwf : ((SpacesEtale.toSpaces B S hS X).map f).hom ≫
      (((SpacesEtale.inclusion B S hS X).obj U).hom.hom) = V.1.hom :=
    congrArg (fun k ↦ k.hom) ((SpacesEtale.inclusion B S hS X).map f).w
  have huEtale : IsEtale B S hS (((SpacesEtale.toSpaces B S hS X).map f).hom) :=
    isEtale_of_isEtale_over B S hS
      ((SpacesEtale.toSpaces B S hS X).obj ((comparisonFunctor B S hS X).obj V)).property
      ((SpacesEtale.toSpaces B S hS X).obj U).property X.property _
      (((SpacesEtale.inclusion B S hS X).obj ((comparisonFunctor B S hS X).obj V)).hom.hom)
      (((SpacesEtale.inclusion B S hS X).obj U).hom.hom)
      ((comparisonFunctor B S hS X).obj V).property U.property hwf
  obtain ⟨W', p', q', hpb, hp'⟩ := exists_isPullback_yoneda_self_of_isEtale B S hS V.1.left
    ((SpacesEtale.toSpaces B S hS X).obj U) (((SpacesEtale.toSpaces B S hS X).map f).hom)
    huEtale
  have hWEtale : IsEtale B S hS (yoneda.map p' ≫ V.1.hom) :=
    isEtale_comp B S hS hp' (isEtale_of_presheaf_etale B S hS V.2)
  have hcomm : yoneda.map q' ≫ V.1.hom = yoneda.map p' ≫ V.1.hom := by
    let c := ((SpacesEtale.inclusion B S hS X).obj U).hom.hom
    exact (congrArg (fun k ↦ yoneda.map q' ≫ k) hwf).symm.trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (fun k ↦ k ≫ c) hpb.w.symm).trans
        (Category.assoc _ _ _))).trans (congrArg (fun k ↦ yoneda.map p' ≫ k) hwf))
  refine ⟨⟨CostructuredArrow.mk (yoneda.map p' ≫ V.1.hom),
      presheaf_etale_of_isEtale B S hS hWEtale⟩,
    ObjectProperty.homMk (CostructuredArrow.homMk p' rfl),
    ObjectProperty.homMk (CostructuredArrow.homMk q' hcomm), ?_⟩
  exact IsPullback.of_map_of_faithful
    (SpacesEtale.toSpaces B S hS X ⋙ ObjectProperty.ι _) hpb

/-! ### Restriction to the small étale site -/

variable {A : Type w} [Category.{w'} A]

/-! ### The equalizer diagram -/

/-- The sections of a sheaf over `U` are the equalizer of those over the charts `V` and `V ×_U V`,
for a covering `V ⟶ U`. -/
noncomputable def isLimitForkOfEtaleChartCovering (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A)
    (hP : Presheaf.IsSheaf (SpacesEtale.topology B S hS X) P)
    {U : SpacesEtale B S hS X} {V W : SmallEtale B S hS X.1} {p q : W ⟶ V}
    {f : (comparisonFunctor B S hS X).obj V ⟶ U}
    (hf : SpacesEtale.IsCovering B S hS X ⟨U, PreZeroHypercover.singleton.{u + 1} f⟩)
    (hpb : IsPullback ((comparisonFunctor B S hS X).map p)
      ((comparisonFunctor B S hS X).map q) f f)
    (w : P.map f.op ≫ ((comparisonFunctor B S hS X).op ⋙ P).map p.op =
      P.map f.op ≫ ((comparisonFunctor B S hS X).op ⋙ P).map q.op) :
    IsLimit (Fork.ofι (P.map f.op) w) :=
  Presheaf.isLimitForkOfSingletonCovering (SpacesEtale.topology B S hS X) P hP hpb
    (SpacesEtale.generate_singleton_mem_topology B S hS f hf) w

end AlgebraicGeometry.Space

end

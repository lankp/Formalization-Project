/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartFactorizationEnoughObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Affine charts of the source that lie over affine charts of the target

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The chart `V` of `Y'` is affine, and `V ⟶ Y' ⟶ Y` factors through an affine chart of `Y`. -/
def IsAffineChartFactorsThroughAffineChart {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) :
    ObjectProperty (SmallEtale B S hS Y'.obj) :=
  fun V ↦ IsAffineChart B S hS Y'.obj V ∧
    ∃ (W : SmallEtale B S hS Y.obj) (m : V.obj.left ⟶ W.obj.left),
      IsAffineChart B S hS Y.obj W ∧ yoneda.map m ≫ W.obj.hom = V.obj.hom ≫ g.hom

/-- For a morphism `α : P ⟶ U` of schemes, every point of `P` lies in an affine open subset that
maps to an affine open subset of `U`. -/
private theorem exists_isAffineOpen_le_preimage {P U : Scheme.{u}} (α : P ⟶ U) (x : P) :
    ∃ (A : U.Opens) (C : P.Opens), IsAffineOpen A ∧ IsAffineOpen C ∧ x ∈ C ∧ C ≤ α ⁻¹ᵁ A := by
  obtain ⟨A, hA, hAx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := U) (x := α.base x) (U := ⊤) trivial
  obtain ⟨C, hC, hCx, hCsub⟩ :=
    exists_isAffineOpen_mem_and_subset (X := P) (x := x) (U := α ⁻¹ᵁ A) hAx
  exact ⟨A, C, hA, hC, hCx, hCsub⟩

/-- A family of étale morphisms to a chart that is jointly surjective covers the chart. -/
theorem chartFamily_sieve₀_mem_topology_of_surjective {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : SmallEtale B S hS F} {I : Type u} (Ys : I → B.Schemes)
    (f : ∀ i, Ys i ⟶ (SmallEtale.toSchemes B S hS F).obj X)
    (hf : ∀ i, AlgebraicGeometry.Etale (B.inclusion.map (f i)))
    (hsurj : ∀ y : (B.inclusion.obj ((SmallEtale.toSchemes B S hS F).obj X) : Scheme.{u}),
      ∃ (i : I) (x : (B.inclusion.obj (Ys i) : Scheme.{u})), B.inclusion.map (f i) x = y) :
    (chartFamily B S hS F Ys f hf).sieve₀ ∈ SmallEtale.topology B S hS F X := by
  let Ul : PreZeroHypercover.{u + 1} (B.inclusion.obj ((SmallEtale.toSchemes B S hS F).obj X)) :=
    { I₀ := ULift.{u + 1, u} I
      X i := B.inclusion.obj (Ys i.down)
      f i := B.inclusion.map (f i.down) }
  have hUl : Ul.presieve₀ ∈ Scheme.etalePrecoverage
      (B.inclusion.obj ((SmallEtale.toSchemes B S hS F).obj X)) :=
    (Scheme.presieve₀_mem_precoverage_iff Ul).2 ⟨fun y ↦
      let ⟨i, x, hx⟩ := hsurj y
      ⟨ULift.up i, x, hx⟩, fun i ↦ hf i.down⟩
  obtain ⟨V, hV, hEq⟩ :=
    exists_etaleCovering_tautologicallyEquivalent B ((SmallEtale.toSchemes B S hS F).obj X)
      Ul hUl (fun i ↦ (Ys i.down).property)
  have hetaleV : ∀ i, AlgebraicGeometry.Etale (B.inclusion.map (V.f i)) := fun i ↦
    ((Scheme.presieve₀_mem_precoverage_iff (V.map B.inclusion)).mp hV.2).2 i
  let Ev := chartFamily B S hS F (fun i ↦ V.X i) (fun i ↦ V.f i) hetaleV
  have hgenEv : Ev.sieve₀ ∈ SmallEtale.topology B S hS F X := .of X Ev.presieve₀ ⟨Ev, rfl, hV⟩
  obtain ⟨β, hβ⟩ := hEq.2
  refine (SmallEtale.topology B S hS F).superset_covering ?_ hgenEv
  rw [show Ev.sieve₀ = Sieve.generate Ev.presieve₀ from rfl, Sieve.generate_le_iff]
  rintro Z p ⟨i⟩
  obtain ⟨e, he⟩ := hβ i
  let k : V.X i ⟶ Ys (β i).down := B.inclusion.preimage e.hom
  have hke : k ≫ f (β i).down = V.f i := by
    apply B.inclusion.map_injective
    rw [B.inclusion.map_comp, show B.inclusion.map k = e.hom from B.inclusion.map_preimage _]
    exact he
  obtain ⟨φ, hφ⟩ := chartFamily_factor B S hS F (fun i ↦ V.X i) (fun i ↦ V.f i) hetaleV
    Ys f hf i (β i).down k hke
  exact ⟨_, φ, _, ⟨(β i).down⟩, hφ⟩

/-- An open subscheme of an object of the site, as an object of the site. -/
private def openSubobject (U : BigFppfOver B S hS)
    (A : ((BigFppfOver.toScheme B S hS).obj U).Opens) :
    BigFppfOver B S hS :=
  Over.mk (ObjectProperty.homMk (A.ι ≫ B.inclusion.map U.hom) :
    B.obj (Scheme.size_lt_of_isOpenImmersion A.ι U.left.property) ⟶ B.obj hS)

/-- The inclusion of an open subscheme. -/
private def openSubobjectι (U : BigFppfOver B S hS)
    (A : ((BigFppfOver.toScheme B S hS).obj U).Opens) :
    openSubobject B S hS U A ⟶ U :=
  Over.homMk (ObjectProperty.homMk A.ι) rfl

/-- The inclusion of an open subscheme is étale. -/
private theorem presheaf_etale_openSubobjectι (U : BigFppfOver B S hS)
    (A : ((BigFppfOver.toScheme B S hS).obj U).Opens) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (openSubobjectι B S hS U A)) :=
  (presheaf_yoneda_map_etale_iff B S hS _).2 (inferInstanceAs (Etale A.ι))

/-- A morphism whose image lies in an open subscheme factors through it. -/
private theorem exists_comp_openSubobjectι_eq {D U : BigFppfOver B S hS} (a : D ⟶ U)
    (A : ((BigFppfOver.toScheme B S hS).obj U).Opens)
    (h : Set.range ((BigFppfOver.toScheme B S hS).map a) ⊆ A) :
    ∃ m : D ⟶ openSubobject B S hS U A, m ≫ openSubobjectι B S hS U A = a := by
  have hr : Set.range ((BigFppfOver.toScheme B S hS).map a) ⊆ Set.range A.ι := by
    rwa [Scheme.Opens.range_ι]
  let l := IsOpenImmersion.lift A.ι ((BigFppfOver.toScheme B S hS).map a) hr
  have hfac := IsOpenImmersion.lift_fac A.ι ((BigFppfOver.toScheme B S hS).map a) hr
  obtain ⟨m, hm⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS (X := D)
    (Y := openSubobject B S hS U A) l
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B.inclusion.map U.hom) hfac).trans
      (congrArg B.inclusion.map (Over.w a))))
  refine ⟨m, (BigFppfOver.toScheme B S hS).map_injective ?_⟩
  rw [Functor.map_comp, hm]
  exact hfac

/-- An affine chart `D` of `Y'` whose map to `Y` factors through an affine open of an étale chart
`U` of `Y` maps to an affine chart of `Y`. -/
private theorem isAffineChartFactorsThroughAffineChart_of_range_subset
    {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) {U : BigFppfOver B S hS} (f : yoneda.obj U ⟶ Y.obj)
    (hf : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) (D : SmallEtale B S hS Y'.obj)
    (hD : IsAffine ((SmallEtale.toOver B S hS Y'.obj ⋙ BigFppfOver.toScheme B S hS).obj D))
    (a : D.obj.left ⟶ U) (ha : yoneda.map a ≫ f = D.obj.hom ≫ g.hom)
    (A : ((BigFppfOver.toScheme B S hS).obj U).Opens) (hA : IsAffineOpen A)
    (h : Set.range ((BigFppfOver.toScheme B S hS).map a) ⊆ A) :
    IsAffineChartFactorsThroughAffineChart B S hS g D := by
  have : MorphismProperty.IsStableUnderComposition
      ((MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf) :=
    (isMultiplicative_presheaf_etale B S hS).toIsStableUnderComposition
  obtain ⟨m, hm⟩ := exists_comp_openSubobjectι_eq B S hS a A h
  refine ⟨hD, ⟨CostructuredArrow.mk (yoneda.map (openSubobjectι B S hS U A) ≫ f),
    MorphismProperty.comp_mem _ _ _ (presheaf_etale_openSubobjectι B S hS U A) hf⟩, m, hA, ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) ((yoneda.map_comp _ _).symm.trans
    (congrArg yoneda.map hm))).trans ha)

/-- A morphism from a scheme to an algebraic space lifts to an étale chart of the space after an
étale surjective morphism. -/
private theorem exists_etale_surjective_lift {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) {T : BigFppfOver B S hS} (g₀ : yoneda.obj T ⟶ Y) :
    ∃ (U P : BigFppfOver B S hS) (f : yoneda.obj U ⟶ Y) (a : P ⟶ U) (b : P ⟶ T),
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f ∧
      yoneda.map a ≫ f = yoneda.map b ≫ g₀ ∧ Surjective ((BigFppfOver.toScheme B S hS).map b) ∧
      Etale ((BigFppfOver.toScheme B S hS).map b) := by
  obtain ⟨U, f, hfS, hfE⟩ := hY.exists_atlas
  exact ⟨U, hfE.rep.pullback g₀, f, hfE.rep.fst' g₀, hfE.rep.snd g₀, hfE,
    (hfE.rep.isPullback' g₀).w,
    hfS.property g₀ (hfE.rep.fst g₀) (hfE.rep.snd g₀) (hfE.rep.isPullback g₀),
    hfE.property g₀ (hfE.rep.fst g₀) (hfE.rep.snd g₀) (hfE.rep.isPullback g₀)⟩

/-- For a morphism `Y' ⟶ Y`, every chart of `Y'` is covered by affine charts that map to affine
charts of `Y`. -/
theorem hasEnoughObjects_isAffineChartFactorsThroughAffineChart {Y' Y : AlgebraicSpaces B S hS}
    (g : Y' ⟶ Y) :
    (SmallEtale.topology B S hS Y'.obj).HasEnoughObjects
      (IsAffineChartFactorsThroughAffineChart B S hS g) := by
  classical
  intro X
  let g₀ : yoneda.obj X.obj.left ⟶ Y.obj := X.obj.hom ≫ g.hom
  obtain ⟨U, P, f, a, b, hf, hsq, hbs, hbe⟩ := exists_etale_surjective_lift B S hS Y.property g₀
  choose A C hA hC hCx hCle using
    exists_isAffineOpen_le_preimage ((BigFppfOver.toScheme B S hS).map a)
  let fa : ∀ x, B.obj (Scheme.size_lt_of_isOpenImmersion (C x).ι P.left.property) ⟶
      (SmallEtale.toSchemes B S hS Y'.obj).obj X := fun x ↦
    ObjectProperty.homMk ((C x).ι ≫ (BigFppfOver.toScheme B S hS).map b)
  have hfa : ∀ x, Etale (B.inclusion.map (fa x)) := fun x ↦
    inferInstanceAs (Etale ((C x).ι ≫ (BigFppfOver.toScheme B S hS).map b))
  refine ⟨(BigFppfOver.toScheme B S hS).obj P, (chartFamily B S hS Y'.obj _ fa hfa).X,
    (chartFamily B S hS Y'.obj _ fa hfa).f,
    chartFamily_sieve₀_mem_topology_of_surjective B S hS _ fa hfa fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨p, hp⟩ := Scheme.Hom.surjective ((BigFppfOver.toScheme B S hS).map b) y
    exact ⟨p, ⟨p, hCx p⟩, hp⟩
  obtain ⟨ρ, hρ⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS
    (X := ((chartFamily B S hS Y'.obj _ fa hfa).X x).obj.left) (Y := P) (C x).ι
    ((congrArg ((C x).ι ≫ B.inclusion.map ·) (Over.w b)).symm.trans (Category.assoc _ _ _).symm)
  have hρb : (Over.homMk (fa x) rfl : _ ⟶ X.obj.left) = ρ ≫ b :=
    (BigFppfOver.toScheme B S hS).map_injective ((congrArg
      (· ≫ (BigFppfOver.toScheme B S hS).map b) hρ).symm.trans (Functor.map_comp _ _ _).symm)
  refine isAffineChartFactorsThroughAffineChart_of_range_subset B S hS g f hf _ (hC x) (ρ ≫ a) ?_
    (A x) (hA x) ?_
  · rw [yoneda.map_comp, Category.assoc, hsq, ← Category.assoc, ← yoneda.map_comp, ← hρb]
    exact (Category.assoc _ _ _).symm
  · rw [Functor.map_comp, hρ]
    rintro _ ⟨y, rfl⟩
    exact hCle x y.2

end AlgebraicGeometry.Space

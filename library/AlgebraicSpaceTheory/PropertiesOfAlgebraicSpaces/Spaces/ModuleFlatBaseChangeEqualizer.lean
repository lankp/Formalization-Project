/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFlatBaseChangeEqualizer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardRelation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardAffineGeometry
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.EtaleRelationChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM

/-!
# The sections of a direct image over a chart, as an equalizer over an étale cover

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site `B`, let
`F` be an `𝒪_X`-module and let `e : W ⟶ V` be a chart diagram over `f`.  If `W ⟶ V ×_Y X` is
surjective, `R` is an étale scheme chart of `X` presenting `W ×_{V ×_Y X} W` by two morphisms
`t, s : R ⟶ W`, and `k : R' ⟶ R` is a surjective morphism of étale scheme charts, then the
projection of the sections of `f_*F` over `V` to the sections of `F` over `W` is injective with
image the equalizer of the restrictions along `k ≫ t` and `k ≫ s`.

## Main results

* `AlgebraicGeometry.Space.injective_modulePushforwardCounitApp`: injectivity.
* `AlgebraicGeometry.Space.exists_modulePushforwardCounitApp_eq`: the image is the equalizer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- The projection of the sections of a direct image to a chart, through the right Kan extension
along the comparison functor: the comparison with the Kan extension form, restriction along the
cartesian form of the chart diagram, and the counit of the Kan extension adjunction. -/
theorem modulePushforwardCounitApp_eq_ran (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (e : ChartDiagram B S hS X.1 Y.1 f.hom)
    (x : ((modulePushforward B S hS f).obj F).val.obj (op e.V)) :
    modulePushforwardCounitApp B S hS f F e x =
      ((comparisonAdjunction B S hS X).counit.app (moduleSetSheaf B S hS X F)).hom.app (op e.U)
        (((smallEtaleComparisonRan B S hS X).obj (moduleSetSheaf B S hS X F)).obj.map
          (chartLift B S hS f e).op
          (((smallEtaleDirectImageRanIso B S hS f).hom.app
            (moduleSetSheaf B S hS X F)).hom.app (op e.V) x)) := rfl

/-- The components of an isomorphism of sheaves of types are bijective. -/
theorem bijective_sheaf_hom_app {C : Type*} [Category C] {J : GrothendieckTopology C}
    {G H : Sheaf J (Type u)} (φ : G ⟶ H) [IsIso φ] (U : Cᵒᵖ) :
    Function.Bijective (φ.hom.app U) := by
  have : IsIso φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf J _).map φ))
  rw [← isIso_iff_bijective]
  infer_instance

/-- The counit of the Kan extension adjunction of the comparison functor is bijective on
sections. -/
theorem bijective_comparisonAdjunction_counit (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    Function.Bijective (((comparisonAdjunction B S hS X).counit.app G).hom.app U) :=
  bijective_sheaf_hom_app _ U

/-- The comparison of the direct image with its right Kan extension form is bijective on
sections. -/
theorem bijective_smallEtaleDirectImageRanIso (f : X ⟶ Y)
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : (SmallEtale B S hS Y.1)ᵒᵖ) :
    Function.Bijective (((smallEtaleDirectImageRanIso B S hS f).hom.app G).hom.app V) :=
  bijective_sheaf_hom_app _ V

section Equalizer

variable (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2) (e : ChartDiagram B S hS X.1 Y.1 f.hom)
  (hc : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map (chartLift B S hS f e)).hom)
  {R R' : SmallEtale B S hS X.1} (t s : R ⟶ e.U)
  (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
    (chartLift B S hS f e) (chartLift B S hS f e)) (k : R' ⟶ R)
  (hk : IsSurjective B S hS
    ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map k)).hom)

/-- The restriction of a sheaf on the spaces-étale site along a surjective morphism is
injective. -/
theorem injective_map_of_isSurjective {Q : Sheaf (SpacesEtale.topology B S hS X) (Type u)}
    {Z Z' : SpacesEtale B S hS X} (q : Z' ⟶ Z)
    (hq : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map q).hom) :
    Function.Injective (Q.obj.map q.op) := by
  have hlim := isLimitForkOfSurjectiveSingleton B S hS Q.obj Q.property hq
    (IsPullback.of_hasPullback q q)
    (by rw [← Q.obj.map_comp, ← Q.obj.map_comp, ← op_comp, ← op_comp, pullback.condition])
  have : Mono (Q.obj.map q.op) := Fork.IsLimit.mono hlim
  exact (mono_iff_injective _).1 this

include hc in
/-- **The projection of the sections of `f_*F` over `V` to a surjective chart is injective.** -/
theorem injective_modulePushforwardCounitApp :
    Function.Injective (modulePushforwardCounitApp B S hS f F e) := by
  intro x y hxy
  rw [modulePushforwardCounitApp_eq_ran, modulePushforwardCounitApp_eq_ran] at hxy
  have h1 := (bijective_comparisonAdjunction_counit (moduleSetSheaf B S hS X F) (op e.U)).1 hxy
  have h2 := injective_map_of_isSurjective (Q := (smallEtaleComparisonRan B S hS X).obj
    (moduleSetSheaf B S hS X F)) _ hc h1
  exact (bijective_smallEtaleDirectImageRanIso f (moduleSetSheaf B S hS X F) (op e.V)).1 h2

/-- The counit of the Kan extension adjunction is natural along morphisms of étale scheme
charts. -/
theorem comparisonAdjunction_counit_naturality (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    {U U' : SmallEtale B S hS X.1} (m : U' ⟶ U)
    (y : ((smallEtaleComparisonRan B S hS X).obj G).obj.obj
      (op ((comparisonFunctor B S hS X).obj U))) :
    ((comparisonAdjunction B S hS X).counit.app G).hom.app (op U')
        (((smallEtaleComparisonRan B S hS X).obj G).obj.map ((comparisonFunctor B S hS X).map m).op
          y) =
      G.obj.map m.op (((comparisonAdjunction B S hS X).counit.app G).hom.app (op U) y) :=
  NatTrans.naturality_apply ((comparisonAdjunction B S hS X).counit.app G).hom m.op y

include hc hR hk in
/-- **The image of the projection of the sections of `f_*F` over `V` to a surjective chart is the
equalizer of the two restrictions to a cover of the relation.** -/
theorem exists_modulePushforwardCounitApp_eq (p : (moduleSetSheaf B S hS X F).obj.obj (op e.U))
    (hp : (moduleSetSheaf B S hS X F).obj.map k.op ((moduleSetSheaf B S hS X F).obj.map t.op p) =
      (moduleSetSheaf B S hS X F).obj.map k.op ((moduleSetSheaf B S hS X F).obj.map s.op p)) :
    ∃ x, modulePushforwardCounitApp B S hS f F e x = p := by
  let G := moduleSetSheaf B S hS X F
  let PR := (smallEtaleComparisonRan B S hS X).obj G
  let ε := (comparisonAdjunction B S hS X).counit.app G
  obtain ⟨y, hy⟩ := (bijective_comparisonAdjunction_counit G (op e.U)).2 p
  have hk' : Function.Injective (fun z => ε.hom.app (op R')
      (PR.obj.map ((comparisonFunctor B S hS X).map k).op z)) :=
    (bijective_comparisonAdjunction_counit G (op R')).1.comp
      (injective_map_of_isSurjective (Q := PR) _ hk)
  have key : ∀ m : R ⟶ e.U, ε.hom.app (op R') (PR.obj.map ((comparisonFunctor B S hS X).map k).op
      (PR.obj.map ((comparisonFunctor B S hS X).map m).op y)) = G.obj.map k.op (G.obj.map m.op p) :=
    fun m => (comparisonAdjunction_counit_naturality G k _).trans (congrArg (G.obj.map k.op)
      ((comparisonAdjunction_counit_naturality G m y).trans (congrArg (G.obj.map m.op) hy)))
  have hts : PR.obj.map ((comparisonFunctor B S hS X).map t).op y =
      PR.obj.map ((comparisonFunctor B S hS X).map s).op y :=
    hk' ((key t).trans (hp.trans (key s).symm))
  have hw : PR.obj.map (chartLift B S hS f e).op ≫
        PR.obj.map ((comparisonFunctor B S hS X).map t).op =
      PR.obj.map (chartLift B S hS f e).op ≫ PR.obj.map ((comparisonFunctor B S hS X).map s).op :=
    (PR.obj.map_comp _ _).symm.trans ((congrArg (fun m => PR.obj.map m.op) hR.w).trans
      (PR.obj.map_comp _ _))
  have hlim := isLimitForkOfSurjectiveSingleton B S hS PR.obj PR.property hc hR hw
  let fk : Fork (PR.obj.map ((comparisonFunctor B S hS X).map t).op)
      (PR.obj.map ((comparisonFunctor B S hS X).map s).op) :=
    Fork.ofι (P := PUnit.{u + 1}) (TypeCat.ofHom fun _ => y) (by ext; exact hts)
  let z := hlim.lift fk PUnit.unit
  have hz : PR.obj.map (chartLift B S hS f e).op z = y :=
    ConcreteCategory.congr_hom (hlim.fac fk WalkingParallelPair.zero) PUnit.unit
  obtain ⟨x, hx⟩ := (bijective_smallEtaleDirectImageRanIso f G (op e.V)).2 z
  exact ⟨x, (modulePushforwardCounitApp_eq_ran f F e x).trans <|
    (congrArg (fun z' => ε.hom.app (op e.U) (PR.obj.map (chartLift B S hS f e).op z')) hx).trans <|
      (congrArg (ε.hom.app (op e.U)) hz).trans hy⟩

end Equalizer

end AlgebraicGeometry.Space

end

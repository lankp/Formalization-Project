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
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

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

/-- For a morphism `Y' ⟶ Y`, every chart of `Y'` is covered by affine charts that map to affine
charts of `Y`. -/
theorem hasEnoughObjects_isAffineChartFactorsThroughAffineChart {Y' Y : AlgebraicSpaces B S hS}
    (g : Y' ⟶ Y) :
    (SmallEtale.topology B S hS Y'.obj).HasEnoughObjects
      (IsAffineChartFactorsThroughAffineChart B S hS g) := by
  classical
  intro X
  let T : BigFppfOver B S hS := X.obj.left
  let g₀ : yoneda.obj T ⟶ Y.obj := X.obj.hom ≫ g.hom
  obtain ⟨U, f, hfS, hfE⟩ := Y.property.exists_atlas
  set P : BigFppfOver B S hS := hfE.rep.pullback g₀
  set a : P ⟶ U := hfE.rep.fst' g₀
  set b : P ⟶ T := hfE.rep.snd g₀
  have hsq : yoneda.map a ≫ f = yoneda.map b ≫ g₀ := (hfE.rep.isPullback' g₀).w
  have hbs : Surjective ((BigFppfOver.toScheme B S hS).map b) :=
    hfS.property g₀ (hfE.rep.fst g₀) (hfE.rep.snd g₀) (hfE.rep.isPullback g₀)
  have hbe : Etale ((BigFppfOver.toScheme B S hS).map b) :=
    hfE.property g₀ (hfE.rep.fst g₀) (hfE.rep.snd g₀) (hfE.rep.isPullback g₀)
  set α : (BigFppfOver.toScheme B S hS).obj P ⟶ (BigFppfOver.toScheme B S hS).obj U :=
    (BigFppfOver.toScheme B S hS).map a
  choose A C hA hC hCx hCle using exists_isAffineOpen_le_preimage α
  have hCcont : ∀ x, B.Contains (C x).toScheme := fun x ↦
    Scheme.size_lt_of_isOpenImmersion (C x).ι P.left.property
  have hAcont : ∀ x, B.Contains (A x).toScheme := fun x ↦
    Scheme.size_lt_of_isOpenImmersion (A x).ι U.left.property
  let Ya : (BigFppfOver.toScheme B S hS).obj P → B.Schemes := fun x ↦ B.obj (hCcont x)
  let fa : ∀ x, Ya x ⟶ (SmallEtale.toSchemes B S hS Y'.obj).obj X := fun x ↦
    ObjectProperty.homMk ((C x).ι ≫ (BigFppfOver.toScheme B S hS).map b)
  have hmapfa : ∀ x, B.inclusion.map (fa x) = (C x).ι ≫ (BigFppfOver.toScheme B S hS).map b :=
    fun _ ↦ rfl
  have hetalefa : ∀ x, AlgebraicGeometry.Etale (B.inclusion.map (fa x)) := fun x ↦ by
    rw [hmapfa x]
    have := hbe
    infer_instance
  let Ea := chartFamily B S hS Y'.obj Ya fa hetalefa
  let W' : (BigFppfOver.toScheme B S hS).obj P → BigFppfOver B S hS := fun x ↦
    Over.mk (ObjectProperty.homMk ((A x).ι ≫ B.inclusion.map U.hom) :
      B.obj (hAcont x) ⟶ B.obj hS)
  let κ : ∀ x, W' x ⟶ U := fun x ↦ Over.homMk (ObjectProperty.homMk (A x).ι) rfl
  have hκmap : ∀ x, (BigFppfOver.toScheme B S hS).map (κ x) = (A x).ι := fun _ ↦ rfl
  have hκetale : ∀ x, (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (κ x)) := by
    intro x
    refine (presheaf_yoneda_map_etale_iff B S hS (κ x)).2 ?_
    rw [hκmap]
    infer_instance
  have hcomp : MorphismProperty.IsStableUnderComposition
      ((MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf) :=
    (isMultiplicative_presheaf_etale B S hS).toIsStableUnderComposition
  let Wc : (BigFppfOver.toScheme B S hS).obj P → SmallEtale B S hS Y.obj := fun x ↦
    ⟨CostructuredArrow.mk (yoneda.map (κ x) ≫ f),
      MorphismProperty.comp_mem _ _ _ (hκetale x) hfE⟩
  have hPover : α ≫ B.inclusion.map U.hom = B.inclusion.map P.hom :=
    congrArg B.inclusion.map (Over.w a)
  have hPoverT : (BigFppfOver.toScheme B S hS).map b ≫ B.inclusion.map T.hom =
      B.inclusion.map P.hom :=
    congrArg B.inclusion.map (Over.w b)
  have hP : ∀ x, IsAffineChartFactorsThroughAffineChart B S hS g (Ea.X x) := by
    intro x
    refine ⟨?_, Wc x, ?_⟩
    · exact hC x
    have hρ : ∃ ρ : (Ea.X x).obj.left ⟶ P,
        (BigFppfOver.toScheme B S hS).map ρ = (C x).ι := by
      refine BigFppfOver.exists_hom_of_comp_eq B S hS
        (show (BigFppfOver.toScheme B S hS).obj (Ea.X x).obj.left ⟶
          (BigFppfOver.toScheme B S hS).obj P from (C x).ι) ?_
      change (C x).ι ≫ B.inclusion.map P.hom =
        ((C x).ι ≫ (BigFppfOver.toScheme B S hS).map b) ≫ B.inclusion.map T.hom
      rw [Category.assoc, hPoverT]
    obtain ⟨ρ, hρmap⟩ := hρ
    have hm : ∃ m : (Ea.X x).obj.left ⟶ W' x,
        (BigFppfOver.toScheme B S hS).map m = α.resLE (A x) (C x) (hCle x) := by
      refine BigFppfOver.exists_hom_of_comp_eq B S hS _ ?_
      change α.resLE (A x) (C x) (hCle x) ≫ (A x).ι ≫ B.inclusion.map U.hom =
        ((C x).ι ≫ (BigFppfOver.toScheme B S hS).map b) ≫ B.inclusion.map T.hom
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hPover, Category.assoc,
        hPoverT]
    obtain ⟨m, hmmap⟩ := hm
    refine ⟨m, ?_, ?_⟩
    · exact hA x
    have htri : m ≫ κ x = ρ ≫ a := by
      refine (BigFppfOver.toScheme B S hS).map_injective ?_
      rw [(BigFppfOver.toScheme B S hS).map_comp m (κ x),
        (BigFppfOver.toScheme B S hS).map_comp ρ a, hmmap, hρmap]
      exact Scheme.Hom.resLE_comp_ι α (hCle x)
    have hρb : (Over.homMk (fa x) (by rfl) :
        (Over.mk (fa x ≫ X.obj.left.hom) : BigFppfOver B S hS) ⟶ X.obj.left) = ρ ≫ b := by
      refine (BigFppfOver.toScheme B S hS).map_injective ?_
      refine Eq.trans ?_ ((BigFppfOver.toScheme B S hS).map_comp ρ b).symm
      refine Eq.trans ?_ (congrArg (· ≫ (BigFppfOver.toScheme B S hS).map b) hρmap).symm
      rfl
    have key : yoneda.map m ≫ yoneda.map (κ x) ≫ f = (yoneda.map (ρ ≫ b) ≫ X.obj.hom) ≫ g.hom :=
      calc yoneda.map m ≫ yoneda.map (κ x) ≫ f = yoneda.map (m ≫ κ x) ≫ f := by
            rw [yoneda.map_comp, Category.assoc]
        _ = yoneda.map (ρ ≫ a) ≫ f := by rw [htri]
        _ = yoneda.map ρ ≫ yoneda.map b ≫ g₀ := by rw [yoneda.map_comp, Category.assoc, hsq]
        _ = (yoneda.map (ρ ≫ b) ≫ X.obj.hom) ≫ g.hom := by
            simp only [yoneda.map_comp, Category.assoc, g₀]
    exact key.trans (congrArg (fun k ↦ (yoneda.map k ≫ X.obj.hom) ≫ g.hom) hρb.symm)
  refine ⟨(BigFppfOver.toScheme B S hS).obj P, Ea.X, Ea.f,
    chartFamily_sieve₀_mem_topology_of_surjective B S hS Ya fa hetalefa fun y ↦ ?_, hP⟩
  obtain ⟨p, hp⟩ := Scheme.Hom.surjective ((BigFppfOver.toScheme B S hS).map b) y
  exact ⟨p, ⟨p, hCx p⟩, hp⟩

end AlgebraicGeometry.Space

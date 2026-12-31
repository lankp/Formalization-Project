/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFlatBaseChangeCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare

/-!
# Base change of a chart along a chart of the base

Let `X' = X ×_Y Y'` be a fibre product of algebraic spaces, `V` an étale chart of `Y`, and `W` and
`U'` étale charts of `X` and `Y'` with morphisms to `V`. Then `W ×_V U'` is an étale chart of `X'`.

## Main definitions

* `AlgebraicGeometry.Space.chartBaseChangeAlong`: the étale chart `W ×_V U'` of `X'`.
* `AlgebraicGeometry.Space.chartBaseChangeAlongDiagram`: its projection to `U'`, as a chart diagram.

## Main results

* `AlgebraicGeometry.Space.isSurjective_chartLift_chartBaseChangeAlongDiagram`: if `W` covers
  `V ×_Y X`, then `W ×_V U'` covers `U' ×_{Y'} X'`.
* `AlgebraicGeometry.Space.isAffine_chartBaseChangeAlong`: the chart is affine if `W`, `U'` and `V`
  are.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  (sq : IsPullback g' f' f g) {U' : SmallEtale B S hS Y'.1} {V : SmallEtale B S hS Y.1}
  (d : (SmallEtale.toOver B S hS Y'.1).obj U' ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
  (hd : U'.1.hom ≫ g.hom = yoneda.map d ≫ V.1.hom) {W : SmallEtale B S hS X.1}
  (b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
  (hb : W.1.hom ≫ f.hom = yoneda.map b ≫ V.1.hom)

section Aux

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

/-- The commutativity of a square that is pasted from three commutative squares. -/
private theorem square_paste_eq {P Q R T A' A'' B' : C} {i : P ⟶ Q} {π : P ⟶ R} {f₁ : Q ⟶ T}
    {u : R ⟶ T}
    {g₁ : Q ⟶ A'} {f₂ : A' ⟶ B'} {g₂ : T ⟶ B'} {d₁ : R ⟶ A''} {v : A'' ⟶ B'}
    (h1 : i ≫ f₁ = π ≫ u) (h2 : g₁ ≫ f₂ = f₁ ≫ g₂) (h3 : u ≫ g₂ = d₁ ≫ v) :
    (i ≫ g₁) ≫ f₂ = (π ≫ d₁) ≫ v := by
  rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc, h3, Category.assoc]

/-- An equation of composites that follows from factorizations of the factors. -/
private theorem comp_comp_eq_of_eq {P Q R T Z M : C} {pW : P ⟶ Q} {w : Q ⟶ T} {τ' : P ⟶ R}
    {h : R ⟶ T} {k : T ⟶ Z} {a : Q ⟶ Z} {b₁ : R ⟶ M} {b₂ : M ⟶ Z} {c : P ⟶ M}
    (e5 : w ≫ k = a) (e6 : h ≫ k = b₁ ≫ b₂) (e4 : τ' ≫ b₁ = c) (hc : c ≫ b₂ = pW ≫ a) :
    (pW ≫ w) ≫ k = (τ' ≫ h) ≫ k := by
  rw [Category.assoc, Category.assoc, e5, e6, ← Category.assoc, e4, hc]

end Aux

/-- The fibre product `W ×_V U'` in the big fppf site. -/
abbrev chartBaseChangeAlongObj : BigFppfOver B S hS := pullback b d

include hb hd in
/-- The morphism `W ×_V U' ⟶ X'` to the fibre product `X' = X ×_Y Y'`. -/
def chartBaseChangeAlongHom : yoneda.obj (chartBaseChangeAlongObj d b) ⟶ X'.1 :=
  (AlgebraicSpaces.isPullback_hom B S hS sq).lift (yoneda.map (pullback.fst b d) ≫ W.1.hom)
    (yoneda.map (pullback.snd b d) ≫ U'.1.hom) (by
      rw [Category.assoc, hb, Category.assoc, hd, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, pullback.condition])

/-- The algebraic space `W ×_V U'`. -/
abbrev chartBaseChangeAlongSpace : AlgebraicSpaces B S hS :=
  ⟨yoneda.obj (chartBaseChangeAlongObj d b), isAlgebraicSpace_yoneda B S hS _⟩

/-- The algebraic space `W ×_V U'` is the fibre product of `W` and `U'` over `V`. -/
theorem isPullback_chartBaseChangeAlongSpace :
    IsPullback
      (ObjectProperty.homMk (yoneda.map (pullback.fst b d)) :
        chartBaseChangeAlongSpace d b ⟶ chartSpace B S hS X W)
      (ObjectProperty.homMk (yoneda.map (pullback.snd b d)) :
        chartBaseChangeAlongSpace d b ⟶ chartSpace B S hS Y' U')
      (chartSpaceMapOver B S hS b) (chartSpaceMapOver B S hS d) :=
  IsPullback.of_map_of_faithful (ObjectProperty.ι _)
    ((IsPullback.of_hasPullback b d).map yoneda)

include sq hd in
/-- The square of `U' ×_{Y'} X'`, `V ×_Y X`, `U'` and `V` is a fibre product. -/
private theorem exists_isPullback_chartBaseChangeSpace :
    ∃ h : chartBaseChangeSpace B S hS f' U' ⟶ chartBaseChangeSpace B S hS f V,
      h ≫ chartBaseChangeInclusion B S hS f V = chartBaseChangeInclusion B S hS f' U' ≫ g' ∧
        IsPullback h (chartBaseChangeProjection B S hS f' U')
          (chartBaseChangeProjection B S hS f V) (chartSpaceMapOver B S hS d) := by
  have P1 := isPullback_chartBaseChangeInclusion B S hS f V
  have P2 := isPullback_chartBaseChangeInclusion B S hS f' U'
  have hdU : chartToSpace B S hS Y' U' ≫ g =
      chartSpaceMapOver B S hS d ≫ chartToSpace B S hS Y V := ObjectProperty.hom_ext _ hd
  let h := P1.lift (chartBaseChangeInclusion B S hS f' U' ≫ g')
    (chartBaseChangeProjection B S hS f' U' ≫ chartSpaceMapOver B S hS d)
      (square_paste_eq P2.w sq.w hdU)
  have hh : h ≫ chartBaseChangeInclusion B S hS f V =
      chartBaseChangeInclusion B S hS f' U' ≫ g' := P1.lift_fst _ _ _
  exact ⟨h, hh, IsPullback.of_right (hh ▸ hdU ▸ P2.paste_horiz sq) (P1.lift_snd _ _ _) P1⟩

include hb hd in
/-- For `Z = V ×_Y X` and `Z' = U' ×_{Y'} X'`, the morphism `W ×_V U' ⟶ Z'` is the base change of
`W ⟶ Z` along `Z' ⟶ Z`. -/
theorem exists_isPullback_chartBaseChangeAlongSpace :
    ∃ (τ' : chartBaseChangeAlongSpace d b ⟶ chartBaseChangeSpace B S hS f' U')
      (w : chartSpace B S hS X W ⟶ chartBaseChangeSpace B S hS f V)
      (h : chartBaseChangeSpace B S hS f' U' ⟶ chartBaseChangeSpace B S hS f V),
      IsPullback (ObjectProperty.homMk (yoneda.map (pullback.fst b d)) :
          chartBaseChangeAlongSpace d b ⟶ chartSpace B S hS X W) τ' w h ∧
        τ' ≫ chartBaseChangeInclusion B S hS f' U' =
          ObjectProperty.homMk (chartBaseChangeAlongHom sq d hd b hb) ∧
        τ' ≫ chartBaseChangeProjection B S hS f' U' =
          ObjectProperty.homMk (yoneda.map (pullback.snd b d)) ∧
        w ≫ chartBaseChangeInclusion B S hS f V = chartToSpace B S hS X W ∧
        w ≫ chartBaseChangeProjection B S hS f V = chartSpaceMapOver B S hS b := by
  have P1 := isPullback_chartBaseChangeInclusion B S hS f V
  have P2 := isPullback_chartBaseChangeInclusion B S hS f' U'
  have P4 := isPullback_chartBaseChangeAlongSpace d b
  let τsp : chartBaseChangeAlongSpace d b ⟶ X' :=
    ObjectProperty.homMk (chartBaseChangeAlongHom sq d hd b hb)
  let pW : chartBaseChangeAlongSpace d b ⟶ chartSpace B S hS X W :=
    ObjectProperty.homMk (yoneda.map (pullback.fst b d))
  let pU : chartBaseChangeAlongSpace d b ⟶ chartSpace B S hS Y' U' :=
    ObjectProperty.homMk (yoneda.map (pullback.snd b d))
  have hτg : τsp ≫ g' = pW ≫ chartToSpace B S hS X W :=
    ObjectProperty.hom_ext _ ((AlgebraicSpaces.isPullback_hom B S hS sq).lift_fst _ _ _)
  have hτf : τsp ≫ f' = pU ≫ chartToSpace B S hS Y' U' :=
    ObjectProperty.hom_ext _ ((AlgebraicSpaces.isPullback_hom B S hS sq).lift_snd _ _ _)
  have hbW : chartToSpace B S hS X W ≫ f =
      chartSpaceMapOver B S hS b ≫ chartToSpace B S hS Y V :=
    ObjectProperty.hom_ext _ hb
  obtain ⟨h, e6, hL⟩ := exists_isPullback_chartBaseChangeSpace sq d hd
  let w := P1.lift (chartToSpace B S hS X W) (chartSpaceMapOver B S hS b) hbW
  let τ' := P2.lift τsp pU hτf
  have e2 : τ' ≫ chartBaseChangeProjection B S hS f' U' = pU := P2.lift_snd _ _ _
  have e3 : w ≫ chartBaseChangeProjection B S hS f V = chartSpaceMapOver B S hS b :=
    P1.lift_snd _ _ _
  have e4 : τ' ≫ chartBaseChangeInclusion B S hS f' U' = τsp := P2.lift_fst _ _ _
  have e5 : w ≫ chartBaseChangeInclusion B S hS f V = chartToSpace B S hS X W :=
    P1.lift_fst _ _ _
  have hT : IsPullback pW τ' w h := by
    refine IsPullback.of_bot ?_ ?_ hL
    · rwa [e2, e3]
    · exact P1.hom_ext (comp_comp_eq_of_eq e5 e6 e4 hτg) (comp_comp_eq_of_eq e3 hL.w e2 P4.w.symm)
  exact ⟨τ', w, h, hT, e4, e2, e5, e3⟩

include hb hd in
/-- The morphism `W ×_V U' ⟶ X'` is étale. -/
theorem isEtale_chartBaseChangeAlongHom :
    IsEtale B S hS (chartBaseChangeAlongHom sq d hd b hb) := by
  obtain ⟨τ', w, h, hT, e4, -, e5, -⟩ := exists_isPullback_chartBaseChangeAlongSpace sq d hd b hb
  have hw : IsEtale B S hS w.hom :=
    isEtale_of_isEtale_over B S hS (chartSpace B S hS X W).2
      (chartBaseChangeSpace B S hS f V).2 X.2 w.hom (chartToSpace B S hS X W).hom
      (chartBaseChangeInclusion B S hS f V).hom
      (isEtale_of_presheaf_etale B S hS W.2) (isEtale_chartBaseChangeInclusion B S hS f V)
      (congrArg (fun k : chartSpace B S hS X W ⟶ X ↦ k.hom) e5)
  have hτ' := isEtale_of_isPullback B S hS _ τ' w h hT hw
  have hcomp := isEtale_comp B S hS hτ' (isEtale_chartBaseChangeInclusion B S hS f' U')
  exact (congrArg (fun k : chartBaseChangeAlongSpace d b ⟶ X' ↦ IsEtale B S hS k.hom) e4).mp
    hcomp

/-- The étale chart `W ×_V U'` of `X'`. -/
def chartBaseChangeAlong : SmallEtale B S hS X'.1 :=
  ⟨CostructuredArrow.mk (chartBaseChangeAlongHom sq d hd b hb),
    presheaf_etale_of_isEtale B S hS (isEtale_chartBaseChangeAlongHom sq d hd b hb)⟩

/-- The projection `W ×_V U' ⟶ W` is a morphism over `g' : X' ⟶ X`. -/
theorem chartBaseChangeAlong_fst :
    (chartBaseChangeAlong sq d hd b hb).1.hom ≫ g'.hom =
      yoneda.map (pullback.fst b d) ≫ W.1.hom :=
  (AlgebraicSpaces.isPullback_hom B S hS sq).lift_fst _ _ _

/-- The projection `W ×_V U' ⟶ U'` is a morphism over `f' : X' ⟶ Y'`. -/
theorem chartBaseChangeAlong_snd :
    (chartBaseChangeAlong sq d hd b hb).1.hom ≫ f'.hom =
      yoneda.map (pullback.snd b d) ≫ U'.1.hom :=
  (AlgebraicSpaces.isPullback_hom B S hS sq).lift_snd _ _ _

variable {W₂ : SmallEtale B S hS X.1}
  (b₂ : (SmallEtale.toOver B S hS X.1).obj W₂ ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
  (hb₂ : W₂.1.hom ≫ f.hom = yoneda.map b₂ ≫ V.1.hom) (m : W ⟶ W₂)
  (hm : (SmallEtale.toOver B S hS X.1).map m ≫ b₂ = b)

/-- The projection `W ×_V U' ⟶ U'` as a chart diagram over `f'`. -/
abbrev chartBaseChangeAlongDiagram : ChartDiagram B S hS X'.1 Y'.1 f'.hom :=
  ⟨chartBaseChangeAlong sq d hd b hb, U', pullback.snd b d, chartBaseChangeAlong_snd sq d hd b hb⟩

/-- For a chart diagram `U ⟶ V` over `p : P ⟶ Q`, the morphism `U ⟶ V ×_Q P` followed by the
projection to `P` is the structure morphism of `U`. -/
theorem toSpaces_map_chartLift_comp_inclusion {P Q : AlgebraicSpaces B S hS} (p : P ⟶ Q)
    (e : ChartDiagram B S hS P.1 Q.1 p.hom) :
    (SpacesEtale.toSpaces B S hS P).map (chartLift B S hS p e) ≫
        chartBaseChangeInclusion B S hS p e.V = chartToSpace B S hS P e.U :=
  ObjectProperty.hom_ext _ (congrArg (fun k ↦ k.hom)
    (((SpacesEtale.inclusion B S hS P).map (chartLift B S hS p e)).w))

/-- The morphism `U ⟶ V ×_Q P` of a chart diagram is determined by its two components. -/
private theorem toSpaces_map_chartLift_eq {P Q : AlgebraicSpaces B S hS} (p : P ⟶ Q)
    (e : ChartDiagram B S hS P.1 Q.1 p.hom)
    (t : chartSpace B S hS P e.U ⟶ chartBaseChangeSpace B S hS p e.V)
    (h₁ : t ≫ chartBaseChangeInclusion B S hS p e.V = chartToSpace B S hS P e.U)
    (h₂ : t ≫ chartBaseChangeProjection B S hS p e.V = chartSpaceMapOver B S hS e.g) :
    (SpacesEtale.toSpaces B S hS P).map (chartLift B S hS p e) = t :=
  (isPullback_chartBaseChangeInclusion B S hS p e.V).hom_ext
    ((toSpaces_map_chartLift_comp_inclusion p e).trans h₁.symm)
    ((chartLift_projection B S hS p e).trans h₂.symm)

include hb hd in
/-- If `W ⟶ V ×_Y X` is surjective, then so is `W ×_V U' ⟶ U' ×_{Y'} X'`. -/
theorem isSurjective_chartLift_chartBaseChangeAlongDiagram
    (hsurj : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map
      (chartLift B S hS f ⟨W, V, b, hb⟩)).hom) :
    IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X').map
      (chartLift B S hS f' (chartBaseChangeAlongDiagram sq d hd b hb))).hom := by
  obtain ⟨τ', w, h, hT, e4, e2, e5, e3⟩ := exists_isPullback_chartBaseChangeAlongSpace sq d hd b hb
  have hw := toSpaces_map_chartLift_eq f ⟨W, V, b, hb⟩ w e5 e3
  have hτ := toSpaces_map_chartLift_eq f' (chartBaseChangeAlongDiagram sq d hd b hb) τ' e4 e2
  rw [hτ]
  rw [hw] at hsurj
  exact surjective_pointsMap_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS hT) hsurj

/-- The scheme of `W ×_V U'` is the fibre product of the schemes. -/
theorem isPullback_chartScheme_chartBaseChangeAlong :
    IsPullback ((BigFppfOver.toScheme B S hS).map (pullback.fst b d))
      ((BigFppfOver.toScheme B S hS).map (pullback.snd b d))
      ((BigFppfOver.toScheme B S hS).map b) ((BigFppfOver.toScheme B S hS).map d) :=
  (IsPullback.of_hasPullback b d).map (BigFppfOver.toScheme B S hS)

/-- The chart `W ×_V U'` is affine if `W`, `U'` and `V` are. -/
theorem isAffine_chartBaseChangeAlong (hW : IsAffine (chartScheme W))
    (hU : IsAffine (chartScheme U')) (hV : IsAffine (chartScheme V)) :
    IsAffine (chartScheme (chartBaseChangeAlong sq d hd b hb)) := by
  have := hW
  have := hU
  have := hV
  exact IsAffine.of_isPullback (isPullback_chartScheme_chartBaseChangeAlong d b)

end AlgebraicGeometry.Space

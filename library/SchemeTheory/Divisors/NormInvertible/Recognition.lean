/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormInvertible/Recognition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator

/-!
# Modules given by a cocycle of units

Let `P` be a sheaf of modules with a generator over each member of an open cover. The ratios of the
generators form a cocycle of units.

## Main definitions

* `DCAG.SheafOfModules.cocycleOfChartGenerators`: this cocycle.
* `DCAG.SheafOfModules.chartCoord`: the coordinates of a section of `P` in the generators.
* `DCAG.SheafOfModules.UnitTransitionCocycle.glueHom`: the map from `P` to the glued module, for a
  cocycle with these ratios.
* `DCAG.SheafOfModules.UnitTransitionCocycle.glueIsoOfChartGenerators`,
  `DCAG.SheafOfModules.glueCocycleIso`: it is an isomorphism.
* `DCAG.SheafOfModules.isoOfChartGenerators`: two modules with generators over a common cover with
  the same ratios are isomorphic.

## References

* [Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} {P : _root_.SheafOfModules.{u} (structureSheafRing X)}

/-! ### The coordinate of a local section in a frame -/

/-- The coordinate of a section in a frame is characterized by the equation it satisfies. -/
theorem generatorCoordOfLE_unique {A : Opens X.carrier} (s : GeneratorSections X P A)
    {V : Opens X.carrier} (h : V ≤ A) (a : P.val.obj (op V)) (c : X.presheaf.obj (op V))
    (hc : c • P.val.map (homOfLE h).op s.val = a) :
    c = generatorCoordOfLE s h a :=
  (generatorEquiv s h).eq_symm_apply.mpr hc

/-- Reading the coordinate in a frame is a bijection from the sections to the functions. -/
theorem bijective_generatorCoordOfLE {A : Opens X.carrier} (s : GeneratorSections X P A)
    {V : Opens X.carrier} (h : V ≤ A) :
    Function.Bijective (generatorCoordOfLE s h) :=
  (generatorEquiv s h).symm.bijective

/-! ### The coordinates of a section in a family of chart frames -/

section Chart

variable {ι : Type u} {U : ι → Opens X.carrier}

/-- The coordinates of a section of `P` over `W` in a family of chart frames: the `i`-th
coordinate is the coordinate, in the frame `p i`, of the restriction of the section to
`W ⊓ U i`. -/
noncomputable def chartCoord (p : ∀ i, GeneratorSections X P (U i))
    {W : Opens X.carrier} (t : P.val.obj (op W)) (i : ι) :
    X.presheaf.obj (op (W ⊓ U i)) :=
  generatorCoordOfLE (p i) (inf_le_right : W ⊓ U i ≤ U i)
    (P.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op t)

/-- A chart coordinate restricted to a smaller open is the coordinate of the restricted
section. -/
theorem map_chartCoord (p : ∀ i, GeneratorSections X P (U i))
    {W : Opens X.carrier} (t : P.val.obj (op W)) (i : ι)
    {Z : Opens X.carrier} (h : Z ≤ W ⊓ U i) :
    X.presheaf.map (homOfLE h).op (chartCoord p t i) =
      generatorCoordOfLE (p i) (h.trans (inf_le_right : W ⊓ U i ≤ U i))
        (P.val.map (homOfLE (h.trans (inf_le_left : W ⊓ U i ≤ W))).op t) := by
  refine (generatorCoordOfLE_restrict (p i) (inf_le_right : W ⊓ U i ≤ U i) h
    (P.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op t)).symm.trans ?_
  refine congrArg (generatorCoordOfLE (p i) (h.trans (inf_le_right : W ⊓ U i ≤ U i))) ?_
  exact map_homOfLE_map_homOfLE P _ _ _ t

/-- Over an open inside the `i`-th chart the `i`-th chart coordinate is the coordinate in the
frame `p i` itself. -/
theorem chartCoord_self (p : ∀ i, GeneratorSections X P (U i)) (i : ι)
    {W : Opens X.carrier} (hW : W ≤ U i) (t : P.val.obj (op W)) :
    X.presheaf.map (homOfLE (le_inf le_rfl hW)).op (chartCoord p t i) =
      generatorCoordOfLE (p i) hW t := by
  refine (map_chartCoord p t i (le_inf le_rfl hW)).trans ?_
  refine congrArg (generatorCoordOfLE (p i) hW) ?_
  exact (PresheafOfModules.congr_map_apply P.val
      (Subsingleton.elim _ (𝟙 (op W))) t).trans (PresheafOfModules.map_id_apply P.val _ t)

/-- The chart coordinates of a sum are the sums of the chart coordinates. -/
theorem chartCoord_add (p : ∀ i, GeneratorSections X P (U i)) {W : Opens X.carrier}
    (t t' : P.val.obj (op W)) (i : ι) :
    chartCoord p (t + t') i = chartCoord p t i + chartCoord p t' i :=
  (congrArg (generatorCoordOfLE (p i) (inf_le_right : W ⊓ U i ≤ U i))
      (map_add (P.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op).hom t t')).trans
    (generatorCoordOfLE_add (p i) (inf_le_right : W ⊓ U i ≤ U i) _ _)

/-- The chart coordinates of `r • t` are those of `t` multiplied by the restrictions of `r`. -/
theorem chartCoord_smul (p : ∀ i, GeneratorSections X P (U i)) {W : Opens X.carrier}
    (r : X.presheaf.obj (op W)) (t : P.val.obj (op W)) (i : ι) :
    chartCoord p (r • t) i =
      X.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op r * chartCoord p t i :=
  (congrArg (generatorCoordOfLE (p i) (inf_le_right : W ⊓ U i ≤ U i))
      (PresheafOfModules.map_smul P.val (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op r t)).trans
    (generatorCoordOfLE_smul_coeff (p i) (inf_le_right : W ⊓ U i ≤ U i) _ _)

/-- The chart coordinates of a restricted section are the restricted chart coordinates. -/
theorem chartCoord_restrict (p : ∀ i, GeneratorSections X P (U i))
    {W W' : Opens X.carrier} (h : W' ≤ W) (t : P.val.obj (op W)) (i : ι) :
    chartCoord p (W := W') (P.val.map (homOfLE h).op t) i =
      X.presheaf.map (homOfLE (inf_le_inf_right (U i) h)).op (chartCoord p t i) := by
  refine Eq.trans ?_ (map_chartCoord p t i (inf_le_inf_right (U i) h)).symm
  refine congrArg (generatorCoordOfLE (p i) (inf_le_right : W' ⊓ U i ≤ U i)) ?_
  exact map_homOfLE_map_homOfLE P _ _ _ t

end Chart

/-! ### Recognizing the glue -/

namespace UnitTransitionCocycle

variable {ι : Type u} {U : ι → Opens X.carrier} (D : UnitTransitionCocycle X U)
  (p : ∀ i, GeneratorSections X P (U i))
  (hp : ∀ (i j : ι) (A : Opens X.carrier) (hi : A ≤ U i) (hj : A ≤ U j),
    generatorRatioUnit P A (generatorRestrict P hj (p j)) (generatorRestrict P hi (p i)) =
      D.transition i j A hi hj)

include hp in
/-- The `i`-th chart generator is the `j`-th scaled by the transition unit from `i` to `j`. -/
theorem generator_eq_transition_smul (i j : ι) {Z : Opens X.carrier}
    (hi : Z ≤ U i) (hj : Z ≤ U j) :
    (generatorRestrict P hi (p i)).val =
      (D.transition i j Z hi hj).val • (generatorRestrict P hj (p j)).val := by
  have hu : generatorRatio P Z (generatorRestrict P hj (p j)) (generatorRestrict P hi (p i)) =
      (D.transition i j Z hi hj).val :=
    (generatorRatioUnit_val P Z (generatorRestrict P hj (p j))
      (generatorRestrict P hi (p i))).symm.trans (congrArg Units.val (hp i j Z hi hj))
  exact (generatorRatio_spec P Z (generatorRestrict P hj (p j))
    (generatorRestrict P hi (p i))).trans
    (congrArg (fun z ↦ z • (generatorRestrict P hj (p j)).val) hu)

include hp in
/-- Changing the generator of a chart multiplies the coordinate by the transition unit. -/
theorem transition_mul_generatorCoordOfLE (i j : ι) {Z : Opens X.carrier}
    (hi : Z ≤ U i) (hj : Z ≤ U j) (t : P.val.obj (op Z)) :
    (D.transition i j Z hi hj).val * generatorCoordOfLE (p i) hi t =
      generatorCoordOfLE (p j) hj t := by
  refine generatorCoordOfLE_unique (p j) hj t _ ?_
  refine Eq.trans ?_ (generatorCoordOfLE_smul (p i) hi t)
  refine Eq.trans ?_ (congrArg (fun z : P.val.obj (op Z) ↦ generatorCoordOfLE (p i) hi t • z)
    (generator_eq_transition_smul D p hp i j hi hj).symm)
  refine Eq.trans (congrArg (fun r : X.presheaf.obj (op Z) ↦
      r • (generatorRestrict P hj (p j)).val)
    (mul_comm (D.transition i j Z hi hj).val (generatorCoordOfLE (p i) hi t))) ?_
  exact mul_smul (generatorCoordOfLE (p i) hi t) (D.transition i j Z hi hj).val
    (generatorRestrict P hj (p j)).val

include hp in
/-- The section of the glued module whose chart coordinates are those of `t`. -/
noncomputable def glueSection {W : Opens X.carrier} (t : P.val.obj (op W)) :
    D.glue.val.obj (op W) := by
  refine ⟨chartCoord p t, fun i j ↦ ?_⟩
  exact ((congrArg (fun z : X.presheaf.obj (op (W ⊓ U i ⊓ (W ⊓ U j))) ↦
        (D.transition i j (W ⊓ U i ⊓ (W ⊓ U j)) (inf_le_left.trans inf_le_right)
          (inf_le_right.trans inf_le_right)).val * z)
      (map_chartCoord p t i (inf_le_left : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U i))).trans
    (transition_mul_generatorCoordOfLE D p hp i j (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_right) _)).trans
    (map_chartCoord p t j (inf_le_right : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U j)).symm

include hp in
/-- `glueSection` is additive. -/
theorem glueSection_add {W : Opens X.carrier} (t t' : P.val.obj (op W)) :
    glueSection D p hp (t + t') = glueSection D p hp t + glueSection D p hp t' :=
  Subtype.ext (funext fun i ↦ chartCoord_add p t t' i)

include hp in
/-- `glueSection` commutes with restriction. -/
theorem glueSection_restrict {W W' : Opens X.carrier} (h : W' ≤ W) (t : P.val.obj (op W)) :
    glueSection D p hp (W := W') (P.val.map (homOfLE h).op t) =
      D.glue.val.map (homOfLE h).op (glueSection D p hp t) :=
  Subtype.ext (funext fun i ↦
    (chartCoord_restrict p h t i).trans (D.sectionsMap_val h (glueSection D p hp t) i).symm)

include hp in
/-- The comparison morphism from `P` to the glue of the cocycle, reading a section of `P` as its
family of chart coordinates. -/
noncomputable def glueHom : P ⟶ D.glue :=
  ⟨{ app A := ModuleCat.ofHom
        { toFun := glueSection D p hp (W := A.unop)
          map_add' := glueSection_add D p hp
          map_smul' := fun r t ↦ Subtype.ext (funext fun i ↦ chartCoord_smul p r t i) }
     naturality := by
       intro A B f
       apply ModuleCat.hom_ext
       refine LinearMap.ext fun t ↦ ?_
       change glueSection D p hp (W := B.unop) (P.val.map f t) =
         D.glue.val.map f (glueSection D p hp t)
       rw [PresheafOfModules.congr_map_apply P.val
           (Subsingleton.elim f (homOfLE f.unop.le).op) t,
         PresheafOfModules.congr_map_apply D.glue.val
           (Subsingleton.elim f (homOfLE f.unop.le).op) (glueSection D p hp t)]
       exact glueSection_restrict D p hp f.unop.le t }⟩

include hp in
/-- Over an open inside the `i`-th chart the comparison reads off the coordinate in the `i`-th
chart frame. -/
theorem chartLinearEquiv_glueSection (i : ι) {B : Opens X.carrier} (hB : B ≤ U i)
    (t : P.val.obj (op B)) :
    D.chartLinearEquiv i hB (glueSection D p hp t) = generatorCoordOfLE (p i) hB t :=
  chartCoord_self p i hB t

include hp in
/-- The comparison is bijective on the sections over an open inside a chart: there it is the
chart trivialization followed by reading the coordinate in that chart's frame. -/
theorem bijective_glueHom_app_of_le (i : ι) {B : Opens X.carrier} (hB : B ≤ U i) :
    Function.Bijective ((glueHom D p hp).val.app (op B)).hom := by
  have hb : Function.Bijective
      (⇑(D.chartLinearEquiv i hB).symm ∘ generatorCoordOfLE (p i) hB) :=
    (D.chartLinearEquiv i hB).symm.bijective.comp (bijective_generatorCoordOfLE (p i) hB)
  have h : ⇑(D.chartLinearEquiv i hB).symm ∘ generatorCoordOfLE (p i) hB =
      ⇑((glueHom D p hp).val.app (op B)).hom := by
    funext t
    exact (congrArg (D.chartLinearEquiv i hB).symm
        (chartLinearEquiv_glueSection D p hp i hB t)).symm.trans
      ((D.chartLinearEquiv i hB).symm_apply_apply (glueSection D p hp t))
  exact h ▸ hb

include hp in
/-- The comparison is an isomorphism, by the sheaf condition. -/
theorem isIso_glueHom (hU : (⊤ : Opens X.carrier) ≤ ⨆ i, U i) : IsIso (glueHom D p hp) := by
  refine isIso_of_isIso_val_app _ fun A ↦ ?_
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  refine bijective_app_of_bijective_on_cover (glueHom D p hp) U
    (TopologicalSpace.IsOpenCover.mk (top_le_iff.1 hU)) ?_ A.unop
  intro i V hV
  exact bijective_glueHom_app_of_le D p hp i hV

include hp in
/-- A module carrying a generator over each member of a covering family, whose pairwise transition
units are those of a unit transition cocycle, is the glue of that cocycle. -/
noncomputable def glueIsoOfChartGenerators (hU : (⊤ : Opens X.carrier) ≤ ⨆ i, U i) :
    D.glue ≅ P :=
  haveI := isIso_glueHom D p hp hU
  (asIso (glueHom D p hp)).symm

end UnitTransitionCocycle

/-! ### Two modules with the same chart transition units -/

section Compare

variable {ι : Type u} {U : ι → Opens X.carrier}

/-- The cocycle of transition units of a family of chart generators. -/
noncomputable def cocycleOfChartGenerators (p : ∀ i, GeneratorSections X P (U i)) :
    UnitTransitionCocycle X U where
  transition i j V hi hj :=
    generatorRatioUnit P V (generatorRestrict P hj (p j)) (generatorRestrict P hi (p i))
  restrict {i j _V W} hi hj h :=
    ((congrArg₂ (generatorRatioUnit P W)
        (generatorRestrict_trans P hj h (p j)).symm
        (generatorRestrict_trans P hi h (p i)).symm).trans
      (generatorRatioUnit_restrict P h (generatorRestrict P hj (p j))
        (generatorRestrict P hi (p i)))).symm
  symm i j V hi hj :=
    generatorRatioUnit_symm P V (generatorRestrict P hj (p j)) (generatorRestrict P hi (p i))
  cocycle i j k V hi hj hk :=
    (mul_comm _ _).trans (generatorRatioUnit_comp P V (generatorRestrict P hk (p k))
      (generatorRestrict P hj (p j)) (generatorRestrict P hi (p i)))

/-- The transition units of `cocycleOfChartGenerators p` are the ratios of the restricted
generators. -/
@[simp]
theorem cocycleOfChartGenerators_transition (p : ∀ i, GeneratorSections X P (U i)) (i j : ι)
    (V : Opens X.carrier) (hi : V ≤ U i) (hj : V ≤ U j) :
    (cocycleOfChartGenerators p).transition i j V hi hj =
      generatorRatioUnit P V (generatorRestrict P hj (p j)) (generatorRestrict P hi (p i)) :=
  rfl

/-- A module carrying a generator over each member of a covering family is the glue of the
cocycle of their transition units. -/
noncomputable def glueCocycleIso (p : ∀ i, GeneratorSections X P (U i))
    (hU : (⊤ : Opens X.carrier) ≤ ⨆ i, U i) :
    (cocycleOfChartGenerators p).glue ≅ P :=
  UnitTransitionCocycle.glueIsoOfChartGenerators (cocycleOfChartGenerators p) p
    (fun _ _ _ _ _ ↦ rfl) hU

/-- Two modules with generators over a common covering family and with the same transition units are
isomorphic. -/
noncomputable def isoOfChartGenerators
    (P Q : _root_.SheafOfModules.{u} (structureSheafRing X))
    (p : ∀ i, GeneratorSections X P (U i)) (q : ∀ i, GeneratorSections X Q (U i))
    (hpq : ∀ (i j : ι) (A : Opens X.carrier) (hi : A ≤ U i) (hj : A ≤ U j),
      generatorRatioUnit Q A (generatorRestrict Q hj (q j)) (generatorRestrict Q hi (q i)) =
        generatorRatioUnit P A (generatorRestrict P hj (p j)) (generatorRestrict P hi (p i)))
    (hU : (⊤ : Opens X.carrier) ≤ ⨆ i, U i) :
    P ≅ Q :=
  (glueCocycleIso p hU).symm.trans
    (UnitTransitionCocycle.glueIsoOfChartGenerators (cocycleOfChartGenerators p) q hpq hU)

end Compare

end DCAG.SheafOfModules

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormInvertible/Cocycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Invertible modules from cocycles of units

A cocycle of units for an open cover `U i` of a ringed space is a family of units `u i j` over the
intersections with `u i k = u j k * u i j`.

## Main definitions

* `DCAG.SheafOfModules.UnitTransitionCocycle`: such a cocycle.
* `DCAG.SheafOfModules.UnitTransitionCocycle.sectionsSubmodule`: the sections of the glued module,
  as families of functions.
* `DCAG.SheafOfModules.UnitTransitionCocycle.glue`: the glued sheaf of modules.
* `DCAG.SheafOfModules.UnitTransitionCocycle.chartLinearEquiv`,
  `DCAG.SheafOfModules.UnitTransitionCocycle.chartOverIso`: its trivialization over `U i`.

## Main results

* `DCAG.SheafOfModules.UnitTransitionCocycle.isInvertible_glue`: it is invertible.

## References

* [Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules

/-- Unit-valued transition functions on a family of opens, with the restriction, inverse and
cocycle laws. This packages precisely the data needed to glue the local copies of the structure
sheaf into a sheaf of modules. -/
structure UnitTransitionCocycle (X : RingedSpace.{u, u}) {ι : Type u}
    (U : ι → Opens X.carrier) where
  /-- The transition unit from the `i`-th chart to the `j`-th, over an open inside both. -/
  transition (i j : ι) (V : Opens X.carrier) (hi : V ≤ U i) (hj : V ≤ U j) :
    (X.presheaf.obj (op V))ˣ
  /-- Transition units commute with restriction. -/
  restrict {i j : ι} {V W : Opens X.carrier} (hi : V ≤ U i) (hj : V ≤ U j) (h : W ≤ V) :
    Units.map (X.presheaf.map (homOfLE h).op).hom (transition i j V hi hj) =
      transition i j W (h.trans hi) (h.trans hj)
  /-- Reversing a transition inverts its unit. -/
  symm (i j : ι) (V : Opens X.carrier) (hi : V ≤ U i) (hj : V ≤ U j) :
    transition j i V hj hi = (transition i j V hi hj)⁻¹
  /-- The cocycle identity. -/
  cocycle (i j k : ι) (V : Opens X.carrier) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k) :
    transition j k V hj hk * transition i j V hi hj = transition i k V hi hk

namespace UnitTransitionCocycle

/-- The `𝒪_X(W)`-module structure on the product of the local coordinate rings over `W`: the
action on the `i`-th coordinate is restriction to `W ⊓ U i` followed by multiplication. -/
@[instance_reducible]
noncomputable def sectionsProductModule {X : RingedSpace.{u, u}} {ι : Type u}
    (U : ι → Opens X.carrier) (W : Opens X.carrier) :
    Module (X.presheaf.obj (op W)) (∀ i, X.presheaf.obj (op (W ⊓ U i))) := by
  classical
  letI : ∀ i : ι, Module (X.presheaf.obj (op W)) (X.presheaf.obj (op (W ⊓ U i))) := fun i ↦
    Module.compHom _ (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op).hom
  letI : ∀ i : ι, AddCommMonoid (X.presheaf.obj (op (W ⊓ U i))) := fun i ↦ inferInstance
  exact Pi.module ι (fun i ↦ X.presheaf.obj (op (W ⊓ U i))) (X.presheaf.obj (op W))

attribute [local instance] sectionsProductModule

/-- The structure sheaf is a sheaf of types. -/
theorem structureSheaf_isSheaf_as_types (X : RingedSpace.{u, u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of X))
      (X.presheaf ⋙ forget CommRingCat) :=
  (Presheaf.isSheaf_iff_isSheaf_comp _ X.presheaf (forget CommRingCat)).mp X.IsSheaf

/-- Forgetting the ring structures, a unit cocycle is a gluing datum for sheaves of sets. -/
@[ega "0 5.4.7" "partial"]
def toGlueData {X : RingedSpace.{u, u}} {ι : Type u} {U : ι → Opens X.carrier}
    (D : UnitTransitionCocycle X U) : TopCat.Sheaf.GlueData (TopCat.of X) U where
  sheaf i :=
    { obj V _ := X.presheaf.obj (op V)
      map hWV s := X.presheaf.map (homOfLE hWV).op s
      map_id s := ConcreteCategory.congr_hom (X.presheaf.map_id _) s
      map_map hWV hZW s :=
        (ConcreteCategory.congr_hom
          (X.presheaf.map_comp (homOfLE hWV).op (homOfLE hZW).op) s).symm }
  isSheaf i := TopCat.Presheaf.isSheaf_toLocalPresheaf (structureSheaf_isSheaf_as_types X) (U i)
  trans i j {V} hi hj := (D.transition i j V hi hj).mulLeft
  trans_map i j {V W} hi hj h x := by
    change (D.transition i j W (h.trans hi) (h.trans hj)).val *
        X.presheaf.map (homOfLE h).op x =
      X.presheaf.map (homOfLE h).op ((D.transition i j V hi hj).val * x)
    have hval := congrArg Units.val (D.restrict (i := i) (j := j) hi hj h)
    change X.presheaf.map (homOfLE h).op (D.transition i j V hi hj).val =
      (D.transition i j W (h.trans hi) (h.trans hj)).val at hval
    rw [map_mul, hval]
  trans_trans i j k {V} hi hj hk x := by
    change (D.transition j k V hj hk).val * ((D.transition i j V hi hj).val * x) =
      (D.transition i k V hi hk).val * x
    have hc : (D.transition j k V hj hk).val * (D.transition i j V hi hj).val =
        (D.transition i k V hi hk).val := by
      simpa using congrArg Units.val (D.cocycle i j k V hi hj hk)
    rw [← mul_assoc, hc]

section

variable {X : RingedSpace.{u, u}} {ι : Type u} {U : ι → Opens X.carrier}

/-- Restriction to `V ≤ W ⊓ Uᵢ` of the product of a function on `W` and one on `W ⊓ Uᵢ`. -/
private theorem map_map_mul {V W : Opens X.carrier} {i : ι} (hV : V ≤ W ⊓ U i)
    (r : X.presheaf.obj (op W)) (a : X.presheaf.obj (op (W ⊓ U i))) :
    X.presheaf.map (homOfLE hV).op (X.presheaf.map (homOfLE inf_le_left).op r * a) =
      X.presheaf.map (homOfLE (hV.trans inf_le_left)).op r * X.presheaf.map (homOfLE hV).op a :=
  (map_mul _ _ _).trans (congrArg (· * _) (ConcreteCategory.congr_hom
    (X.presheaf.map_comp (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op (homOfLE hV).op) r).symm)

/-- Over an open `W`, the compatible families of local coordinates form an `𝒪_X(W)`-submodule
of the product of the local coordinate rings. -/
def sectionsSubmodule (D : UnitTransitionCocycle X U) (W : Opens X.carrier) :
    Submodule (X.presheaf.obj (op W)) (∀ i, X.presheaf.obj (op (W ⊓ U i))) where
  carrier := fun s ↦ ∀ i j,
    (D.transition i j (W ⊓ U i ⊓ (W ⊓ U j))
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)).val *
      X.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U i)).op (s i) =
    X.presheaf.map (homOfLE (inf_le_right : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U j)).op (s j)
  zero_mem' i j := by simp
  add_mem' {s t} hs ht i j :=
    (congrArg (_ * ·) (map_add _ (s i) (t i))).trans ((mul_add _ _ _).trans
      ((congrArg₂ (· + ·) (hs i j) (ht i j)).trans (map_add _ (s j) (t j)).symm))
  smul_mem' r s hs i j := by
    exact (congrArg (_ * ·) (map_map_mul _ r (s i))).trans ((mul_left_comm _ _ _).trans
      ((congrArg (_ * ·) (hs i j)).trans (map_map_mul _ r (s j)).symm))

/-- The compatible families of local coordinates are the sections of the set-valued gluing
datum. -/
def sectionsEquiv (D : UnitTransitionCocycle X U) (W : Opens X.carrier) :
    D.toGlueData.Sections W ≃ ↥(D.sectionsSubmodule W) where
  toFun s := ⟨s.1, s.2⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv := by intro s; rfl
  right_inv := by intro s; rfl

/-- Restriction of a compatible family of local coordinates. -/
def sectionsMap (D : UnitTransitionCocycle X U) {W W' : Opens X.carrier} (h : W' ≤ W)
    (s : ↥(D.sectionsSubmodule W)) : ↥(D.sectionsSubmodule W') :=
  (D.sectionsEquiv W').symm (D.toGlueData.sectionsMap h (D.sectionsEquiv W s))

/-- The `i`-th local coordinate of the restriction of a compatible family is the restriction
of its `i`-th local coordinate. -/
theorem sectionsMap_val (D : UnitTransitionCocycle X U) {W W' : Opens X.carrier} (h : W' ≤ W)
    (s : ↥(D.sectionsSubmodule W)) (i : ι) :
    (D.sectionsMap h s).val i =
      X.presheaf.map (homOfLE (inf_le_inf_right (U i) h)).op (s.val i) := by
  change (D.toGlueData.sectionsMap h ((D.sectionsEquiv W).symm s)).1 i = _
  exact TopCat.Sheaf.GlueData.sectionsMap_val ..

/-- Restriction on the ambient product of local coordinate rings, as a semilinear map over
restriction of functions. -/
def sectionsProdMap (_D : UnitTransitionCocycle X U) {W W' : Opens X.carrier} (h : W' ≤ W) :
    (∀ i, X.presheaf.obj (op (W ⊓ U i))) →ₛₗ[(X.presheaf.map (homOfLE h).op).hom]
      (∀ i, X.presheaf.obj (op (W' ⊓ U i))) := by
  refine
    { toFun := fun s i ↦ X.presheaf.map (homOfLE (inf_le_inf_right (U i) h)).op (s i)
      map_add' := ?_
      map_smul' := ?_ }
  · intro s t
    funext i
    simp
  · intro r s
    funext i
    change X.presheaf.map (homOfLE (inf_le_inf_right (U i) h)).op
        (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op r * s i) =
      X.presheaf.map (homOfLE (inf_le_left : W' ⊓ U i ≤ W')).op
          (X.presheaf.map (homOfLE h).op r) *
        X.presheaf.map (homOfLE (inf_le_inf_right (U i) h)).op (s i)
    rw [map_mul]
    congr 1
    have hmaps : X.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op ≫
        X.presheaf.map (homOfLE (inf_le_inf_right (U i) h)).op =
      X.presheaf.map (homOfLE h).op ≫
        X.presheaf.map (homOfLE (inf_le_left : W' ⊓ U i ≤ W')).op := by
      rw [← X.presheaf.map_comp, ← X.presheaf.map_comp,
        show (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op ≫
            (homOfLE (inf_le_inf_right (U i) h)).op =
          (homOfLE h).op ≫ (homOfLE (inf_le_left : W' ⊓ U i ≤ W')).op from
            Subsingleton.elim _ _]
    exact congrArg (fun φ ↦ φ r) hmaps

/-- Restriction of compatible families, as a morphism of modules over restriction of
functions. -/
noncomputable def sectionsMapHom (D : UnitTransitionCocycle X U) {W W' : Opens X.carrier}
    (h : W' ≤ W) :
    ModuleCat.of (X.presheaf.obj (op W)) (D.sectionsSubmodule W) ⟶
      (ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom).obj
        (ModuleCat.of (X.presheaf.obj (op W')) (D.sectionsSubmodule W')) := by
  let M' := ModuleCat.of (X.presheaf.obj (op W')) (D.sectionsSubmodule W')
  letI : Module (X.presheaf.obj (op W)) M' :=
    Module.compHom M' (X.presheaf.map (homOfLE h).op).hom
  letI : Module (X.presheaf.obj (op W)) (D.sectionsSubmodule W') :=
    Module.compHom (D.sectionsSubmodule W') (X.presheaf.map (homOfLE h).op).hom
  exact ModuleCat.ofHom (show D.sectionsSubmodule W →ₗ[X.presheaf.obj (op W)] M' from
    { toFun := D.sectionsMap h
      map_add' := by
        intro s t
        apply Subtype.ext
        funext i
        change (D.sectionsMap h (s + t)).val i =
          (D.sectionsMap h s).val i + (D.sectionsMap h t).val i
        rw [sectionsMap_val, sectionsMap_val, sectionsMap_val]
        simp [map_add]
      map_smul' := by
        intro r s
        exact Subtype.ext (D.sectionsProdMap h |>.map_smulₛₗ r s.val) })

/-- The glued presheaf of modules. -/
noncomputable def gluedPresheafOfModules (D : UnitTransitionCocycle X U) :
    PresheafOfModules (structureSheaf X.sheaf).obj where
  obj V := ModuleCat.of (X.presheaf.obj V) (D.sectionsSubmodule V.unop)
  map f := D.sectionsMapHom f.unop.le
  map_id V := by
    apply ModuleCat.hom_ext
    ext s
    change D.sectionsMap (le_rfl : V.unop ≤ V.unop) s = s
    apply Subtype.ext
    funext i
    rw [sectionsMap_val,
      show (homOfLE (inf_le_inf_right (U i) (le_rfl : V.unop ≤ V.unop))).op =
        𝟙 (op (V.unop ⊓ U i)) from Subsingleton.elim _ _, X.presheaf.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext s
    change D.sectionsMap (g.unop.le.trans f.unop.le) s =
      D.sectionsMap g.unop.le (D.sectionsMap f.unop.le s)
    apply Subtype.ext
    funext i
    rw [sectionsMap_val, sectionsMap_val, sectionsMap_val]
    have hcomp := X.presheaf.map_comp (homOfLE (inf_le_inf_right (U i) f.unop.le)).op
      (homOfLE (inf_le_inf_right (U i) g.unop.le)).op
    rw [show (homOfLE (inf_le_inf_right (U i) f.unop.le)).op ≫
          (homOfLE (inf_le_inf_right (U i) g.unop.le)).op =
        (homOfLE (inf_le_inf_right (U i) (g.unop.le.trans f.unop.le))).op from
          Subsingleton.elim _ _] at hcomp
    simpa only [ConcreteCategory.comp_apply] using congrArg (fun φ ↦ φ (s.val i)) hcomp

/-- The presheaf of modules glued from a unit transition cocycle is a sheaf. -/
theorem gluedPresheafOfModules_isSheaf (D : UnitTransitionCocycle X U) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of X))
      D.gluedPresheafOfModules.presheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)
    D.gluedPresheafOfModules.presheaf).mpr D.toGlueData.gluedPresheaf_isSheaf

/-- The sheaf of modules glued from a unit transition cocycle. -/
@[ega "0 5.4.7", ega "IV 21.3.6"]
noncomputable def glue (D : UnitTransitionCocycle X U) :
    _root_.SheafOfModules (structureSheaf X.sheaf) :=
  ⟨D.gluedPresheafOfModules, D.gluedPresheafOfModules_isSheaf⟩

/-- Reading off the `i`-th coordinate trivializes the glued module over any open inside the
`i`-th chart. -/
noncomputable def chartLinearEquiv (D : UnitTransitionCocycle X U) (i : ι)
    {V : Opens X.carrier} (hV : V ≤ U i) :
    D.sectionsSubmodule V ≃ₗ[X.presheaf.obj (op V)] X.presheaf.obj (op V) where
  __ := D.toGlueData.sectionsEquiv i hV
  map_add' s t := by
    change X.presheaf.map (homOfLE (le_inf le_rfl hV)).op (s.val i + t.val i) = _
    exact map_add _ _ _
  map_smul' r s := by
    change X.presheaf.map (homOfLE (le_inf le_rfl hV)).op
      (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op r * s.val i) = _
    rw [map_mul]
    have hcomp := congrArg (fun q ↦ q r)
      (X.presheaf.map_comp (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op
        (homOfLE (le_inf le_rfl hV)).op)
    rw [show (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op ≫ (homOfLE (le_inf le_rfl hV)).op =
      𝟙 (op V) from Subsingleton.elim _ _, X.presheaf.map_id] at hcomp
    change r = X.presheaf.map (homOfLE (le_inf le_rfl hV)).op
      (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op r) at hcomp
    exact congrArg (· * _) hcomp.symm

/-- The identification of sections of the glued sheaf over an open of the `i`-th chart with
functions on that open commutes with restriction. -/
theorem chartLinearEquiv_restrict (D : UnitTransitionCocycle X U) (i : ι)
    {V W : Opens X.carrier} (hV : V ≤ U i) (h : W ≤ V) (s : D.glue.val.obj (op V)) :
    D.chartLinearEquiv i (h.trans hV) (D.glue.val.restrictₛₗ (homOfLE h).op s) =
      X.presheaf.map (homOfLE h).op (D.chartLinearEquiv i hV s) :=
  D.toGlueData.sectionsEquiv_map i hV h s

/-- The section over `U i` whose `j`-th coordinate is the transition unit from `i` to `j`; its
`i`-th coordinate is one. -/
def chartSection (D : UnitTransitionCocycle X U) (i : ι) : D.sectionsSubmodule (U i) := by
  refine ⟨fun j ↦ (D.transition i j (U i ⊓ U j) inf_le_left inf_le_right).val, fun j k ↦ ?_⟩
  set Z : Opens X.carrier := U i ⊓ U j ⊓ (U i ⊓ U k) with hZ
  have hZi : Z ≤ U i := inf_le_left.trans inf_le_left
  have hZj : Z ≤ U j := inf_le_left.trans inf_le_right
  have hZk : Z ≤ U k := inf_le_right.trans inf_le_right
  have hj : X.presheaf.map (homOfLE (inf_le_left : Z ≤ U i ⊓ U j)).op
      (D.transition i j (U i ⊓ U j) inf_le_left inf_le_right).val =
      (D.transition i j Z hZi hZj).val :=
    congrArg Units.val (D.restrict (i := i) (j := j)
      (inf_le_left : U i ⊓ U j ≤ U i) (inf_le_right : U i ⊓ U j ≤ U j)
      (inf_le_left : Z ≤ U i ⊓ U j))
  have hk : X.presheaf.map (homOfLE (inf_le_right : Z ≤ U i ⊓ U k)).op
      (D.transition i k (U i ⊓ U k) inf_le_left inf_le_right).val =
      (D.transition i k Z hZi hZk).val :=
    congrArg Units.val (D.restrict (i := i) (j := k)
      (inf_le_left : U i ⊓ U k ≤ U i) (inf_le_right : U i ⊓ U k ≤ U k)
      (inf_le_right : Z ≤ U i ⊓ U k))
  rw [hj, hk]
  simpa using congrArg Units.val (D.cocycle i j k Z hZi hZj hZk)

/-- The sectionwise chart trivializations assemble into an isomorphism on the localized site. -/
noncomputable def chartOverIso (D : UnitTransitionCocycle X U) (i : ι) :
    D.glue.over (U i) ≅ _root_.SheafOfModules.unit ((structureSheaf X.sheaf).over (U i)) := by
  apply (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V ↦ (D.chartLinearEquiv i V.unop.hom.le).toModuleIso) ?_
  intro V W g
  apply ModuleCat.hom_ext
  ext s
  exact D.chartLinearEquiv_restrict i V.unop.hom.le g.unop.left.le s

/-- A unit cocycle on a covering glues to an invertible module ([Stacks, Tag 0BCY]). -/
theorem isInvertible_glue (D : UnitTransitionCocycle X U)
    (hU : (⊤ : Opens X.carrier) ≤ ⨆ i, U i) :
    IsInvertible X.sheaf.obj (structureSheaf X.sheaf).property D.glue :=
  isInvertible_of_coversTop_iso_unit X.sheaf.obj (structureSheaf X.sheaf).property D.glue
    ((Opens.coversTop_iff X U).mpr (top_unique hU)) D.chartOverIso

end

end UnitTransitionCocycle

end DCAG.SheafOfModules

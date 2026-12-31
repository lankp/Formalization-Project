/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/Ring/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Preliminaries.Tags.StacksAttribute

/-!
# Divided power rings

A divided power ring is a commutative ring with an ideal and a divided power structure on it. The
limit of a diagram of divided power rings is the ring of its sections, with the sections of the
ideals and the divided powers in each component.

## Main definitions

* `DividedPowerRing`: the category of divided power rings, with Mathlib's
  `DividedPowers.DPMorphism`.
* `DividedPowerRing.forget`: the forgetful functor to commutative rings.

## Main results

* `DividedPowerRing.hasLimits`: small limits exist.
* `DividedPowerRing.forgetPreservesLimits`: they are limits of commutative rings.

## References

* [Stacks Project, Tag 07GU](https://stacks.math.columbia.edu/tag/07GU)
* [Stacks Project, Tag 07GV](https://stacks.math.columbia.edu/tag/07GV)
-/

@[expose] public section

universe u

/-- A divided power ring is a commutative ring equipped with an ideal and a divided power
structure on that ideal. -/
@[stacks_fixed 07GU "divided power rings"]
structure DividedPowerRing where
  /-- Bundle a commutative ring, an ideal, and its divided power structure. -/
  of ::
  /-- The underlying type of the divided power ring. -/
  carrier : Type u
  /-- The commutative ring structure on the underlying type. -/
  [commRing : CommRing carrier]
  /-- The ideal carrying the divided power structure. -/
  ideal : Ideal carrier
  /-- The divided power structure on the distinguished ideal. -/
  dividedPowers : DividedPowers ideal

attribute [instance] DividedPowerRing.commRing

add_to_stacks 07GU "homomorphisms of divided power rings" DividedPowers.DPMorphism

namespace DividedPowerRing

section CategoryStructure

open CategoryTheory

/-- A divided power ring coerces to its underlying type. -/
instance : CoeSort DividedPowerRing (Type u) := ⟨carrier⟩

attribute [coe] carrier

/-- Divided power rings and divided power morphisms form a category. -/
instance : Category.{u} DividedPowerRing where
  Hom A B := DividedPowers.DPMorphism A.dividedPowers B.dividedPowers
  id A := DividedPowers.DPMorphism.id A.dividedPowers
  comp f g := g.comp f
  id_comp _ := DividedPowers.DPMorphism.ext (funext fun _ ↦ rfl)
  comp_id _ := DividedPowers.DPMorphism.ext (funext fun _ ↦ rfl)
  assoc _ _ _ := DividedPowers.DPMorphism.ext (funext fun _ ↦ rfl)

/-- Morphisms of divided power rings are functions on the underlying types. -/
instance : ConcreteCategory DividedPowerRing
    (fun A B ↦ DividedPowers.DPMorphism A.dividedPowers B.dividedPowers) where
  hom f := f
  ofHom f := f

/-- The forgetful functor from divided power rings to commutative rings. -/
@[implicit_reducible]
def forget : DividedPowerRing ⥤ CommRingCat where
  obj A := CommRingCat.of A
  map f := CommRingCat.ofHom f.toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryStructure

section SmallLimits

open CategoryTheory Limits

/-- The commutative ring structure on the value at `j` of the underlying diagram of types. -/
instance sectionsObjCommRing {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) (j : J) :
    CommRing ((F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).obj j) :=
  inferInstanceAs (CommRing (F.obj j))

/-- The sections of the underlying diagram of commutative rings form a commutative ring. -/
instance sectionsCommRing {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) :
    CommRing (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections :=
  let R := F ⋙ DividedPowerRing.forget
  @Subring.toCommRing (∀ j, R.obj j) _
    (RingCat.sectionsSubring (R ⋙ forget₂ CommRingCat RingCat))

/-- Evaluation at an object `j` of a section of the underlying diagram of commutative rings. -/
def sectionsEval {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) (j : J) :
    (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections →+* F.obj j where
  toFun x := x.1 j
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma sections_ext {J : Type u} [Category.{u} J] {F : J ⥤ DividedPowerRing.{u}}
    {x y : (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections}
    (h : ∀ j, sectionsEval F j x = sectionsEval F j y) : x = y :=
  Subtype.ext (funext h)

/-- The ideal of the sections whose value at every object lies in the distinguished ideal. -/
def sectionsIdeal {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) :
    Ideal (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections where
  carrier := {x | ∀ j, x.1 j ∈ (F.obj j).ideal}
  zero_mem' j := (F.obj j).ideal.zero_mem
  add_mem' hx hy j := (F.obj j).ideal.add_mem (hx j) (hy j)
  smul_mem' _ _ hx j := (F.obj j).ideal.mul_mem_left _ (hx j)

/-- The divided powers of a section in each component, extended by zero outside
`sectionsIdeal`. -/
noncomputable def sectionsDpow {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) (n : ℕ)
    (x : (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections) :
    (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections :=
  open scoped Classical in
  if hx : x ∈ sectionsIdeal F then
    ⟨fun j ↦ (F.obj j).dividedPowers.dpow n (x.1 j), fun {a b} f ↦
      ((F.map f).dpow_comp (n := n) (x.1 a) (hx a)).symm.trans
        (congrArg ((F.obj b).dividedPowers.dpow n) (x.property f))⟩
  else 0

/-- The component at `j` of the `n`th divided power of a section of the ideals. -/
lemma sectionsDpow_apply {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) (n : ℕ)
    (x : (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections)
    (hx : x ∈ sectionsIdeal F) (j : J) :
    (sectionsDpow F n x).1 j = (F.obj j).dividedPowers.dpow n (x.1 j) := by
  simp [sectionsDpow, hx]

private lemma sectionsEval_sectionsDpow {J : Type u} [Category.{u} J]
    {F : J ⥤ DividedPowerRing.{u}} (n : ℕ)
    {x : (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections}
    (hx : x ∈ sectionsIdeal F) (j : J) :
    sectionsEval F j (sectionsDpow F n x) =
      (F.obj j).dividedPowers.dpow n (sectionsEval F j x) :=
  sectionsDpow_apply F n x hx j

private lemma sectionsDpow_mem {J : Type u} [Category.{u} J]
    {F : J ⥤ DividedPowerRing.{u}} {n : ℕ} (hn : n ≠ 0)
    {x : (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections}
    (hx : x ∈ sectionsIdeal F) : sectionsDpow F n x ∈ sectionsIdeal F := fun j ↦ by
  rw [sectionsDpow_apply F n x hx j]
  exact (F.obj j).dividedPowers.dpow_mem hn (hx j)

/-- The divided power structure on `sectionsIdeal F`, computed in each component. -/
noncomputable def sectionsDividedPowers {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) : DividedPowers (sectionsIdeal F) where
  dpow := sectionsDpow F
  dpow_null hx := dite_eq_right hx
  dpow_zero hx := by
    refine sections_ext fun j ↦ ?_
    rw [sectionsEval_sectionsDpow 0 hx, map_one]
    exact (F.obj j).dividedPowers.dpow_zero (hx j)
  dpow_one hx := by
    refine sections_ext fun j ↦ ?_
    rw [sectionsEval_sectionsDpow 1 hx]
    exact (F.obj j).dividedPowers.dpow_one (hx j)
  dpow_mem hn hx := by exact sectionsDpow_mem hn hx
  dpow_add {n} _ _ hx hy := by
    refine sections_ext fun j ↦ ?_
    simp only [map_sum, map_mul, map_add, sectionsEval_sectionsDpow _ hx,
      sectionsEval_sectionsDpow _ hy, sectionsEval_sectionsDpow _ ((sectionsIdeal F).add_mem hx hy)]
    exact (F.obj j).dividedPowers.dpow_add (hx j) (hy j)
  dpow_mul {_ a _} hx := by
    refine sections_ext fun j ↦ ?_
    simp only [map_mul, map_pow, sectionsEval_sectionsDpow _ hx,
      sectionsEval_sectionsDpow _ ((sectionsIdeal F).mul_mem_left a hx)]
    exact (F.obj j).dividedPowers.dpow_mul (hx j)
  mul_dpow hx := by
    refine sections_ext fun j ↦ ?_
    simp only [map_mul, map_natCast, sectionsEval_sectionsDpow _ hx]
    exact (F.obj j).dividedPowers.mul_dpow (hx j)
  dpow_comp hn hx := by
    refine sections_ext fun j ↦ ?_
    simp only [map_mul, map_natCast, sectionsEval_sectionsDpow _ hx,
      sectionsEval_sectionsDpow _ (sectionsDpow_mem hn hx)]
    exact (F.obj j).dividedPowers.dpow_comp hn (hx j)

/-- The limit of a diagram of divided power rings: the sections of the underlying diagram of
commutative rings, with the ideal and the divided powers of sections. -/
noncomputable def limitObject {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) : DividedPowerRing.{u} where
  carrier := (F ⋙ DividedPowerRing.forget ⋙ CategoryTheory.forget CommRingCat).sections
  commRing := sectionsCommRing F
  ideal := sectionsIdeal F
  dividedPowers := sectionsDividedPowers F

/-- The projection from `limitObject F` to the value of `F` at an object `j`. -/
noncomputable def limitProjection {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) (j : J) : limitObject F ⟶ F.obj j :=
  DividedPowers.DPMorphism.mk' (f := (sectionsEval F j : limitObject F →+* F.obj j))
    ⟨Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ hx j,
      fun {n} a ha ↦ (sectionsDpow_apply F n a ha j).symm⟩

/-- The cone on `F` with vertex `limitObject F`, whose legs are the projections. -/
noncomputable def limitCone {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) : Cone F where
  pt := limitObject F
  π.app := limitProjection F
  π.naturality _ _ f := DividedPowers.DPMorphism.ext (funext fun x ↦ (x.property f).symm)

/-- The ring homomorphism to the ring of sections from the vertex of a cone on the underlying
diagram of commutative rings. -/
noncomputable def ringLimitLift {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) (c : Cone (F ⋙ DividedPowerRing.forget)) :
    c.pt →+* limitObject F where
  toFun x := ⟨fun j ↦ c.π.app j x, fun {_ b} f ↦
    congrArg (fun g : c.pt ⟶ (F ⋙ DividedPowerRing.forget).obj b ↦ g x) (c.w f)⟩
  map_one' := Subtype.ext (funext fun j ↦ (c.π.app j).hom.map_one)
  map_mul' x y := Subtype.ext (funext fun j ↦ (c.π.app j).hom.map_mul x y)
  map_zero' := Subtype.ext (funext fun j ↦ (c.π.app j).hom.map_zero)
  map_add' x y := Subtype.ext (funext fun j ↦ (c.π.app j).hom.map_add x y)

/-- The ring homomorphism from the vertex of a cone on `F` to `limitObject F`. -/
noncomputable def limitLiftRingHom {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) (c : Cone F) : c.pt →+* limitObject F :=
  ringLimitLift F (DividedPowerRing.forget.mapCone c)

/-- The morphism of divided power rings from the vertex of a cone on `F` to `limitObject F`. -/
noncomputable def limitLift {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) (c : Cone F) : c.pt ⟶ limitObject F :=
  have hmem {a : c.pt} (ha : a ∈ c.pt.ideal) : limitLiftRingHom F c a ∈ sectionsIdeal F :=
    fun k ↦ (c.π.app k).ideal_comp (Ideal.mem_map_of_mem _ ha)
  DividedPowers.DPMorphism.mk' (f := limitLiftRingHom F c)
    ⟨Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ hmem hx, fun {n} a ha ↦
      Subtype.ext (funext fun j ↦ (sectionsDpow_apply F n _ (hmem ha) j).trans
        ((c.π.app j).dpow_comp a ha))⟩

/-- `limitCone F` is a limit cone. -/
noncomputable def limitConeIsLimit {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) : IsLimit (limitCone F) where
  lift c := limitLift F c
  fac _ _ := DividedPowers.DPMorphism.ext (funext fun _ ↦ rfl)
  uniq c _ hm := DividedPowers.DPMorphism.ext (funext fun x ↦ Subtype.ext (funext fun j ↦
    congrArg (fun g : c.pt ⟶ F.obj j ↦ g x) (hm j)))

private noncomputable def ringConeIsLimit {J : Type u} [Category.{u} J]
    (F : J ⥤ DividedPowerRing.{u}) :
    IsLimit (DividedPowerRing.forget.mapCone (limitCone F)) where
  lift c := CommRingCat.ofHom (ringLimitLift F c)
  fac _ _ := rfl
  uniq c _ hm := CommRingCat.hom_ext (RingHom.ext fun x ↦ Subtype.ext (funext fun j ↦
    congrArg (fun g : c.pt ⟶ (F ⋙ DividedPowerRing.forget).obj j ↦ g x) (hm j)))

/-- The category of divided power rings has all small limits. -/
@[stacks 07GV "existence of limits"]
instance hasLimits : HasLimits DividedPowerRing.{u} where
  has_limits_of_shape _ _ :=
    { has_limit := fun F ↦ ⟨limitCone F, limitConeIsLimit F⟩ }

/-- Limits of divided power rings are computed on their underlying commutative rings. -/
@[stacks 07GV "agreement with limits of rings"]
noncomputable instance forgetPreservesLimits :
    PreservesLimits DividedPowerRing.forget.{u} where
  preservesLimitsOfShape {_ _} :=
    { preservesLimit := fun {F} ↦
        preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) (ringConeIsLimit F) }

end SmallLimits

end DividedPowerRing

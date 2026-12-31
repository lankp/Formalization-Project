/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealZeroLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The zero locus of a sheaf of ideals on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.idealZeroLocus`: the points of `X` at which a sheaf of ideals is not the
  structure sheaf; `AlgebraicGeometry.Space.idealUnitLocus` is its complement.
* `AlgebraicGeometry.Space.IsFiniteTypeQuasicoherentIdeal`: a sheaf of ideals is quasi-coherent and
  of finite type.
* `AlgebraicGeometry.Space.HasFiniteTypeQuasicoherentIdealZeroLocus`: the complement of a
  subfunctor is the zero locus of a quasi-coherent sheaf of ideals of finite type.

## Main results

* `AlgebraicGeometry.Space.isOpen_idealUnitLocus`: the unit locus is open.
* `AlgebraicGeometry.Space.mem_idealUnitLocus_iff_exists_over`: on a chart it is computed by the
  charts over it.

## Implementation notes

The zero locus is a set of points; the closed subspace is not constructed.

## References

* [Stacks Project, Tag 0855](https://stacks.math.columbia.edu/tag/0855)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace SheafOfModules.Submodule

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}

/-- A sheaf of ideals that is the structure sheaf on an object is so on every object below it. -/
theorem unit_obj_eq_top_of_map (I : (SheafOfModules.unit R).Submodule) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (h : I.obj X = ⊤) : I.obj Y = ⊤ := by
  refine eq_top_iff.2 fun s _ ↦ ?_
  have h1 : SheafOfModules.unitOf (1 : ToType (R.obj.obj X)) ∈ I.obj X :=
    h ▸ _root_.Submodule.mem_top
  have h2 : SheafOfModules.unitOf (1 : ToType (R.obj.obj Y)) ∈ I.obj Y := by
    have hm := I.map_mem f h1
    rwa [show ((SheafOfModules.unit R).val.map f)
        (SheafOfModules.unitOf (1 : ToType (R.obj.obj X))) =
        SheafOfModules.unitOf (1 : ToType (R.obj.obj Y)) from
      PresheafOfModules.unit_map_one R.obj f] at hm
  have h3 := _root_.Submodule.smul_mem (I.obj Y) (SheafOfModules.unitVal s) h2
  rwa [show SheafOfModules.unitVal s • SheafOfModules.unitOf (1 : ToType (R.obj.obj Y)) = s from
    mul_one (SheafOfModules.unitVal s)] at h3

end SheafOfModules.Submodule

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-! ### The zero locus of a sheaf of ideals -/

/-- The charts over an étale chart of `X` on which `ℐ` is the structure sheaf. -/
def unitSieve (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (P : SmallEtale B S hS X.1) : Sieve P where
  arrows Y _ := I.obj (op Y) = ⊤
  downward_closed hg k := SheafOfModules.Submodule.unit_obj_eq_top_of_map I k.op hg

/-- The points of `X` in the image of an étale chart on which the sheaf of ideals `ℐ ⊆ 𝒪_X` is
`𝒪_X`. -/
def idealUnitLocus (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule) :
    Set (points B S hS X.1) :=
  {x | ∃ V : SmallEtale B S hS X.1, I.obj (op V) = ⊤ ∧
    x ∈ Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.1.hom)}

/-- A point lies in the unit locus if and only if it is in the image of an étale chart on which the
sheaf of ideals is the structure sheaf. -/
theorem mem_idealUnitLocus_iff (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (x : points B S hS X.1) :
    x ∈ idealUnitLocus B S hS X I ↔
      ∃ V : SmallEtale B S hS X.1, I.obj (op V) = ⊤ ∧
        x ∈ Set.range (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.1.hom) :=
  Iff.rfl

/-- The unit locus of a sheaf of ideals is open. -/
theorem isOpen_idealUnitLocus (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule) :
    IsOpen (idealUnitLocus B S hS X I) := by
  have h : idealUnitLocus B S hS X I = ⋃ (V : SmallEtale B S hS X.1) (_ : I.obj (op V) = ⊤),
      Set.range (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.1.hom) := by
    ext x
    simp only [mem_idealUnitLocus_iff, Set.mem_iUnion, exists_prop]
  rw [h]
  exact isOpen_iUnion fun V ↦ isOpen_iUnion fun _ ↦
    (isOpenMap_pointsMap_of_presheafEtale B S hS V.1.hom V.property).isOpen_range

/-- A point of an étale chart `V` of `X` maps into the unit locus if and only if it is in the image
of an étale chart over `V` on which the sheaf of ideals is the structure sheaf. -/
theorem mem_idealUnitLocus_iff_exists_over (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (V : SmallEtale B S hS X.1)
    (y : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V))) :
    pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.1.hom y ∈
        idealUnitLocus B S hS X I ↔
      ∃ (W : SmallEtale B S hS X.1) (g : W ⟶ V), I.obj (op W) = ⊤ ∧
        y ∈ Set.range (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W))
          (yoneda.map ((SmallEtale.toOver B S hS X.1).map g))) := by
  constructor
  · rintro ⟨V', hV', y', hy'⟩
    have hrep : yoneda.relativelyRepresentable V'.1.hom := V'.property.rep
    have hqEtale : Etale ((BigFppfOver.toScheme B S hS).map (hrep.snd V.1.hom)) :=
      V'.property.property V.1.hom (hrep.fst V.1.hom) (hrep.snd V.1.hom)
        (hrep.isPullback V.1.hom)
    have hsq : IsPullback (yoneda.map (hrep.fst' V.1.hom)) (yoneda.map (hrep.snd V.1.hom))
        V'.1.hom V.1.hom := hrep.isPullback' V.1.hom
    let W : SmallEtale B S hS X.1 :=
      ⟨CostructuredArrow.mk (yoneda.map (hrep.snd V.1.hom) ≫ V.1.hom),
        etale_comp_of_scheme B S hS (hrep.snd V.1.hom) V.1.hom hqEtale V.property⟩
    refine ⟨W, ObjectProperty.homMk (CostructuredArrow.homMk (hrep.snd V.1.hom) rfl),
      SheafOfModules.Submodule.unit_obj_eq_top_of_map I
        (ObjectProperty.homMk (CostructuredArrow.homMk (hrep.fst' V.1.hom) hsq.w) : W ⟶ V').op hV',
      ?_⟩
    obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS hsq y' y hy'
    exact ⟨w, hw⟩
  · rintro ⟨W, g, hW, z, hz⟩
    refine ⟨W, hW, z, ?_⟩
    rw [← hz, ← pointsMap_comp_apply]
    exact congrArg (fun α ↦ pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) α z)
      (CostructuredArrow.w g.hom).symm

/-- The point set `|V(ℐ)|`: the points of `X` at which the sheaf of ideals `ℐ ⊆ 𝒪_X` is not `𝒪_X`.
-/
def idealZeroLocus (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule) :
    Set (points B S hS X.1) :=
  (idealUnitLocus B S hS X I)ᶜ

/-- A point lies in the zero locus if and only if it is in the image of no étale chart on which the
sheaf of ideals is the structure sheaf. -/
theorem mem_idealZeroLocus_iff (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (x : points B S hS X.1) :
    x ∈ idealZeroLocus B S hS X I ↔
      ∀ V : SmallEtale B S hS X.1, I.obj (op V) = ⊤ →
        x ∉ Set.range (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.1.hom) := by
  simp only [idealZeroLocus, Set.mem_compl_iff, mem_idealUnitLocus_iff, not_exists, not_and]

/-- A larger sheaf of ideals has a larger unit locus. -/
theorem idealUnitLocus_mono (X : AlgebraicSpaces B S hS)
    {I J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule} (hIJ : I ≤ J) :
    idealUnitLocus B S hS X I ⊆ idealUnitLocus B S hS X J := by
  rintro x ⟨V, hV, hx⟩
  exact ⟨V, top_le_iff.1 (hV.ge.trans (hIJ (op V))), hx⟩

/-- A larger sheaf of ideals has a smaller zero locus. -/
theorem idealZeroLocus_antitone (X : AlgebraicSpaces B S hS)
    {I J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule} (hIJ : I ≤ J) :
    idealZeroLocus B S hS X J ⊆ idealZeroLocus B S hS X I :=
  Set.compl_subset_compl.2 (idealUnitLocus_mono B S hS X hIJ)

/-! ### Quasi-coherent sheaves of ideals of finite type -/

/-- A sheaf of ideals `ℐ ⊆ 𝒪_X` is quasi-coherent and of finite type. -/
def IsFiniteTypeQuasicoherentIdeal (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule) : Prop :=
  I.toSheafOfModules.IsQuasicoherentOnSite ∧ I.toSheafOfModules.IsFiniteTypeOnSite

/-- Condition (3) of [Stacks, Tag 0855]: the complement of the points of a subfunctor `U` of `X` is
the zero locus of a quasi-coherent sheaf of ideals of finite type. -/
def HasFiniteTypeQuasicoherentIdealZeroLocus (X : AlgebraicSpaces B S hS)
    (U : Subfunctor X.1) : Prop :=
  ∃ I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule,
    IsFiniteTypeQuasicoherentIdeal B S hS X I ∧
      (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ = idealZeroLocus B S hS X I

end AlgebraicGeometry.Space

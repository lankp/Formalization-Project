/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Glueing/AlgebraicStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf

/-!
# Glueing sheaves of abelian groups

Let `X` be a space with an open covering `U i`.

## Main definitions

* `TopCat.Sheaf.AddLocalPresheaf`: a presheaf of abelian groups on an open subset.
* `TopCat.Sheaf.AddGlueData`: sheaves of abelian groups on the `U i` with isomorphisms on the
  intersections that satisfy the cocycle condition.
* `TopCat.Sheaf.AddGlueData.gluedAddPresheaf`: the sheaf of abelian groups on `X` given by this
  datum.

## Main results

* `TopCat.Sheaf.AddGlueData.gluedAddPresheaf_forget`: its sheaf of sets is that given by the datum
  of sheaves of sets.
* `TopCat.Sheaf.AddGlueData.gluedAddPresheaf_isSheaf`: it is a sheaf.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

/-- A presheaf of abelian groups on an open subset `U` of `X`, given by its sections over the open
subsets of `X` contained in `U`. -/
structure AddLocalPresheaf (X : TopCat.{u}) (U : Opens X) where
  /-- The abelian group of sections over an open `V` of `X` contained in `U`. -/
  obj : (V : Opens X) → V ≤ U → AddCommGrpCat.{u}
  /-- Restriction of sections along an inclusion `W ≤ V` of opens contained in `U`. -/
  map : ∀ {V W : Opens X} {hV : V ≤ U} (hWV : W ≤ V), obj V hV ⟶ obj W (hWV.trans hV)
  /-- Restricting along the identity is the identity. -/
  map_id : ∀ {V : Opens X} {hV : V ≤ U}, map (hV := hV) le_rfl = 𝟙 (obj V hV)
  /-- Restriction is compatible with composition of inclusions. -/
  map_map : ∀ {V W Z : Opens X} {hV : V ≤ U} (hWV : W ≤ V) (hZW : Z ≤ W),
      map (hV := hV) hWV ≫ map hZW = map (hZW.trans hWV)

namespace AddLocalPresheaf

variable {U : Opens X}

/-- The presheaf of sets of a presheaf of abelian groups on `U`. -/
def toLocalPresheaf (F : AddLocalPresheaf X U) : LocalPresheaf X U where
  obj V hV := ToType (F.obj V hV)
  map hWV s := F.map hWV s
  map_id s := by rw [F.map_id]; simp
  map_map hWV hZW s := by rw [← ConcreteCategory.comp_apply, F.map_map]

/-- The sections of the presheaf of sets are the elements of the groups of sections. -/
@[simp] theorem toLocalPresheaf_obj (F : AddLocalPresheaf X U) (V : Opens X) (hV : V ≤ U) :
    F.toLocalPresheaf.obj V hV = ToType (F.obj V hV) := rfl

/-- The restriction maps of the presheaf of sets are those of the presheaf of abelian groups. -/
@[simp] theorem toLocalPresheaf_map (F : AddLocalPresheaf X U) {V W : Opens X} {hV : V ≤ U}
    (hWV : W ≤ V) (s : ToType (F.obj V hV)) : F.toLocalPresheaf.map hWV s = F.map hWV s := rfl

end AddLocalPresheaf

/-- A glueing datum of sheaves of abelian groups: a sheaf on each `U i` and isomorphisms on the
intersections `U i ⊓ U j` that satisfy the cocycle condition. -/
structure AddGlueData (X : TopCat.{u}) {ι : Type u} (U : ι → Opens X) where
  /-- The sheaf of abelian groups on `U i`. -/
  sheaf : ∀ i, AddLocalPresheaf X (U i)
  /-- Each `sheaf i` satisfies the sheaf condition. -/
  isSheaf : ∀ i, (sheaf i).toLocalPresheaf.IsSheaf
  /-- The comparison isomorphism `φ i j` on sections over an open contained in both `U i` and
  `U j`. -/
  trans : ∀ (i j : ι) {V : Opens X} (hi : V ≤ U i) (hj : V ≤ U j),
      (sheaf i).obj V hi ≅ (sheaf j).obj V hj
  /-- The comparison isomorphisms commute with the restriction maps. -/
  trans_map : ∀ (i j : ι) {V W : Opens X} (hi : V ≤ U i) (hj : V ≤ U j) (hWV : W ≤ V),
      (sheaf i).map hWV ≫ (trans i j (hWV.trans hi) (hWV.trans hj)).hom
        = (trans i j hi hj).hom ≫ (sheaf j).map hWV
  /-- The cocycle condition `φ j k ∘ φ i j = φ i k`. -/
  trans_trans : ∀ (i j k : ι) {V : Opens X} (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k),
      (trans i j hi hj).hom ≫ (trans j k hj hk).hom = (trans i k hi hk).hom

namespace AddGlueData

variable {ι : Type u} {U : ι → Opens X} (D : AddGlueData X U)

/-- The glueing datum of sheaves of sets given by a glueing datum of sheaves of abelian groups. -/
def toGlueData : GlueData X U where
  sheaf i := (D.sheaf i).toLocalPresheaf
  isSheaf := D.isSheaf
  trans := fun i j {_V} hi hj ↦ (D.trans i j hi hj).addCommGroupIsoToAddEquiv.toEquiv
  trans_map := fun i j {_V _W} hi hj hWV s ↦
    congrFun (congrArg (fun f ↦ (ConcreteCategory.hom f : _ → _))
      (D.trans_map i j hi hj hWV)) s
  trans_trans := fun i j k {_V} hi hj hk s ↦
    congrFun (congrArg (fun f ↦ (ConcreteCategory.hom f : _ → _))
      (D.trans_trans i j k hi hj hk)) s

/-- The sheaves of the datum of sheaves of sets are the sheaves of sets of the `D.sheaf i`. -/
@[simp] theorem toGlueData_sheaf (i : ι) : D.toGlueData.sheaf i = (D.sheaf i).toLocalPresheaf := rfl

/-- The isomorphisms of the datum of sheaves of sets are those of `D`. -/
@[simp] theorem toGlueData_trans (i j : ι) {V : Opens X} (hi : V ≤ U i) (hj : V ≤ U j)
    (s : ToType ((D.sheaf i).obj V hi)) :
    D.toGlueData.trans i j hi hj s = (D.trans i j hi hj).hom s := rfl

/-- The sections over `W`: the subgroup of the product of the `D.sheaf i (W ⊓ U i)` of the
compatible families. -/
def sectionsAddSubgroup (W : Opens X) :
    AddSubgroup (∀ i, ToType ((D.sheaf i).obj (W ⊓ U i) inf_le_right)) where
  carrier := {s | ∀ i j : ι, (D.trans i j (V := W ⊓ U i ⊓ (W ⊓ U j))
        (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)).hom
        ((D.sheaf i).map (inf_le_left : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U i) (s i))
      = (D.sheaf j).map (inf_le_right : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U j) (s j)}
  zero_mem' := fun i j ↦ by simp
  add_mem' := fun hs ht i j ↦ by simp [hs i j, ht i j]
  neg_mem' := fun hs i j ↦ by simp [hs i j]

/-- The restriction from the product of the `D.sheaf i (W ⊓ U i)` to that for `W' ≤ W`. -/
def sectionsProdMap {W W' : Opens X} (h : W' ≤ W) :
    (∀ i, ToType ((D.sheaf i).obj (W ⊓ U i) inf_le_right)) →+
      ∀ i, ToType ((D.sheaf i).obj (W' ⊓ U i) inf_le_right) :=
  AddMonoidHom.mk' (fun s i ↦ (D.sheaf i).map (inf_le_inf_right (U i) h) (s i))
    fun _ _ ↦ funext fun _ ↦ by simp

/-- The restriction of sections from `W` to `W' ≤ W`, as a homomorphism of abelian groups. -/
def sectionsMapHom {W W' : Opens X} (h : W' ≤ W) :
    AddCommGrpCat.of (D.sectionsAddSubgroup W) ⟶ AddCommGrpCat.of (D.sectionsAddSubgroup W') :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (D.toGlueData.sectionsMap h) fun s t ↦
    Subtype.ext (map_add (D.sectionsProdMap h) s.1 t.1))

/-- The presheaf of abelian groups given by a glueing datum. -/
def gluedAddPresheaf : X.Presheaf AddCommGrpCat.{u} where
  obj W := AddCommGrpCat.of (D.sectionsAddSubgroup W.unop)
  map h := D.sectionsMapHom h.unop.le
  map_id W := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (funext fun i ↦ ?_)
    exact (D.sheaf i).toLocalPresheaf.map_id _
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (funext fun i ↦ ?_)
    exact ((D.sheaf i).toLocalPresheaf.map_map _ _ _).symm

/-- The presheaf of sets of the abelian presheaf given by `D` is that given by the datum of sheaves
of sets. -/
@[stacks 00AM]
theorem gluedAddPresheaf_forget :
    D.gluedAddPresheaf ⋙ CategoryTheory.forget AddCommGrpCat = D.toGlueData.gluedPresheaf := rfl

/-- The presheaf of abelian groups given by a glueing datum is a sheaf. -/
@[stacks 00AM, ega "0 4.1.7" "partial"]
theorem gluedAddPresheaf_isSheaf : D.gluedAddPresheaf.IsSheaf :=
  (Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget AddCommGrpCat) _).2
    (D.gluedAddPresheaf_forget ▸ D.toGlueData.gluedPresheaf_isSheaf)

end AddGlueData

end TopCat.Sheaf

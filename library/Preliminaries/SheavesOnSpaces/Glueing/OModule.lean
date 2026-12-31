/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Glueing/OModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Preliminaries.SheavesOnSpaces.Glueing.AlgebraicStructure

/-!
# Glueing sheaves of modules

Let `𝒪` be a presheaf of rings on a space `X` with open subsets `U i`.

## Main definitions

* `TopCat.Sheaf.OModuleLocalPresheaf`: a presheaf of `𝒪`-modules on an open subset.
* `TopCat.Sheaf.OModuleGlueData`: sheaves of `𝒪`-modules on the `U i` with isomorphisms on the
  intersections that satisfy the cocycle condition.
* `TopCat.Sheaf.OModuleGlueData.gluedPresheafOfModules`: the sheaf of `𝒪`-modules on `X` given by
  this datum.
* `TopCat.Sheaf.OModuleGlueData.sectionsLinearEquiv`: its restriction to `U i` is the given sheaf.

## Main results

* `TopCat.Sheaf.OModuleGlueData.isSheaf_gluedPresheafOfModules`: `gluedPresheafOfModules` is a
  sheaf.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}

/-- The restriction from `V` to `W` and then to `Z` is that from `V` to `Z`. -/
theorem map_homOfLE_op_map_homOfLE_op_apply (𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}) {V W Z : Opens X}
    (hWV : W ≤ V) (hZW : Z ≤ W) (r : 𝒪.obj (op V)) :
    𝒪.map (homOfLE hZW).op (𝒪.map (homOfLE hWV).op r)
      = 𝒪.map (homOfLE (hZW.trans hWV)).op r := by
  rw [← ConcreteCategory.comp_apply, ← 𝒪.map_comp,
    show (homOfLE hWV).op ≫ (homOfLE hZW).op = (homOfLE (hZW.trans hWV)).op from
      Subsingleton.elim _ _]

/-- The restriction from `V` to `V` is the identity. -/
theorem map_homOfLE_op_refl_apply (𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}) {V : Opens X}
    (h : V ≤ V) (r : 𝒪.obj (op V)) : 𝒪.map (homOfLE h).op r = r :=
  congr($(𝒪.map_id (op V)) r)

/-- A presheaf of `𝒪`-modules on an open subset `U` of `X`, given by its sections over the open
subsets of `X` contained in `U`. -/
structure OModuleLocalPresheaf {X : TopCat.{u}} (𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}) (U : Opens X) where
  /-- The `𝒪(V)`-module of sections over an open `V` of `X` contained in `U`. -/
  obj : (V : Opens X) → V ≤ U → ModuleCat.{u} (𝒪.obj (op V))
  /-- Restriction of sections along an inclusion `W ≤ V` of opens contained in `U`, semilinear
  along the restriction map `𝒪(V) → 𝒪(W)` of `𝒪`. -/
  map : ∀ {V W : Opens X} {hV : V ≤ U} (hWV : W ≤ V),
    obj V hV →ₛₗ[(𝒪.map (homOfLE hWV).op).hom] obj W (hWV.trans hV)
  /-- Restricting along the identity is the identity. -/
  map_id : ∀ {V : Opens X} {hV : V ≤ U} (s : obj V hV), map (hV := hV) le_rfl s = s
  /-- Restriction is compatible with composition of inclusions. -/
  map_map : ∀ {V W Z : Opens X} {hV : V ≤ U} (hWV : W ≤ V) (hZW : Z ≤ W) (s : obj V hV),
    map hZW (map hWV s) = map (hZW.trans hWV) s

namespace OModuleLocalPresheaf

variable {U : Opens X}

/-- The presheaf of abelian groups of a presheaf of modules on `U`. -/
def toAddLocalPresheaf (F : OModuleLocalPresheaf 𝒪 U) : AddLocalPresheaf X U where
  obj V hV := AddCommGrpCat.of (F.obj V hV)
  map hWV := AddCommGrpCat.ofHom (F.map hWV).toAddMonoidHom
  map_id := ConcreteCategory.hom_ext _ _ fun s ↦ F.map_id s
  map_map hWV hZW := ConcreteCategory.hom_ext _ _ fun s ↦ F.map_map hWV hZW s

/-- The sheaf condition for a presheaf of modules on `U`: its presheaf of sets is a sheaf. -/
def IsSheaf (F : OModuleLocalPresheaf 𝒪 U) : Prop :=
  F.toAddLocalPresheaf.toLocalPresheaf.IsSheaf

end OModuleLocalPresheaf

/-- A glueing datum of sheaves of `𝒪`-modules: a sheaf on each `U i` and isomorphisms on the
intersections `U i ⊓ U j` that satisfy the cocycle condition. -/
structure OModuleGlueData {X : TopCat.{u}} (𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}) {ι : Type u}
    (U : ι → Opens X) where
  /-- The sheaf of `𝒪`-modules on `U i`. -/
  sheaf : ∀ i, OModuleLocalPresheaf 𝒪 (U i)
  /-- Each `sheaf i` satisfies the sheaf condition. -/
  isSheaf : ∀ i, (sheaf i).IsSheaf
  /-- The comparison isomorphism `φ i j` of `𝒪(V)`-modules, on sections over an open `V`
  contained in both `U i` and `U j`. -/
  trans : ∀ (i j : ι) {V : Opens X} (hi : V ≤ U i) (hj : V ≤ U j),
    (sheaf i).obj V hi ≃ₗ[𝒪.obj (op V)] (sheaf j).obj V hj
  /-- The comparison isomorphisms commute with the restriction maps. -/
  trans_map : ∀ (i j : ι) {V W : Opens X} (hi : V ≤ U i) (hj : V ≤ U j) (hWV : W ≤ V)
      (s : (sheaf i).obj V hi),
    trans i j (hWV.trans hi) (hWV.trans hj) ((sheaf i).map hWV s)
      = (sheaf j).map hWV (trans i j hi hj s)
  /-- The cocycle condition `φ j k ∘ φ i j = φ i k`. -/
  trans_trans : ∀ (i j k : ι) {V : Opens X} (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k)
      (s : (sheaf i).obj V hi),
    trans j k hj hk (trans i j hi hj s) = trans i k hi hk s

namespace OModuleGlueData

variable {ι : Type u} {U : ι → Opens X} (D : OModuleGlueData 𝒪 U)

/-- The glueing datum of sheaves of abelian groups given by a glueing datum of sheaves of modules.
-/
def toAddGlueData : AddGlueData X U where
  sheaf i := (D.sheaf i).toAddLocalPresheaf
  isSheaf := D.isSheaf
  trans := fun i j {_V} hi hj ↦ (D.trans i j hi hj).toAddEquiv.toAddCommGrpIso
  trans_map := fun i j {_V _W} hi hj hWV ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact D.trans_map i j hi hj hWV s
  trans_trans := fun i j k {_V} hi hj hk ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
    rw [ConcreteCategory.comp_apply]
    exact D.trans_trans i j k hi hj hk s

/-- The sections over `V` of the abelian sheaf of `D.sheaf i` are an `𝒪(V)`-module. -/
instance moduleSheafObj (i : ι) (V : Opens X) (hV : V ≤ U i) :
    Module (𝒪.obj (op V)) ((D.toAddGlueData.sheaf i).obj V hV) :=
  inferInstanceAs (Module (𝒪.obj (op V)) ((D.sheaf i).obj V hV))

/-- The restriction maps of the abelian sheaf of `D.sheaf i` are semilinear. -/
theorem sheaf_map_smul (i : ι) {V W : Opens X} {hV : V ≤ U i} (hWV : W ≤ V) (r : 𝒪.obj (op V))
    (s : (D.toAddGlueData.sheaf i).obj V hV) :
    (D.toAddGlueData.sheaf i).map hWV (r • s)
      = 𝒪.map (homOfLE hWV).op r • (D.toAddGlueData.sheaf i).map hWV s :=
  map_smulₛₗ ((D.sheaf i).map (hV := hV) hWV) r s

/-- The restriction maps of the abelian sheaf of `D.sheaf i` are additive. -/
theorem sheaf_map_add (i : ι) {V W : Opens X} {hV : V ≤ U i} (hWV : W ≤ V)
    (s t : (D.toAddGlueData.sheaf i).obj V hV) :
    (D.toAddGlueData.sheaf i).map hWV (s + t)
      = (D.toAddGlueData.sheaf i).map hWV s + (D.toAddGlueData.sheaf i).map hWV t :=
  map_add ((D.sheaf i).map (hV := hV) hWV) s t

/-- The isomorphisms of the abelian sheaves are linear. -/
theorem trans_smul (i j : ι) {V : Opens X} (hi : V ≤ U i) (hj : V ≤ U j) (r : 𝒪.obj (op V))
    (s : (D.toAddGlueData.sheaf i).obj V hi) :
    (D.toAddGlueData.trans i j hi hj).hom (r • s)
      = r • (D.toAddGlueData.trans i j hi hj).hom s :=
  map_smul (D.trans i j hi hj) r s

/-- The multiple by `r ∈ 𝒪(W)` of a compatible family of sections over the `W ⊓ U i` is compatible.
-/
theorem smul_mem_sectionsAddSubgroup (W : Opens X) (r : 𝒪.obj (op W))
    {s : ∀ i, (D.toAddGlueData.sheaf i).obj (W ⊓ U i) inf_le_right}
    (hs : s ∈ D.toAddGlueData.sectionsAddSubgroup W) :
    (fun i ↦ 𝒪.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op r • s i)
      ∈ D.toAddGlueData.sectionsAddSubgroup W := by
  intro i j
  rw [D.sheaf_map_smul, D.sheaf_map_smul, map_homOfLE_op_map_homOfLE_op_apply,
    map_homOfLE_op_map_homOfLE_op_apply, D.trans_smul, hs i j]

/-- The sections over `W` of the glued abelian sheaf are an `𝒪(W)`-module. -/
noncomputable instance gluedModule (Y : (Opens X)ᵒᵖ) :
    Module (𝒪.obj Y) (D.toAddGlueData.gluedAddPresheaf.obj Y) where
  smul r s := ⟨fun i ↦ 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op r • s.1 i,
    D.smul_mem_sectionsAddSubgroup Y.unop r s.2⟩
  one_smul s := Subtype.ext (funext fun i ↦ by
    change 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op (1 : 𝒪.obj Y) • s.1 i = s.1 i
    rw [map_one, one_smul])
  mul_smul r₁ r₂ s := Subtype.ext (funext fun i ↦ by
    change 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op (r₁ * r₂) • s.1 i
      = 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op r₁
        • (𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op r₂ • s.1 i)
    rw [map_mul, mul_smul])
  smul_zero r := Subtype.ext (funext fun i ↦ by
    change 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op r
        • (0 : (D.toAddGlueData.sheaf i).obj (Y.unop ⊓ U i) inf_le_right) = 0
    rw [smul_zero])
  smul_add r s t := Subtype.ext (funext fun i ↦ by
    change 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op r • (s.1 i + t.1 i)
      = 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op r • s.1 i
        + 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op r • t.1 i
    rw [smul_add])
  add_smul r₁ r₂ s := Subtype.ext (funext fun i ↦ by
    change 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op (r₁ + r₂) • s.1 i
      = 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op r₁ • s.1 i
        + 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op r₂ • s.1 i
    rw [map_add, add_smul])
  zero_smul s := Subtype.ext (funext fun i ↦ by
    change 𝒪.map (homOfLE (inf_le_left : Y.unop ⊓ U i ≤ Y.unop)).op (0 : 𝒪.obj Y) • s.1 i = 0
    rw [map_zero, zero_smul])

/-- The restriction of the glued abelian sheaf from `W` to `W' ≤ W` is semilinear. -/
theorem gluedAddPresheaf_map_homOfLE_op_smul {W W' : Opens X} (h : W' ≤ W) (r : 𝒪.obj (op W))
    (m : D.toAddGlueData.gluedAddPresheaf.obj (op W)) :
    D.toAddGlueData.gluedAddPresheaf.map (homOfLE h).op (r • m)
      = 𝒪.map (homOfLE h).op r • D.toAddGlueData.gluedAddPresheaf.map (homOfLE h).op m := by
  refine Subtype.ext (funext fun i ↦ ?_)
  change (D.toAddGlueData.sheaf i).map (inf_le_inf_right (U i) h)
      (𝒪.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op r • m.1 i)
    = 𝒪.map (homOfLE (inf_le_left : W' ⊓ U i ≤ W')).op (𝒪.map (homOfLE h).op r)
      • (D.toAddGlueData.sheaf i).map (inf_le_inf_right (U i) h) (m.1 i)
  rw [D.sheaf_map_smul, map_homOfLE_op_map_homOfLE_op_apply,
    map_homOfLE_op_map_homOfLE_op_apply]

/-- The restriction maps of the glued abelian sheaf are semilinear. -/
theorem gluedAddPresheaf_map_smul ⦃Y Z : (Opens X)ᵒᵖ⦄ (g : Y ⟶ Z) (r : 𝒪.obj Y)
    (m : D.toAddGlueData.gluedAddPresheaf.obj Y) :
    D.toAddGlueData.gluedAddPresheaf.map g (r • m)
      = 𝒪.map g r • D.toAddGlueData.gluedAddPresheaf.map g m := by
  rw [show g = (homOfLE (Quiver.Hom.unop g).le).op from Subsingleton.elim _ _]
  exact D.gluedAddPresheaf_map_homOfLE_op_smul (Quiver.Hom.unop g).le r m

/-- The presheaf of `𝒪`-modules given by a glueing datum. -/
@[stacks 00AM "sheaves of O-modules"]
noncomputable def gluedPresheafOfModules : PresheafOfModules.{u} 𝒪 :=
  PresheafOfModules.ofPresheaf D.toAddGlueData.gluedAddPresheaf D.gluedAddPresheaf_map_smul

/-- The abelian presheaf of the glued presheaf of modules is the glued abelian presheaf. -/
@[simp] theorem gluedPresheafOfModules_presheaf :
    D.gluedPresheafOfModules.presheaf = D.toAddGlueData.gluedAddPresheaf := rfl

/-- The presheaf of `𝒪`-modules given by a glueing datum is a sheaf. -/
@[stacks 00AM "sheaves of O-modules"]
theorem isSheaf_gluedPresheafOfModules :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      D.gluedPresheafOfModules.presheaf :=
  D.toAddGlueData.gluedAddPresheaf_isSheaf

/-- The sections of the glued sheaf over `V ≤ U i` are those of `D.sheaf i`, as `𝒪(V)`-modules. -/
noncomputable def sectionsLinearEquiv (i : ι) {V : Opens X} (hV : V ≤ U i) :
    D.gluedPresheafOfModules.obj (op V) ≃ₗ[𝒪.obj (op V)]
      (D.toAddGlueData.sheaf i).obj V hV where
  toFun := D.toAddGlueData.toGlueData.sectionsEquiv i hV
  invFun := (D.toAddGlueData.toGlueData.sectionsEquiv i hV).symm
  left_inv := (D.toAddGlueData.toGlueData.sectionsEquiv i hV).left_inv
  right_inv := (D.toAddGlueData.toGlueData.sectionsEquiv i hV).right_inv
  map_add' s t := D.sheaf_map_add i (le_inf le_rfl hV) (s.1 i) (t.1 i)
  map_smul' r s := by
    change (D.toAddGlueData.sheaf i).map (le_inf le_rfl hV)
        (𝒪.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op r • s.1 i)
      = r • (D.toAddGlueData.sheaf i).map (le_inf le_rfl hV) (s.1 i)
    rw [D.sheaf_map_smul, map_homOfLE_op_map_homOfLE_op_apply, map_homOfLE_op_refl_apply]

end OModuleGlueData

end TopCat.Sheaf

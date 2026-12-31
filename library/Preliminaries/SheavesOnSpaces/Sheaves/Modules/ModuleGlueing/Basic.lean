/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.OModule

/-!
# Glueing sheaves of modules on a space and on a scheme

Let `O` be a sheaf of rings on a space `X` with open subsets `U i`.

## Main definitions

* `DCAG.SheafOfModules.OModuleGlueData`: sheaves of `O`-modules on the `U i` with isomorphisms on
  the intersections that satisfy the cocycle condition.
* `DCAG.SheafOfModules.OModuleGlueData.glued`: the sheaf of `O`-modules on `X` given by this datum.
* `DCAG.SheafOfModules.OModuleGlueData.chartIso`: its restriction to `U i` is the given sheaf.
* `DCAG.SheafOfModules.ModulesGlueData`: the same for open immersions `f i : Y i ⟶ S` of schemes
  and sheaves of modules on the `Y i`.
* `DCAG.SheafOfModules.ModulesGlueData.chartIso`: the restriction of the glued sheaf to `Y i` is
  the given sheaf.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}}

/-- A presheaf of `O`-modules on an open subset `U` of `X`, given by its sections over the open
subsets of `X` contained in `U`. -/
structure OModuleLocalPresheaf (O : TopCat.Sheaf RingCat.{u} X) (U : Opens X) where
  /-- The module of sections over an open `V` of `X` contained in `U`. -/
  obj : (V : Opens X) → V ≤ U → ModuleCat.{u} (O.obj.obj (op V))
  /-- Restriction of sections along an inclusion `W ≤ V` of opens contained in `U`, semilinear
  over restriction of functions from `V` to `W`. -/
  map : ∀ {V W : Opens X} {hV : V ≤ U} (hWV : W ≤ V),
    obj V hV →ₛₗ[(O.obj.map (homOfLE hWV).op).hom] obj W (hWV.trans hV)
  /-- Restricting along the identity is the identity. -/
  map_id : ∀ {V : Opens X} {hV : V ≤ U} (s : obj V hV), map (hV := hV) le_rfl s = s
  /-- Restriction is compatible with composition of inclusions. -/
  map_map : ∀ {V W Z : Opens X} {hV : V ≤ U} (hWV : W ≤ V) (hZW : Z ≤ W) (s : obj V hV),
    map hZW (map hWV s) = map (hZW.trans hWV) s

namespace OModuleLocalPresheaf

variable {O : TopCat.Sheaf RingCat.{u} X} {U : Opens X}

/-- The presheaf of sets of a presheaf of modules on `U`. -/
def toLocalPresheaf (F : OModuleLocalPresheaf O U) : TopCat.Sheaf.LocalPresheaf X U where
  obj V hV := ToType (F.obj V hV)
  map hWV s := F.map hWV s
  map_id := F.map_id
  map_map := F.map_map

/-- The sections of the presheaf of sets are the elements of the modules of sections. -/
@[simp] theorem toLocalPresheaf_obj (F : OModuleLocalPresheaf O U) (V : Opens X) (hV : V ≤ U) :
    F.toLocalPresheaf.obj V hV = ToType (F.obj V hV) := rfl

/-- The restriction maps of the presheaf of sets are those of the presheaf of modules. -/
@[simp] theorem toLocalPresheaf_map (F : OModuleLocalPresheaf O U) {V W : Opens X} {hV : V ≤ U}
    (hWV : W ≤ V) (s : ToType (F.obj V hV)) : F.toLocalPresheaf.map hWV s = F.map hWV s := rfl

/-- The restriction of a sheaf of `O`-modules on `X` to `U`. -/
noncomputable def ofSheafOfModules (N : _root_.SheafOfModules.{u} O) (U : Opens X) :
    OModuleLocalPresheaf O U where
  obj V _ := N.val.obj (op V)
  map hWV := N.val.restrictₛₗ (homOfLE hWV).op
  map_id s := by
    rw [PresheafOfModules.restrictₛₗ_apply,
      show (homOfLE (le_refl _) : _ ⟶ _).op = 𝟙 _ from Subsingleton.elim _ _, N.val.map_id]
    rfl
  map_map hWV hZW s := by
    rw [PresheafOfModules.restrictₛₗ_apply, PresheafOfModules.restrictₛₗ_apply,
      PresheafOfModules.restrictₛₗ_apply, ← PresheafOfModules.map_comp_apply,
      show (homOfLE hWV).op ≫ (homOfLE hZW).op = (homOfLE (hZW.trans hWV)).op from
        Subsingleton.elim _ _]

/-- The sections of the restriction of `N` to `U` are those of `N`. -/
@[simp] theorem ofSheafOfModules_obj (N : _root_.SheafOfModules.{u} O) (U : Opens X)
    (V : Opens X) (hV : V ≤ U) : (ofSheafOfModules N U).obj V hV = N.val.obj (op V) := rfl

/-- The restriction of a sheaf of `O`-modules to `U` is a sheaf. -/
theorem isSheaf_ofSheafOfModules (N : _root_.SheafOfModules.{u} O) (U : Opens X) :
    (ofSheafOfModules N U).toLocalPresheaf.IsSheaf :=
  TopCat.Presheaf.isSheaf_toLocalPresheaf
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget AddCommGrpCat)
      N.val.presheaf).mp N.isSheaf) U

end OModuleLocalPresheaf

/-- A glueing datum of sheaves of `O`-modules: a sheaf on each `U i` and isomorphisms on the
intersections `U i ⊓ U j` that satisfy the cocycle condition. -/
structure OModuleGlueData (O : TopCat.Sheaf RingCat.{u} X) {ι : Type u} (U : ι → Opens X) where
  /-- The sheaf of `O|_{U i}`-modules on `U i`. -/
  sheaf : ∀ i, OModuleLocalPresheaf O (U i)
  /-- Each `sheaf i` satisfies the sheaf condition. -/
  isSheaf : ∀ i, (sheaf i).toLocalPresheaf.IsSheaf
  /-- The comparison isomorphism `φ i j` on sections over an open contained in both `U i` and
  `U j`, linear over the functions on that open. -/
  trans : ∀ (i j : ι) {V : Opens X} (hi : V ≤ U i) (hj : V ≤ U j),
    (sheaf i).obj V hi ≃ₗ[O.obj.obj (op V)] (sheaf j).obj V hj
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

variable {O : TopCat.Sheaf RingCat.{u} X} {ι : Type u} {U : ι → Opens X}

/-- The glueing datum of sheaves of sets given by a glueing datum of sheaves of modules. -/
def toGlueData (D : OModuleGlueData O U) : TopCat.Sheaf.GlueData X U where
  sheaf i := (D.sheaf i).toLocalPresheaf
  isSheaf := D.isSheaf
  trans := fun i j {_V} hi hj ↦ (D.trans i j hi hj).toEquiv
  trans_map := fun i j {_V _W} hi hj hWV s ↦ D.trans_map i j hi hj hWV s
  trans_trans := fun i j k {_V} hi hj hk s ↦ D.trans_trans i j k hi hj hk s

/-- The sheaves of the datum of sheaves of sets are the sheaves of sets of the `D.sheaf i`. -/
@[simp] theorem toGlueData_sheaf (D : OModuleGlueData O U) (i : ι) :
    D.toGlueData.sheaf i = (D.sheaf i).toLocalPresheaf := rfl

/-- The glueing datum given by sheaves of `O`-modules `N i` on `X` and isomorphisms of `N i` and `N
j` on `U i ⊓ U j`. -/
noncomputable def ofModules (N : ι → _root_.SheafOfModules.{u} O)
    (trans : ∀ (i j : ι) {V : Opens X} (_hi : V ≤ U i) (_hj : V ≤ U j),
      (N i).val.obj (op V) ≃ₗ[ToType (O.obj.obj (op V))] (N j).val.obj (op V))
    (trans_map : ∀ (i j : ι) {V W : Opens X} (hi : V ≤ U i) (hj : V ≤ U j) (hWV : W ≤ V)
      (s : ToType ((N i).val.obj (op V))),
      trans i j (hWV.trans hi) (hWV.trans hj) ((N i).val.map (homOfLE hWV).op s)
        = (N j).val.map (homOfLE hWV).op (trans i j hi hj s))
    (trans_trans : ∀ (i j k : ι) {V : Opens X} (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k)
      (s : ToType ((N i).val.obj (op V))),
      trans j k hj hk (trans i j hi hj s) = trans i k hi hk s) :
    OModuleGlueData O U where
  sheaf i := OModuleLocalPresheaf.ofSheafOfModules (N i) (U i)
  isSheaf i := OModuleLocalPresheaf.isSheaf_ofSheafOfModules (N i) (U i)
  trans := trans
  trans_map := trans_map
  trans_trans := trans_trans

/-- The sheaves of the datum `ofModules N` are the restrictions of the `N i`. -/
@[simp] theorem ofModules_sheaf (N : ι → _root_.SheafOfModules.{u} O) (t tm tt) (i : ι) :
    (ofModules (U := U) N t tm tt).sheaf i
      = OModuleLocalPresheaf.ofSheafOfModules (N i) (U i) := rfl

/-- The product of the `D.sheaf i (W ⊓ U i)` is an `O(W)`-module. -/
@[instance_reducible]
noncomputable def sectionsProductModule (D : OModuleGlueData O U) (W : Opens X) :
    Module (ToType (O.obj.obj (op W)))
      (∀ i, ToType ((D.sheaf i).obj (W ⊓ U i) inf_le_right)) := by
  letI : ∀ i : ι, Module (ToType (O.obj.obj (op W)))
      (ToType ((D.sheaf i).obj (W ⊓ U i) inf_le_right)) := fun i ↦
    Module.compHom _ (O.obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op).hom
  exact Pi.module ι (fun i ↦ ToType ((D.sheaf i).obj (W ⊓ U i) inf_le_right))
    (ToType (O.obj.obj (op W)))

attribute [local instance] sectionsProductModule

/-- The restriction to `Z` of the product of a section over `W ⊓ U k` with a function on `W` is the
product of the restrictions. -/
theorem map_smul_res (D : OModuleGlueData O U) {W : Opens X} (r : ToType (O.obj.obj (op W)))
    (k : ι) {Z : Opens X} (hk : Z ≤ W ⊓ U k)
    (t : ToType ((D.sheaf k).obj (W ⊓ U k) inf_le_right)) :
    (D.sheaf k).map hk (O.obj.map (homOfLE (inf_le_left : W ⊓ U k ≤ W)).op r • t)
      = O.obj.map (homOfLE (hk.trans (inf_le_left : W ⊓ U k ≤ W))).op r •
        (D.sheaf k).map hk t := by
  rw [map_smulₛₗ, TopCat.Sheaf.map_homOfLE_op_map_homOfLE_op_apply]

/-- The sections over `W`: the submodule of the product of the `D.sheaf i (W ⊓ U i)` of the
compatible families. -/
def sectionsSubmodule (D : OModuleGlueData O U) (W : Opens X) :
    Submodule (ToType (O.obj.obj (op W)))
      (∀ i, ToType ((D.sheaf i).obj (W ⊓ U i) inf_le_right)) where
  carrier := {s | ∀ i j : ι, D.trans i j (V := W ⊓ U i ⊓ (W ⊓ U j))
        (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
        ((D.sheaf i).map (inf_le_left : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U i) (s i))
      = (D.sheaf j).map (inf_le_right : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U j) (s j)}
  zero_mem' := fun i j ↦ by simp
  add_mem' := fun hs ht i j ↦ by simp [map_add, hs i j, ht i j]
  smul_mem' := fun r s hs i j ↦ by
    change D.trans i j (V := W ⊓ U i ⊓ (W ⊓ U j))
        (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
        ((D.sheaf i).map (inf_le_left : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U i)
          (O.obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op r • s i))
      = (D.sheaf j).map (inf_le_right : W ⊓ U i ⊓ (W ⊓ U j) ≤ W ⊓ U j)
          (O.obj.map (homOfLE (inf_le_left : W ⊓ U j ≤ W)).op r • s j)
    rw [D.map_smul_res r i inf_le_left (s i), D.map_smul_res r j inf_le_right (s j),
      map_smul, hs i j]

/-- The restriction from the product of the `D.sheaf i (W ⊓ U i)` to that for `W' ≤ W`. -/
def sectionsProdMap (D : OModuleGlueData O U) {W W' : Opens X} (h : W' ≤ W) :
    (∀ i, ToType ((D.sheaf i).obj (W ⊓ U i) inf_le_right)) →ₛₗ[(O.obj.map (homOfLE h).op).hom]
      (∀ i, ToType ((D.sheaf i).obj (W' ⊓ U i) inf_le_right)) where
  toFun s i := (D.sheaf i).map (inf_le_inf_right (U i) h) (s i)
  map_add' _ _ := funext fun i ↦ map_add ((D.sheaf i).map _) _ _
  map_smul' r s := funext fun i ↦ by
    change (D.sheaf i).map (inf_le_inf_right (U i) h)
        (O.obj.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op r • s i)
      = O.obj.map (homOfLE (inf_le_left : W' ⊓ U i ≤ W')).op
          (O.obj.map (homOfLE h).op r) • (D.sheaf i).map (inf_le_inf_right (U i) h) (s i)
    rw [D.map_smul_res r i (inf_le_inf_right (U i) h) (s i),
      TopCat.Sheaf.map_homOfLE_op_map_homOfLE_op_apply]

/-- The restriction of sections of the glued sheaf from `W` to `W' ≤ W`. -/
def sectionsMap (D : OModuleGlueData O U) {W W' : Opens X} (h : W' ≤ W)
    (s : D.sectionsSubmodule W) : D.sectionsSubmodule W' :=
  D.toGlueData.sectionsMap h s

/-- The components of the restriction of a section are the restrictions of its components. -/
@[simp] theorem sectionsMap_val (D : OModuleGlueData O U) {W W' : Opens X} (h : W' ≤ W)
    (s : D.sectionsSubmodule W) (i : ι) :
    (D.sectionsMap h s).1 i = (D.sheaf i).map (inf_le_inf_right (U i) h) (s.1 i) := rfl

/-- The restriction of sections of the glued sheaf from `W` to `W' ≤ W`, as a semilinear map. -/
def sectionsSemilinearMap (D : OModuleGlueData O U) {W W' : Opens X} (h : W' ≤ W) :
    ModuleCat.of (ToType (O.obj.obj (op W))) (D.sectionsSubmodule W)
      →ₛₗ[(O.obj.map (homOfLE h).op).hom]
      ModuleCat.of (ToType (O.obj.obj (op W'))) (D.sectionsSubmodule W') where
  toFun := D.sectionsMap h
  map_add' s t := Subtype.ext (map_add (D.sectionsProdMap h) s.1 t.1)
  map_smul' r s := Subtype.ext ((D.sectionsProdMap h).map_smulₛₗ r s.1)

/-- The presheaf of `O`-modules given by a glueing datum. -/
noncomputable def gluedPresheafOfModules (D : OModuleGlueData O U) :
    PresheafOfModules.{u} O.obj where
  obj W := ModuleCat.of (ToType (O.obj.obj W)) (D.sectionsSubmodule W.unop)
  map f := ModuleCat.semilinearMapAddEquiv _ _ _ (D.sectionsSemilinearMap f.unop.le)
  map_id W := by
    refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ Subtype.ext (funext fun i ↦ ?_))
    exact (D.sheaf i).toLocalPresheaf.map_id _
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ Subtype.ext (funext fun i ↦ ?_))
    exact ((D.sheaf i).toLocalPresheaf.map_map _ _ _).symm

/-- The presheaf of sets of the presheaf of modules given by `D` is that given by the datum of
sheaves of sets. -/
@[stacks 00AM "for modules, the underlying presheaf of sets"]
theorem gluedPresheafOfModules_forget (D : OModuleGlueData O U) :
    D.gluedPresheafOfModules.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
      = D.toGlueData.gluedPresheaf := rfl

/-- The presheaf of `O`-modules given by a glueing datum is a sheaf. -/
@[stacks 00AM "for modules, the sheaf condition"]
theorem gluedPresheafOfModules_isSheaf (D : OModuleGlueData O U) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) D.gluedPresheafOfModules.presheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget AddCommGrpCat)
      D.gluedPresheafOfModules.presheaf).mpr
    (D.gluedPresheafOfModules_forget ▸ D.toGlueData.gluedPresheaf_isSheaf)

/-- The sheaf of `O`-modules on `X` given by a glueing datum. -/
@[stacks 00AM "for modules, the glued sheaf"]
noncomputable def glued (D : OModuleGlueData O U) : _root_.SheafOfModules.{u} O :=
  ⟨D.gluedPresheafOfModules, D.gluedPresheafOfModules_isSheaf⟩

/-- The sections of the glued sheaf over `W` are the compatible families. -/
@[simp] theorem glued_obj (D : OModuleGlueData O U) (W : Opens X) :
    D.glued.val.obj (op W) = ModuleCat.of (ToType (O.obj.obj (op W)))
      (D.sectionsSubmodule W) := rfl

/-- The sections of the glued sheaf over `V ≤ U i` are those of `D.sheaf i`, as `O(V)`-modules. -/
noncomputable def chartLinearEquiv (D : OModuleGlueData O U) (i : ι) {V : Opens X}
    (hV : V ≤ U i) :
    D.sectionsSubmodule V ≃ₗ[ToType (O.obj.obj (op V))] (D.sheaf i).obj V hV where
  __ := D.toGlueData.sectionsEquiv i hV
  map_add' _ _ := map_add ((D.sheaf i).map (le_inf le_rfl hV)) _ _
  map_smul' r s :=
    (D.map_smul_res r i (le_inf le_rfl hV) (s.1 i)).trans
      (congrArg (· • _) (TopCat.Sheaf.map_homOfLE_op_refl_apply O.obj le_rfl r))

/-- The isomorphism `chartLinearEquiv i` sends a section to its component `i`. -/
@[simp] theorem chartLinearEquiv_apply (D : OModuleGlueData O U) (i : ι) {V : Opens X}
    (hV : V ≤ U i) (s : D.sectionsSubmodule V) :
    D.chartLinearEquiv i hV s = (D.sheaf i).map (le_inf le_rfl hV) (s.1 i) := rfl

/-- The isomorphism `chartLinearEquiv i` is compatible with restriction. -/
@[stacks 00AM "for modules, the isomorphisms"]
theorem chartLinearEquiv_restrict (D : OModuleGlueData O U) (i : ι) {V W : Opens X}
    (hV : V ≤ U i) (h : W ≤ V) (s : D.sectionsSubmodule V) :
    D.chartLinearEquiv i (h.trans hV) (D.sectionsMap h s)
      = (D.sheaf i).map h (D.chartLinearEquiv i hV s) :=
  D.toGlueData.sectionsEquiv_map i hV h s

/-- The isomorphisms `chartLinearEquiv i` and `chartLinearEquiv j` differ by the isomorphism
`D.trans i j`. -/
@[stacks 00AM "for modules, compatibility"]
theorem trans_chartLinearEquiv (D : OModuleGlueData O U) (i j : ι) {V : Opens X} (hi : V ≤ U i)
    (hj : V ≤ U j) (s : D.sectionsSubmodule V) :
    D.trans i j hi hj (D.chartLinearEquiv i hi s) = D.chartLinearEquiv j hj s :=
  D.toGlueData.trans_sectionsEquiv i j hi hj s

/-- The sections of the glued sheaf over `V ≤ U i` are those of `D.sheaf i`, as an isomorphism of
modules. -/
noncomputable def chartIso (D : OModuleGlueData O U) (i : ι) {V : Opens X} (hV : V ≤ U i) :
    D.glued.val.obj (op V) ≅ (D.sheaf i).obj V hV :=
  (D.chartLinearEquiv i hV).toModuleIso

end OModuleGlueData

section Scheme

open AlgebraicGeometry

variable {S : Scheme.{u}} {ι : Type u} {U : ι → S.Opens}

namespace OModuleGlueData

/-- The glued sheaf, as a sheaf of modules on a scheme. It is an abbreviation, so that it is
`D.glued`. -/
noncomputable abbrev gluedModules (D : OModuleGlueData S.ringCatSheaf U) : S.Modules := D.glued

end OModuleGlueData

/-- The sections over `V` of `f_* M`, for a sheaf of modules `M` on a scheme over `S`. It is an
abbreviation, so that they have the restriction maps of `f_* M`. -/
noncomputable abbrev openSections {Y : Scheme.{u}} (f : Y ⟶ S) (M : Y.Modules) (V : S.Opens) :
    ModuleCat.{u} (ToType (S.ringCatSheaf.obj.obj (op V))) :=
  ((Scheme.Modules.pushforward f).obj M).val.obj (op V)

/-- A glueing datum of sheaves of modules for open immersions `f i : Y i ⟶ S`: a sheaf on each `Y i`
and isomorphisms on the intersections of the images that satisfy the cocycle condition. -/
@[ega "0 3.3.1" "special case"]
structure ModulesGlueData (S : Scheme.{u}) {ι : Type u} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ S) [∀ i, IsOpenImmersion (f i)] where
  /-- The sheaf of modules on the `i`-th chart. -/
  mod : ∀ i, (Y i).Modules
  /-- The comparison isomorphism `φ i j` on sections over an open contained in the images of
  both the `i`-th and the `j`-th chart, linear over the functions on that open. -/
  trans : ∀ (i j : ι) {V : S.Opens} (_hi : V ≤ (f i).opensRange) (_hj : V ≤ (f j).opensRange),
    openSections (f i) (mod i) V ≃ₗ[ToType (S.ringCatSheaf.obj.obj (op V))]
      openSections (f j) (mod j) V
  /-- The comparison isomorphisms commute with the restriction maps. -/
  trans_map : ∀ (i j : ι) {V W : S.Opens} (hi : V ≤ (f i).opensRange)
      (hj : V ≤ (f j).opensRange) (hWV : W ≤ V)
      (s : ToType (openSections (f i) (mod i) V)),
    trans i j (hWV.trans hi) (hWV.trans hj)
        (((Scheme.Modules.pushforward (f i)).obj (mod i)).val.map (homOfLE hWV).op s)
      = ((Scheme.Modules.pushforward (f j)).obj (mod j)).val.map (homOfLE hWV).op
          (trans i j hi hj s)
  /-- The cocycle condition `φ j k ∘ φ i j = φ i k`. -/
  trans_trans : ∀ (i j k : ι) {V : S.Opens} (hi : V ≤ (f i).opensRange)
      (hj : V ≤ (f j).opensRange) (hk : V ≤ (f k).opensRange)
      (s : ToType (openSections (f i) (mod i) V)),
    trans j k hj hk (trans i j hi hj s) = trans i k hi hk s

namespace ModulesGlueData

variable {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ S} [∀ i, IsOpenImmersion (f i)]

/-- The glueing datum of the pushforwards `(f i)_* (D.mod i)` on the images of the `f i`. -/
noncomputable def toOModuleGlueData (D : ModulesGlueData S f) :
    OModuleGlueData S.ringCatSheaf (fun i ↦ (f i).opensRange) :=
  OModuleGlueData.ofModules (fun i ↦ (Scheme.Modules.pushforward (f i)).obj (D.mod i))
    D.trans D.trans_map D.trans_trans

/-- The sheaf of modules on `S` given by a glueing datum. It is an abbreviation, so that it has the
isomorphisms of `OModuleGlueData.glued`. -/
@[stacks 00AM "on a scheme, the sheaf"]
noncomputable abbrev glued (D : ModulesGlueData S f) : S.Modules :=
  D.toOModuleGlueData.gluedModules

/-- The restriction of the glued sheaf to `Y i` is `D.mod i`. -/
@[stacks 00AM "on a scheme, the isomorphisms"]
noncomputable def chartIso (D : ModulesGlueData S f) (i : ι) :
    D.glued.restrict (f i) ≅ D.mod i := by
  refine Iso.trans ?_ ((Scheme.Modules.restrictFunctorAdjCounitIso (f i)).app (D.mod i))
  refine Scheme.Modules.fullyFaithfulToPresheafOfModules.preimageIso
    (PresheafOfModules.isoMk (fun V ↦ ?_) ?_)
  · exact (ModuleCat.restrictScalars (((f i).appIso V.unop).inv).hom).mapIso
      (D.toOModuleGlueData.chartIso i ((f i).image_le_opensRange V.unop))
  · intro V W g
    refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
    exact D.toOModuleGlueData.chartLinearEquiv_restrict i
      ((f i).image_le_opensRange V.unop) (Scheme.Hom.image_mono _ (leOfHom g.unop)) s

/-- The sections of the glued sheaf over an open subset `V` of the image of `f i` are those of
`D.mod i` over the preimage of `V`. -/
noncomputable def chartSectionsIso (D : ModulesGlueData S f) (i : ι) {V : S.Opens}
    (hV : V ≤ (f i).opensRange) : D.glued.val.obj (op V) ≅ openSections (f i) (D.mod i) V :=
  D.toOModuleGlueData.chartIso i hV

/-- The isomorphism `chartSectionsIso i` is compatible with restriction. -/
theorem chartSectionsIso_restrict (D : ModulesGlueData S f) (i : ι) {V W : S.Opens}
    (hV : V ≤ (f i).opensRange) (hWV : W ≤ V) (x : ToType (D.glued.val.obj (op V))) :
    (D.chartSectionsIso i (hWV.trans hV)).hom (D.glued.val.restrictₛₗ (homOfLE hWV).op x)
      = ((Scheme.Modules.pushforward (f i)).obj (D.mod i)).val.restrictₛₗ (homOfLE hWV).op
          ((D.chartSectionsIso i hV).hom x) :=
  D.toOModuleGlueData.chartLinearEquiv_restrict i hV hWV x

/-- The isomorphisms `chartSectionsIso i` and `chartSectionsIso j` differ by the isomorphism
`D.trans i j`. -/
@[stacks 00AM "on a scheme, compatibility"]
theorem trans_chartSectionsIso (D : ModulesGlueData S f) (i j : ι) {V : S.Opens}
    (hi : V ≤ (f i).opensRange) (hj : V ≤ (f j).opensRange)
    (x : ToType (D.glued.val.obj (op V))) :
    D.trans i j hi hj ((D.chartSectionsIso i hi).hom x) = (D.chartSectionsIso j hj).hom x :=
  D.toOModuleGlueData.trans_chartLinearEquiv i j hi hj x

end ModulesGlueData

end Scheme

end DCAG.SheafOfModules

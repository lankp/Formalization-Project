/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Basis/ModuleHomOnBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Basis.ModuleRestriction

/-!
# Morphisms of sheaves of modules given on a basis

Let `F` and `G` be sheaves of modules on a space `X`.

## Main definitions

* `DCAG.BasisRestriction.moduleSheafHomOfBasisData`: the morphism `F ⟶ G` given by compatible maps
  `F(V) ⟶ G(V)` for the members `V` of a basis.
* `DCAG.BasisRestriction.moduleSheafHomOfSectionHomOnBasis`: the same for a basis `U a` given as a
  family.

## Main results

* `DCAG.BasisRestriction.moduleSheafSection_ext_onBasis`: two sections are equal if their
  restrictions to the members of a basis are.

## References

* [Stacks Project, Tag 009U](https://stacks.math.columbia.edu/tag/009U)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace DCAG.BasisRestriction

universe u

attribute [local instance_reducible] TopCat.Sheaf
attribute [local implicit_reducible] PresheafOfModules.presheaf SheafOfModules.toSheaf

variable {X : TopCat.{u}} {𝒪 : TopCat.Sheaf RingCat X}

/-- Let `A = B`. A map `F(A) ⟶ G(A)`, transported to `B`, is the map `F(B) ⟶ G(B)` that is
compatible with it. -/
theorem moduleSheafHom_transport (F G : SheafOfModules.{u} 𝒪) {A B : Opens X} (h : A = B)
    (eA : F.val.obj (op A) ⟶ G.val.obj (op A))
    (eB : F.val.obj (op B) ⟶ G.val.obj (op B))
    (hcomp : ∀ s, eB (F.val.map (homOfLE h.ge).op s) =
      G.val.map (homOfLE h.ge).op (eA s)) :
    h ▸ eA = eB := by
  cases h
  apply ModuleCat.hom_ext
  ext s
  simpa using (hcomp s).symm

/-- Let `A = A'` and `B = B'`. If maps `F(A) ⟶ G(A)` and `F(B) ⟶ G(B)` are compatible with
restriction, then so are the maps transported to `A'` and `B'`. -/
theorem moduleSheafHom_transport_naturality (F G : SheafOfModules.{u} 𝒪)
    {A B A' B' : Opens X} (hA : A = A') (hB : B = B')
    (eA : F.val.obj (op A) ⟶ G.val.obj (op A))
    (eB : F.val.obj (op B) ⟶ G.val.obj (op B)) (h : B ≤ A)
    (hcomp : ∀ s, eB (F.val.map (homOfLE h).op s) =
      G.val.map (homOfLE h).op (eA s))
    (h' : B' ≤ A') :
    ∀ s, (hB ▸ eB) (F.val.map (homOfLE h').op s) =
      G.val.map (homOfLE h').op ((hA ▸ eA) s) := by
  cases hA
  cases hB
  exact hcomp

/-- Two sections of a sheaf of modules over `W` are equal if their restrictions to the members of a
covering of `W` are. -/
theorem moduleSheafSection_ext_of_cover (F : SheafOfModules.{u} 𝒪)
    {ι : Type*} (U : ι → Opens X) {W : Opens X} (hle : ∀ a, U a ≤ W)
    (hcover : ∀ x ∈ W, ∃ a, x ∈ U a) (s t : F.val.obj (op W))
    (h : ∀ a, F.val.map (homOfLE (hle a)).op s = F.val.map (homOfLE (hle a)).op t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf 𝒪).obj F) U W
    (fun a ↦ homOfLE (hle a))
    (fun x hx ↦ Opens.mem_iSup.mpr (hcover x hx)) s t h

/-- Two sections of a sheaf of modules over `W` are equal if their restrictions to the members of a
basis contained in `W` are. -/
theorem moduleSheafSection_ext_onBasis (F : SheafOfModules.{u} 𝒪)
    {ι : Type*} (U : ι → Opens X) (hU : Opens.IsBasis (Set.range U))
    {W : Opens X} (s t : F.val.obj (op W))
    (h : ∀ (a : ι) (hle : U a ≤ W),
      F.val.map (homOfLE hle).op s = F.val.map (homOfLE hle).op t) :
    s = t := by
  refine moduleSheafSection_ext_of_cover F (fun p : {a : ι // U a ≤ W} ↦ U p.1)
    (fun p ↦ p.2) (fun x hx ↦ ?_) s t fun p ↦ h p.1 p.2
  obtain ⟨V, hV, hxV, hVW⟩ := Opens.isBasis_iff_nbhd.mp hU hx
  obtain ⟨a, rfl⟩ := hV
  exact ⟨⟨a, hVW⟩, hxV⟩

section Construction

variable (F G : SheafOfModules.{u} 𝒪) {B : Set (Opens X)} (hB : Opens.IsBasis B)
  (e : ∀ V : BasisCat B, F.val.obj (op V.obj) ⟶ G.val.obj (op V.obj))
  (hcomp : ∀ (V W : BasisCat B) (h : W.obj ≤ V.obj) (s : F.val.obj (op V.obj)),
    e W (F.val.map (homOfLE h).op s) = G.val.map (homOfLE h).op (e V s))

/-- The morphism of the restrictions of `F` and `G` to a basis given by compatible maps `F(V) ⟶
G(V)`. -/
noncomputable def basisDataHom :
    (restrictModuleSheaf hB 𝒪).obj F ⟶ (restrictModuleSheaf hB 𝒪).obj G :=
  ⟨{ app := fun V ↦ e V.unop
     naturality := by
       intro V W hVW
       apply ModuleCat.hom_ext
       ext s
       exact hcomp V.unop W.unop hVW.unop.hom.le s }⟩

/-- The morphism `F ⟶ G` given by compatible maps `F(V) ⟶ G(V)` for the members `V` of a basis. -/
noncomputable def moduleSheafHomOfBasisData : F ⟶ G :=
  homOfRestrict hB 𝒪 F G (basisDataHom F G hB e hcomp)

/-- On a member `V` of the basis, the morphism `F ⟶ G` is the given map. -/
theorem moduleSheafHomOfBasisData_app (V : BasisCat B) :
    (moduleSheafHomOfBasisData F G hB e hcomp).val.app (op V.obj) = e V :=
  congrArg (fun φ ↦ φ.val.app (op V))
    (restrictModuleSheaf_map_homOfRestrict hB 𝒪 F G (basisDataHom F G hB e hcomp))

end Construction

section OfFamily

variable (F G : SheafOfModules.{u} 𝒪) {ι : Type*} (U : ι → Opens X)
  (e : ∀ a, F.val.obj (op (U a)) ⟶ G.val.obj (op (U a)))

/-- The maps `e a : F(U a) ⟶ G(U a)` are compatible with restriction. It is an abbreviation, so that
the condition can be applied as a function. -/
abbrev IsCompatibleOnBasis : Prop :=
  ∀ a b (h : U b ≤ U a) (s : F.val.obj (op (U a))),
    e b (F.val.map (homOfLE h).op s) = G.val.map (homOfLE h).op (e a s)

/-- The map `F(V) ⟶ G(V)` for `V` in the range of `U`, given by the map `e a` for some `a` with `U a
= V`. -/
noncomputable def basisIndexedMap (V : BasisCat (Set.range U)) :
    F.val.obj (op V.obj) ⟶ G.val.obj (op V.obj) :=
  V.property.choose_spec ▸ e V.property.choose

/-- The map `F(V) ⟶ G(V)` is given by `e i` for every `i` with `U i = V`. -/
theorem basisIndexedMap_eq (hcomp : IsCompatibleOnBasis F G U e)
    (V : BasisCat (Set.range U)) (i : ι) (hi : U i = V.obj) :
    basisIndexedMap F G U e V = hi ▸ e i :=
  moduleSheafHom_transport F G rfl (basisIndexedMap F G U e V) (hi ▸ e i)
    (moduleSheafHom_transport_naturality F G V.property.choose_spec hi
      (e V.property.choose) (e i) (V.property.choose_spec.trans hi.symm).ge
      (hcomp V.property.choose i _) le_rfl)

/-- The maps `F(V) ⟶ G(V)` for `V` in the range of `U` are compatible with restriction. -/
theorem basisIndexedMap_restrict (hcomp : IsCompatibleOnBasis F G U e)
    (V W : BasisCat (Set.range U)) (h : W.obj ≤ V.obj) (s : F.val.obj (op V.obj)) :
    basisIndexedMap F G U e W (F.val.map (homOfLE h).op s) =
      G.val.map (homOfLE h).op (basisIndexedMap F G U e V s) :=
  moduleSheafHom_transport_naturality F G V.property.choose_spec W.property.choose_spec
    (e V.property.choose) (e W.property.choose)
    (by rw [V.property.choose_spec, W.property.choose_spec]; exact h)
    (hcomp V.property.choose W.property.choose _) h s

/-- The morphism `F ⟶ G` given by compatible maps `e a : F(U a) ⟶ G(U a)` for a basis `U a`. -/
noncomputable def moduleSheafHomOfSectionHomOnBasis
    (hU : Opens.IsBasis (Set.range U)) (hcomp : IsCompatibleOnBasis F G U e) : F ⟶ G :=
  moduleSheafHomOfBasisData F G hU (basisIndexedMap F G U e)
    (basisIndexedMap_restrict F G U e hcomp)

/-- On `U a`, the morphism `F ⟶ G` is the given map `e a`. -/
theorem moduleSheafHomOfSectionHomOnBasis_app
    (hU : Opens.IsBasis (Set.range U)) (hcomp : IsCompatibleOnBasis F G U e) (a : ι) :
    (moduleSheafHomOfSectionHomOnBasis F G U e hU hcomp).val.app (op (U a)) = e a :=
  (moduleSheafHomOfBasisData_app F G hU (basisIndexedMap F G U e)
    (basisIndexedMap_restrict F G U e hcomp)
    (⟨U a, ⟨a, rfl⟩⟩ : BasisCat (Set.range U))).trans
      (basisIndexedMap_eq F G U e hcomp ⟨U a, ⟨a, rfl⟩⟩ a rfl)

end OfFamily

end DCAG.BasisRestriction

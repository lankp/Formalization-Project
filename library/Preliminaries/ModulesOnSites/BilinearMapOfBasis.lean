/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis

/-!
# Bilinear maps of sheaves of modules from their values on a basis of opens

Let $M$, $N$ and $P$ be sheaves of modules over a sheaf of rings $\mathcal{O}$ on a topological
space, and let $\mathcal{B}$ be a basis of open subsets.  Bilinear maps
$M(U) \times N(U) \to P(U)$ for $U \in \mathcal{B}$ which commute with the restriction maps are
the values of a bilinear map $M \times N \to P$.

## Main definitions

* `SheafOfModules.bilinearMapOfBasis`: the bilinear map glued from its values on a basis.

## Main results

* `SheafOfModules.bilinearMapOfBasis_app`: its value on a member of the basis is the given one.

## Implementation notes

The bilinear maps are AxiomMath's `DCAG.BilinearMap`.  For linear maps the corresponding
statement is AxiomMath's `DCAG.BasisRestriction.moduleSheafHomOfSectionHomOnBasis`.

## Tags

sheaf of modules, bilinear map, basis of opens, gluing
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}}
  {𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The restriction of a section of a sheaf of modules to a smaller open subset.  It is an
abbreviation so that the lemmas on the restriction maps of a presheaf of modules apply. -/
abbrev resSection (M : SheafOfModules.{u} 𝒪) {V W : Opens X} (h : V ≤ W)
    (x : M.val.obj (op W)) : M.val.obj (op V) :=
  M.val.map (homOfLE h).op x

/-- Restriction to the same open subset is the identity. -/
@[simp]
theorem resSection_self (M : SheafOfModules.{u} 𝒪) {V : Opens X} (h : V ≤ V)
    (x : M.val.obj (op V)) : M.resSection h x = x :=
  congrArg (fun f ↦ f x) (M.val.presheaf.map_id (op V))

/-- For open subsets `V' ≤ V ≤ W`, the restriction of a section from `W` to `V` and then to `V'` is
its restriction to `V'`. -/
theorem resSection_resSection (M : SheafOfModules.{u} 𝒪) {V V' W : Opens X} (h : V ≤ W)
    (h' : V' ≤ V) (x : M.val.obj (op W)) :
    M.resSection h' (M.resSection h x) = M.resSection (h'.trans h) x :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE h).op (homOfLE h').op x).symm

variable (M N P : SheafOfModules.{u} 𝒪) {ι : Type*} (U : ι → Opens X)
  (b : ∀ a, M.val.obj (op (U a)) →+ N.val.obj (op (U a)) →+ P.val.obj (op (U a)))

/-- A family of biadditive maps on the sections over the members of a family of open subsets
commutes with the restriction maps between them. -/
def IsBilinearCompatible : Prop :=
  ∀ (a c : ι) (h : U c ≤ U a) (x : M.val.obj (op (U a))) (y : N.val.obj (op (U a))),
    P.resSection h (b a x y) = b c (M.resSection h x) (N.resSection h y)

variable {M N P U b} (hU : Opens.IsBasis (Set.range U)) (hb : IsBilinearCompatible M N P U b)

include hU hb in
/-- For sections $x$ of $M$ and $y$ of $N$ over an open subset $W$, the values of a compatible
family of biadditive maps on the restrictions of $x$ and $y$ to the members of the basis
contained in $W$ glue to a unique section of $P$ over $W$. -/
theorem existsUnique_section_of_isBilinearCompatible {W : Opens X} (x : M.val.obj (op W))
    (y : N.val.obj (op W)) :
    ∃! z : P.val.obj (op W), ∀ (a : ι) (h : U a ≤ W),
      P.resSection h z = b a (M.resSection h x) (N.resSection h y) := by
  obtain ⟨z, hz, hz'⟩ := TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf 𝒪).obj P)
    (fun p : {a : ι // U a ≤ W} ↦ U p.1) W (fun p ↦ homOfLE p.2)
    (fun x hx ↦ by
      obtain ⟨_, ⟨a, rfl⟩, hxa, haW⟩ := Opens.isBasis_iff_nbhd.mp hU hx
      exact Opens.mem_iSup.mpr ⟨⟨a, haW⟩, hxa⟩)
    (fun p ↦ b p.1 (M.resSection p.2 x) (N.resSection p.2 y))
    (fun p q ↦ DCAG.BasisRestriction.moduleSheafSection_ext_onBasis P U hU _ _ fun c hc ↦ by
      refine (P.resSection_resSection inf_le_left hc _).trans (Eq.trans ?_
        (P.resSection_resSection inf_le_right hc _).symm)
      rw [hb, hb]
      simp only [resSection_resSection])
  exact ⟨z, fun a h ↦ hz ⟨a, h⟩, fun w hw ↦ hz' w fun p ↦ hw p.1 p.2⟩

/-- The section glued from the values of a compatible family of biadditive maps. -/
def glueSection {W : Opens X} (x : M.val.obj (op W)) (y : N.val.obj (op W)) : P.val.obj (op W) :=
  (existsUnique_section_of_isBilinearCompatible hU hb x y).choose

/-- The restriction of the glued section of `x` and `y` to a member $U_a$ of the basis contained in
`W` is the value of the given biadditive map $b_a$ at the restrictions of `x` and `y`. -/
theorem resSection_glueSection {W : Opens X} (x : M.val.obj (op W)) (y : N.val.obj (op W))
    (a : ι) (h : U a ≤ W) :
    P.resSection h (glueSection hU hb x y) = b a (M.resSection h x) (N.resSection h y) :=
  (existsUnique_section_of_isBilinearCompatible hU hb x y).choose_spec.1 a h

/-- A section `z` over `W` whose restriction to every member $U_a$ of the basis contained in `W` is
the value of $b_a$ at the restrictions of `x` and `y` is the glued section of `x` and `y`. -/
theorem glueSection_eq {W : Opens X} (x : M.val.obj (op W)) (y : N.val.obj (op W))
    (z : P.val.obj (op W)) (hz : ∀ (a : ι) (h : U a ≤ W),
      P.resSection h z = b a (M.resSection h x) (N.resSection h y)) :
    glueSection hU hb x y = z :=
  ((existsUnique_section_of_isBilinearCompatible hU hb x y).choose_spec.2 z hz).symm

/-- A family of bilinear maps $M(U) \times N(U) \to P(U)$, for $U$ in a basis of open subsets,
which commutes with the restriction maps, as a bilinear map of sheaves of modules. -/
def bilinearMapOfBasis
    (hl : ∀ a (r : 𝒪.obj.obj (op (U a))) x y, b a (r • x) y = r • b a x y)
    (hr : ∀ a (r : 𝒪.obj.obj (op (U a))) x y, b a x (r • y) = r • b a x y) :
    BilinearMap M N P where
  app W := AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun y ↦ glueSection hU hb x y)
      fun y y' ↦ glueSection_eq hU hb _ _ _ fun a h ↦
        (map_add (P.val.map (homOfLE h).op).hom _ _).trans
          ((congrArg₂ (· + ·) (resSection_glueSection hU hb x y a h)
            (resSection_glueSection hU hb x y' a h)).trans
              ((map_add (b a _) _ _).symm.trans
                (congrArg (b a _) (map_add (N.val.map (homOfLE h).op).hom y y').symm))))
    fun x x' ↦ AddMonoidHom.ext fun y ↦ glueSection_eq hU hb _ _ _ fun a h ↦
      (map_add (P.val.map (homOfLE h).op).hom _ _).trans
        ((congrArg₂ (· + ·) (resSection_glueSection hU hb x y a h)
          (resSection_glueSection hU hb x' y a h)).trans
            ((DFunLike.congr_fun (map_add (b a) _ _) _).symm.trans
              (congrArg (b a · _) (map_add (M.val.map (homOfLE h).op).hom x x').symm)))
  map_smul_left W r x y := glueSection_eq hU hb _ _ _ fun a h ↦ by
    refine (PresheafOfModules.map_smul P.val (homOfLE h).op r _).trans ?_
    refine Eq.trans ?_ (congrArg (b a · _)
      (PresheafOfModules.map_smul M.val (homOfLE h).op r x)).symm
    exact (congrArg _ (resSection_glueSection hU hb x y a h)).trans (hl a _ _ _).symm
  map_smul_right W r x y := glueSection_eq hU hb _ _ _ fun a h ↦ by
    refine (PresheafOfModules.map_smul P.val (homOfLE h).op r _).trans ?_
    refine Eq.trans ?_ (congrArg (b a _ ·)
      (PresheafOfModules.map_smul N.val (homOfLE h).op r y)).symm
    exact (congrArg _ (resSection_glueSection hU hb x y a h)).trans (hr a _ _ _).symm
  naturality {W W'} f x y := (glueSection_eq hU hb _ _ _ fun a h ↦
    (P.resSection_resSection f.unop.le h _).trans
      ((resSection_glueSection hU hb x y a (h.trans f.unop.le)).trans
        (congrArg₂ (fun s t ↦ b a s t) (M.resSection_resSection f.unop.le h x).symm
          (N.resSection_resSection f.unop.le h y).symm))).symm

/-- The value of the glued bilinear map on a member of the basis is the given one. -/
theorem bilinearMapOfBasis_app
    (hl : ∀ a (r : 𝒪.obj.obj (op (U a))) x y, b a (r • x) y = r • b a x y)
    (hr : ∀ a (r : 𝒪.obj.obj (op (U a))) x y, b a x (r • y) = r • b a x y) (a : ι)
    (x : M.val.obj (op (U a))) (y : N.val.obj (op (U a))) :
    (bilinearMapOfBasis hU hb hl hr).app (op (U a)) x y = b a x y :=
  glueSection_eq hU hb x y _ fun c h ↦ hb a c h x y

end SheafOfModules

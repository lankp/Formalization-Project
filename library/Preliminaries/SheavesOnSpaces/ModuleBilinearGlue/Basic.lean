/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleBilinearGlue/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleBilinearGluing

/-!
# Glueing a multiplication and a unit on sheaves of modules on a scheme

`DCAG.AlgebraicGeometry.ModuleHomGlue` glues *morphisms* of sheaves of modules on a scheme over
an open cover. An algebra structure on a sheaf of modules consists of two further kinds of datum,
and neither is a morphism: a **multiplication**, which is an `𝒪_X`-bilinear map, and a **unit**,
which is a global section. This file glues both.

Everything is stated for an arbitrary open cover of an arbitrary scheme: **no quasi-coherence, no
affineness and no finiteness hypothesis appears**, and only the target has to be a sheaf, which it
is by definition of `AlgebraicGeometry.Scheme.Modules`.

## What was already here

The sheaf-theoretic content is *not* proved here.
`TopCat.Sheaf.existsUnique_bilinearMap_of_localBilinearMap` and
`TopCat.Sheaf.existsUnique_sections_of_localSectionData` in
`library/Preliminaries/SheavesOnSpaces/Glueing/OModuleBilinearGluing.lean` already glue bilinear
maps and
global sections of presheaves of `𝒪`-modules over an open cover of a topological space, for an
arbitrary presheaf of rings `𝒪`. This file is the transport of those statements to
`AlgebraicGeometry.Scheme.Modules`, which is `SheafOfModules X.ringCatSheaf`: the `𝒪` there is
`X.ringCatSheaf.obj` and the sheaf hypothesis on the target is `P.isSheaf`.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleBilinearGlue.gluedBilinearMap` and
  `gluedSections`: **the glued multiplication and the glued unit**, as a
  `SheafOfModules.BilinearMap` and an element of `SheafOfModules.sections`. These are honest
  definitions with a body, not data chosen from an existence statement, so a graded-algebra
  structure can be built from them and its laws proved.

## Main results

* `DCAG.AlgebraicGeometry.ModuleBilinearGlue.gluedBilinearMap_app` and `gluedSections_eval`:
  over an open contained in a member of the cover, the glued multiplication and unit are that
  member's own. These are the equations a consumer checking an algebra law locally needs.
* `DCAG.AlgebraicGeometry.ModuleBilinearGlue.heq_of_cover`: a *heterogeneous* equation between
  sections of two members of a family of sheaves of modules at propositionally equal indices may
  be checked over the members of a cover. This is what reduces an associativity or unit law on
  glued data to the same law on each chart, those laws being heterogeneous because the degrees
  `(i + j) + k` and `i + (j + k)` are not definitionally equal.

## Implementation notes

The compatibility hypotheses are stated over *every* open `V` of `X` contained in both `U i` and
`U j`, inherited from `TopCat.Sheaf.LocalBilinearMap`: an overlap of two members of the cover is a
single open of `X` and is never required to belong to the covering family. The index of the cover
lands in `Type u`, the same universe as the scheme, which is what the underlying gluing statement
asks for.

`SheafOfModules.BilinearMap M N P` is an abbreviation for `DCAG.BilinearMap M.val N.val P.val`,
so the statements below are literally the topological ones with `𝒪 := X.ringCatSheaf.obj`; the
`SheafOfModules` spelling is used because that is the type the `mul` field of
`SheafOfModules.GradedAlgebra` has.

As in `DCAG.AlgebraicGeometry.ModuleHomGlue`, the scalar rings are the sections of the structure
sheaf read in `RingCat`, since that is where the module structures on the sections of a
`PresheafOfModules` are registered, but the `Γ(X, V)` spelling elaborates against them.

## No tag is claimed

No `stacks` attribute is attached. This is infrastructure, not an assertion of any tag. It is one
of the two named inputs to the `algebra` field of
`DCAG.AlgebraicGeometry.RelativeProjTwists.TwistData` — the other being the glued homogeneous
pieces, `DCAG.AlgebraicGeometry.ChartTransRelativeProj.gluedTwist` — but that field is not
reached from here: producing it also needs the chart comparisons of the glued twists to carry the
canonical product of absolute twist sections to one another, which nothing in this repository
proves.

## References

* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
* [Stacks Project, Tag 04TN](https://stacks.math.columbia.edu/tag/04TN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.ModuleBilinearGlue

universe v u

variable {X : Scheme.{u}}

/-! ### The glued multiplication -/

variable {M N P : X.Modules} {ι : Type u} {U : ι → X.Opens}

/-- **The glued multiplication**: an `𝒪_X`-bilinear map `M × N → P` on the whole of `X`, built
from local bilinear maps on the members of an open cover agreeing on all overlaps.

This is a definition with a body, so an algebra law for it can be checked locally through
`DCAG.AlgebraicGeometry.ModuleBilinearGlue.gluedBilinearMap_app`. -/
public def gluedBilinearMap (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalBilinearMap M.val N.val P.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj) :
    SheafOfModules.BilinearMap M N P :=
  TopCat.Sheaf.LocalBilinearMap.gluedBilinearMap hU P.isSheaf f hf

/-- The restriction of a value of the glued multiplication is its value at the restrictions. This
is `DCAG.BilinearMap.naturality` for the glued object, and it is what pushes a restriction
inside an algebra law. -/
public theorem resLE_gluedBilinearMap_app (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalBilinearMap M.val N.val P.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    {V W : X.Opens} (hWV : W ≤ V) (s : Γ(M, V)) (t : Γ(N, V)) :
    P.val.resLE hWV ((gluedBilinearMap hU f hf).app (op V) s t)
      = (gluedBilinearMap hU f hf).app (op W) (M.val.resLE hWV s) (N.val.resLE hWV t) :=
  (TopCat.Sheaf.bilinear_app_resLE (gluedBilinearMap hU f hf) hWV s t).symm

/-- Over an open contained in a member of the cover, the glued multiplication is that member's
own. -/
public theorem gluedBilinearMap_app (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalBilinearMap M.val N.val P.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    (i : ι) (V : X.Opens) (hV : V ≤ U i) (s : Γ(M, V)) (t : Γ(N, V)) :
    (gluedBilinearMap hU f hf).app (op V) s t = (f i).app V hV s t :=
  TopCat.Sheaf.LocalBilinearMap.gluedBilinearMap_app hU P.isSheaf f hf i V hV s t

/-! ### The glued unit -/

/-- **The glued unit**: a global section of `M` on the whole of `X`, built from local sections on
the members of an open cover agreeing on all overlaps. -/
public def gluedSections (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalSectionData M.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj) :
    M.sections :=
  TopCat.Sheaf.LocalSectionData.gluedSections hU M.isSheaf f hf

/-- Over an open contained in a member of the cover, the glued unit is that member's own local
section. -/
public theorem gluedSections_eval (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalSectionData M.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    (i : ι) (V : X.Opens) (hV : V ≤ U i) :
    (gluedSections hU f hf).eval (op V) = (f i).app V hV :=
  TopCat.Sheaf.LocalSectionData.gluedSections_eval hU M.isSheaf f hf i V hV

/-! ### Heterogeneous laws, checked on a cover -/

/-- **A heterogeneous equation between sections of two sheaves of modules drawn from a family at
propositionally equal indices may be checked over the members of an open cover.**

This is the shape the three laws of a `SheafOfModules.GradedAlgebra` have: the two sides of
`mul_assoc` are sections of the pieces indexed by `(i + j) + k` and by `i + (j + k)`, and those of
the two unit laws of the pieces indexed by `0 + i` and `i`, respectively `i + 0` and `i`. So this
is what reduces an associativity or unit law for a glued multiplication to the same law on each
member of the cover, where the glued multiplication is the member's own by
`DCAG.AlgebraicGeometry.ModuleBilinearGlue.gluedBilinearMap_app`.

The index equality is substituted away before the sheaf condition is used, so no motive is ever
elaborated at a compound index. -/
public theorem heq_of_cover {Y : Type v} {F : Y → X.Modules} {a b : Y} (hab : a = b)
    {V : X.Opens} (s : Γ(F a, V)) (t : Γ(F b, V)) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i : ι, HEq ((F a).val.resLE (inf_le_left : V ⊓ U i ≤ V) s)
      ((F b).val.resLE (inf_le_left : V ⊓ U i ≤ V) t)) :
    HEq s t := by
  subst hab
  exact heq_of_eq (TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf (F a).isSheaf
    (fun i => V ⊓ U i) (fun _ => inf_le_left) (TopCat.Sheaf.le_iSup_inf hU V)
    fun i => eq_of_heq (h i))

/-- The restriction of the glued unit is the glued unit. -/
public theorem resLE_gluedSections_eval (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalSectionData M.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj)
    {V W : X.Opens} (hWV : W ≤ V) :
    M.val.resLE hWV ((gluedSections hU f hf).eval (op V))
      = (gluedSections hU f hf).eval (op W) :=
  PresheafOfModules.sections_property (gluedSections hU f hf) (homOfLE hWV).op

/-! ### A sheaf of graded algebras, glued from local ones -/

section GradedAlgebra

variable {piece : ℤ → X.Modules}
  (hU : ⨆ i, U i = ⊤)
  (mulData : ∀ (i j : ℤ) (k : ι),
    TopCat.Sheaf.LocalBilinearMap (piece i).val (piece j).val (piece (i + j)).val (U k))
  (hmulData : ∀ (i j : ℤ) (k l : ι) (V : X.Opens) (hVk : V ≤ U k) (hVl : V ≤ U l),
    (mulData i j k).app V hVk = (mulData i j l).app V hVl)
  (oneData : ∀ k : ι, TopCat.Sheaf.LocalSectionData (piece 0).val (U k))
  (honeData : ∀ (k l : ι) (V : X.Opens) (hVk : V ≤ U k) (hVl : V ≤ U l),
    (oneData k).app V hVk = (oneData l).app V hVl)

/-- The glued multiplication in a pair of degrees. -/
public def gluedMul (i j : ℤ) :
    SheafOfModules.BilinearMap (piece i) (piece j) (piece (i + j)) :=
  gluedBilinearMap hU (mulData i j) (hmulData i j)

/-- Over an open contained in a member of the cover, the glued multiplication is that member's
own. -/
public theorem gluedMul_app (i j : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m)
    (x : Γ(piece i, V)) (y : Γ(piece j, V)) :
    (gluedMul hU mulData hmulData i j).app (op V) x y = (mulData i j m).app V hV x y :=
  gluedBilinearMap_app hU (mulData i j) (hmulData i j) m V hV x y

/-- Pushing a restriction inside the glued multiplication. -/
public theorem resLE_gluedMul_app (i j : ℤ) {V W : X.Opens} (hWV : W ≤ V)
    (x : Γ(piece i, V)) (y : Γ(piece j, V)) :
    (piece (i + j)).val.resLE hWV ((gluedMul hU mulData hmulData i j).app (op V) x y)
      = (gluedMul hU mulData hmulData i j).app (op W)
        ((piece i).val.resLE hWV x) ((piece j).val.resLE hWV y) :=
  resLE_gluedBilinearMap_app hU (mulData i j) (hmulData i j) hWV x y

/-- The glued unit. -/
public def gluedOne : (piece 0).sections :=
  gluedSections hU oneData honeData

/-- Over an open contained in a member of the cover, the glued unit is that member's own. -/
public theorem gluedOne_eval (m : ι) (V : X.Opens) (hV : V ≤ U m) :
    (gluedOne hU oneData honeData).eval (op V) = (oneData m).app V hV :=
  gluedSections_eval hU oneData honeData m V hV

/-- Pushing a restriction inside the glued unit. -/
public theorem resLE_gluedOne_eval {V W : X.Opens} (hWV : W ≤ V) :
    (piece 0).val.resLE hWV ((gluedOne hU oneData honeData).eval (op V))
      = (gluedOne hU oneData honeData).eval (op W) :=
  resLE_gluedSections_eval hU oneData honeData hWV

/-- The restriction of a value of the glued multiplication to an open contained in a member of
the cover, computed by that member's own local multiplication. This is the one step the algebra
laws need, and it is stated in term form because the congruence motive of a rewrite is elaborated
at implicit transparency, which does not see through the semireducible
`AlgebraicGeometry.Scheme.Modules`. -/
public theorem resLE_gluedMul_app_eq (i j : ℤ) (m : ι) {V W : X.Opens} (hWV : W ≤ V)
    (hm : W ≤ U m) (x : Γ(piece i, V)) (y : Γ(piece j, V)) :
    (piece (i + j)).val.resLE hWV ((gluedMul hU mulData hmulData i j).app (op V) x y)
      = (mulData i j m).app W hm ((piece i).val.resLE hWV x) ((piece j).val.resLE hWV y) :=
  (resLE_gluedMul_app hU mulData hmulData i j hWV x y).trans
    (gluedMul_app hU mulData hmulData i j m W hm _ _)

/-- The restriction of the glued unit to an open contained in a member of the cover is that
member's own local unit. -/
public theorem resLE_gluedOne_eval_eq (m : ι) {V W : X.Opens} (hWV : W ≤ V) (hm : W ≤ U m) :
    (piece 0).val.resLE hWV ((gluedOne hU oneData honeData).eval (op V))
      = (oneData m).app W hm :=
  (resLE_gluedOne_eval hU oneData honeData hWV).trans
    (gluedOne_eval hU oneData honeData m W hm)

/-- **A sheaf of `ℤ`-graded algebras, glued from local ones over an open cover.**

The homogeneous pieces are given globally; the multiplication and the unit are given only on the
members of an open cover, agree on all overlaps, and satisfy associativity and the two unit laws
there. The glued multiplication and unit then satisfy those laws globally, because each is a
heterogeneous equation between sections of two pieces whose degrees agree propositionally, and
such an equation may be checked on a cover
(`DCAG.AlgebraicGeometry.ModuleBilinearGlue.heq_of_cover`).

Unconditional in `X`, in the cover and in the pieces: only the sheaf condition of the pieces is
used, and it is part of the definition of `AlgebraicGeometry.Scheme.Modules`. The result is at the
type `SheafOfModules.GradedAlgebra X.ringCatSheaf`, which is
`DCAG.AlgebraicGeometry.RelativeProjTwists.SchemeGradedAlgebra X` by
`DCAG.CategoryTheory.RingedSite.ringSheaf_ofScheme`. -/
public def gluedGradedAlgebra
    (hassoc : ∀ (i j k : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m) (x : Γ(piece i, V))
        (y : Γ(piece j, V)) (z : Γ(piece k, V)),
      HEq ((mulData (i + j) k m).app V hV ((mulData i j m).app V hV x y) z)
        ((mulData i (j + k) m).app V hV x ((mulData j k m).app V hV y z)))
    (hone_mul : ∀ (i : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m) (x : Γ(piece i, V)),
      HEq ((mulData 0 i m).app V hV ((oneData m).app V hV) x) x)
    (hmul_one : ∀ (i : ℤ) (m : ι) (V : X.Opens) (hV : V ≤ U m) (x : Γ(piece i, V)),
      HEq ((mulData i 0 m).app V hV x ((oneData m).app V hV)) x) :
    SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf where
  piece n := piece n
  mul i j := gluedMul hU mulData hmulData i j
  one := gluedOne hU oneData honeData
  mul_assoc i j k W x y z := by
    refine heq_of_cover (F := piece) (a := i + j + k) (b := i + (j + k)) (add_assoc i j k)
      (V := W.unop) _ _ hU fun m => ?_
    have hm : W.unop ⊓ U m ≤ U m := inf_le_right
    have h₀ : W.unop ⊓ U m ≤ W.unop := inf_le_left
    have eL : (piece (i + j + k)).val.resLE h₀
          ((gluedMul hU mulData hmulData (i + j) k).app (op W.unop)
            ((gluedMul hU mulData hmulData i j).app (op W.unop) x y) z)
        = (mulData (i + j) k m).app (W.unop ⊓ U m) hm
            ((mulData i j m).app (W.unop ⊓ U m) hm ((piece i).val.resLE h₀ x)
              ((piece j).val.resLE h₀ y))
            ((piece k).val.resLE h₀ z) :=
      (resLE_gluedMul_app_eq hU mulData hmulData (i + j) k m h₀ hm _ z).trans
        (congrArg (fun u => (mulData (i + j) k m).app (W.unop ⊓ U m) hm u
            ((piece k).val.resLE h₀ z))
          (resLE_gluedMul_app_eq hU mulData hmulData i j m h₀ hm x y))
    have eR : (piece (i + (j + k))).val.resLE h₀
          ((gluedMul hU mulData hmulData i (j + k)).app (op W.unop) x
            ((gluedMul hU mulData hmulData j k).app (op W.unop) y z))
        = (mulData i (j + k) m).app (W.unop ⊓ U m) hm ((piece i).val.resLE h₀ x)
            ((mulData j k m).app (W.unop ⊓ U m) hm ((piece j).val.resLE h₀ y)
              ((piece k).val.resLE h₀ z)) :=
      (resLE_gluedMul_app_eq hU mulData hmulData i (j + k) m h₀ hm x _).trans
        (congrArg (fun u => (mulData i (j + k) m).app (W.unop ⊓ U m) hm
            ((piece i).val.resLE h₀ x) u)
          (resLE_gluedMul_app_eq hU mulData hmulData j k m h₀ hm y z))
    exact (heq_of_eq eL).trans
      ((hassoc i j k m (W.unop ⊓ U m) hm _ _ _).trans (heq_of_eq eR.symm))
  one_mul i W x := by
    refine heq_of_cover (F := piece) (a := 0 + i) (b := i) (zero_add i)
      (V := W.unop) _ _ hU fun m => ?_
    have hm : W.unop ⊓ U m ≤ U m := inf_le_right
    have h₀ : W.unop ⊓ U m ≤ W.unop := inf_le_left
    have e : (piece (0 + i)).val.resLE h₀
          ((gluedMul hU mulData hmulData 0 i).app (op W.unop)
            ((gluedOne hU oneData honeData).eval (op W.unop)) x)
        = (mulData 0 i m).app (W.unop ⊓ U m) hm ((oneData m).app (W.unop ⊓ U m) hm)
            ((piece i).val.resLE h₀ x) :=
      (resLE_gluedMul_app_eq hU mulData hmulData 0 i m h₀ hm _ x).trans
        (congrArg (fun u => (mulData 0 i m).app (W.unop ⊓ U m) hm u
            ((piece i).val.resLE h₀ x))
          (resLE_gluedOne_eval_eq hU oneData honeData m h₀ hm))
    exact (heq_of_eq e).trans (hone_mul i m (W.unop ⊓ U m) hm _)
  mul_one i W x := by
    refine heq_of_cover (F := piece) (a := i + 0) (b := i) (add_zero i)
      (V := W.unop) _ _ hU fun m => ?_
    have hm : W.unop ⊓ U m ≤ U m := inf_le_right
    have h₀ : W.unop ⊓ U m ≤ W.unop := inf_le_left
    have e : (piece (i + 0)).val.resLE h₀
          ((gluedMul hU mulData hmulData i 0).app (op W.unop) x
            ((gluedOne hU oneData honeData).eval (op W.unop)))
        = (mulData i 0 m).app (W.unop ⊓ U m) hm ((piece i).val.resLE h₀ x)
            ((oneData m).app (W.unop ⊓ U m) hm) :=
      (resLE_gluedMul_app_eq hU mulData hmulData i 0 m h₀ hm x _).trans
        (congrArg (fun u => (mulData i 0 m).app (W.unop ⊓ U m) hm
            ((piece i).val.resLE h₀ x) u)
          (resLE_gluedOne_eval_eq hU oneData honeData m h₀ hm))
    exact (heq_of_eq e).trans (hmul_one i m (W.unop ⊓ U m) hm _)

end GradedAlgebra

end DCAG.AlgebraicGeometry.ModuleBilinearGlue

end

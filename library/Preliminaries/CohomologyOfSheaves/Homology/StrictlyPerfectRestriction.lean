/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/StrictlyPerfectRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.Tags.StacksAttribute

/-!
# Restricting sheaves of modules to an open, and lifting maps out of a finite free module

Let `(X, O_X)` be a ringed space and let `U` be an open of `X`. Restriction of sheaves of modules
along an open embedding gives a functor from `O_X`-modules to `O_{X|U}`-modules. A morphism
`α : E ⟶ F` of `O_X`-modules whose source is a direct summand of a finite free module factors,
locally on `X`, through any epimorphism `p : G ⟶ F`.

## Main definitions

* `DCAG.PresheafOfModules.sectionOfTop`: the section of a presheaf of modules on a space
  determined by an element of its sections over the whole space.
* `DCAG.SheafOfModules.restrictSheafOfRings`: the restriction of a sheaf of rings along an
  open embedding of topological spaces.
* `DCAG.SheafOfModules.restrictSheafOfModules`: restriction of sheaves of modules along an
  open embedding, as a functor to modules over the restricted sheaf of rings.
* `StrictlyPerfect.restrictModules`: the special case `O_X`-modules ⥤ `O_{X|U}`-modules, for
  `U` an open of a ringed space `X`.
* `StrictlyPerfect.restrictComplex`: the induced functor on cochain complexes.

## Main results

* `DCAG.PresheafOfModules.sections_ext_top`: a section of a presheaf of modules on a space
  is determined by its value on the whole space.

## References

* [Stacks Project, Tag 08C6](https://stacks.math.columbia.edu/tag/08C6)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Cohomology, Section 46](https://stacks.math.columbia.edu/tag/08C3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology Opposite
open DCAG.SheafOfModules.EpiMono

universe w r t

namespace DCAG.PresheafOfModules

variable {Z : TopCat.{t}} {R : (Opens Z)ᵒᵖ ⥤ RingCat.{r}}

/-- The section of a presheaf of modules on a topological space determined by an element of its
sections over the whole space, by restricting that element to every open. -/
def sectionOfTop (M : _root_.PresheafOfModules.{w} R) (m : M.obj (op ⊤)) : M.sections :=
  M.sectionsMk (fun V => M.map (homOfLE le_top : V.unop ⟶ ⊤).op m) (fun {V W} f => by
    rw [← M.map_comp_apply]
    exact M.congr_map_apply (Subsingleton.elim _ _) m)

/-- The value of `sectionOfTop M m` on an open `V` is the restriction of `m` to `V`. -/
@[simp]
lemma sectionOfTop_val (M : _root_.PresheafOfModules.{w} R) (m : M.obj (op ⊤)) (V : Opens Z) :
    (sectionOfTop M m).val (op V) = M.map (homOfLE le_top : V ⟶ ⊤).op m :=
  rfl

/-- The value of `sectionOfTop M m` on the whole space is `m`. -/
@[simp]
lemma sectionOfTop_val_top (M : _root_.PresheafOfModules.{w} R) (m : M.obj (op ⊤)) :
    (sectionOfTop M m).val (op ⊤) = m := by
  rw [sectionOfTop_val, M.congr_map_apply (Subsingleton.elim _ (𝟙 (op (⊤ : Opens Z)))) m]
  simp

/-- A section of a presheaf of modules on a topological space is determined by its value on
the whole space. -/
lemma sections_ext_top {M : _root_.PresheafOfModules.{w} R} {s s' : M.sections}
    (h : s.val (op ⊤) = s'.val (op ⊤)) : s = s' := by
  refine _root_.PresheafOfModules.sections_ext _ _ fun V => ?_
  rw [← M.sections_property (f := (homOfLE le_top : V.unop ⟶ ⊤).op) s,
    ← M.sections_property (f := (homOfLE le_top : V.unop ⟶ ⊤).op) s', h]

end DCAG.PresheafOfModules

namespace DCAG.SheafOfModules

open DCAG.PresheafOfModules

variable {Y Z : TopCat.{t}} {f : Z ⟶ Y} (hf : IsOpenEmbedding f)
  (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{r})

/-! ### Restriction along an open embedding of spaces -/

/-- The restriction of a sheaf of rings on `Y` along an open embedding `f : Z ⟶ Y`: the open
`V` of `Z` is sent to the sections over the open `f '' V` of `Y`. -/
def restrictSheafOfRings : Sheaf (Opens.grothendieckTopology Z) RingCat.{r} :=
  letI := hf.functor_isContinuous
  (hf.functor.sheafPushforwardContinuous RingCat.{r}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y)).obj R

/-- Restriction of sheaves of modules along an open embedding `f : Z ⟶ Y`: the pushforward along
the continuous functor `V ↦ f '' V` of sites and the identity of `restrictSheafOfRings hf R`. -/
def restrictSheafOfModules :
    _root_.SheafOfModules.{w} R ⥤ _root_.SheafOfModules.{w} (restrictSheafOfRings hf R) :=
  letI := hf.functor_isContinuous
  _root_.SheafOfModules.pushforward (F := hf.functor) (𝟙 (restrictSheafOfRings hf R))

/-- Restriction of sheaves of modules along an open embedding is additive. -/
instance : (restrictSheafOfModules.{w} hf R).Additive where
  map_add := by intros; ext; rfl

end DCAG.SheafOfModules

namespace StrictlyPerfect

open DCAG.SheafOfModules

/-! ### Restriction of `O_X`-modules to an open subspace -/

/-- Restriction of `O_X`-modules to the open subspace `U` of a ringed space `X`, with values in the
modules on the ringed space `X.restrict U.isOpenEmbedding`. -/
def restrictModules (X : RingedSpace.{r, t}) (U : Opens X.carrier) :
    OXMod.{r, w, t} X ⥤ OXMod.{r, w, t} (X.restrict U.isOpenEmbedding) :=
  restrictSheafOfModules U.isOpenEmbedding (structureSheafOfRings X)

/-- Restriction of `O_X`-modules to an open subspace is additive. -/
instance (X : RingedSpace.{r, t}) (U : Opens X.carrier) : (restrictModules X U).Additive :=
  inferInstanceAs (restrictSheafOfModules U.isOpenEmbedding
    (structureSheafOfRings X)).Additive

/-- Restriction of a complex of `O_X`-modules to the open subspace `U`. -/
def restrictComplex {X : RingedSpace.{r, t}} (E : CochainComplex (OXMod.{r, w, t} X) ℤ)
    (U : Opens X.carrier) :
    CochainComplex (OXMod.{r, w, t} (X.restrict U.isOpenEmbedding)) ℤ :=
  ((restrictModules X U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E

end StrictlyPerfect

end

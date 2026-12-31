/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EssentiallySmallInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Module.Shrink
public import Preliminaries.Categories.Comma.Over.EssentiallySmall
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The internal Hom of sheaves of modules on an essentially small ringed site

Let `X` be a ringed site whose category is essentially `m`-small. For sheaves of `O`-modules `A` and
`B` with sections in the universe `m` the sections of `internalHomSheaf X A B` over `U` are the
morphisms `A|_U ⟶ B|_U`; they lie in a larger universe but are `m`-small. This file constructs the
internal Hom as a sheaf of modules with sections in `m`.

## Main definitions

* `DCAG.shrinkPresheaf`, `DCAG.SheafOfModules.presheafShrink`, `DCAG.SheafOfModules.sheafShrink`: a
  presheaf of abelian groups, a presheaf of modules or a sheaf of modules with `m`-small sections,
  with its sections replaced by isomorphic ones in `m`.
* `AlgebraicGeometry.RingedSite.internalHomSheafSmall`: the internal Hom with sections in `m`.
* `AlgebraicGeometry.RingedSite.internalHomSheafSmallFunctor`: it as a functor of its second
  variable.

## Main results

* `DCAG.locallySmall_presheafOfModules_of_essentiallySmall`: on an essentially `m`-small category
  the presheaves of modules with sections in `m` form a locally `m`-small category.
* `AlgebraicGeometry.RingedSite.small_internalHomSheaf_obj`: the sections of
  `internalHomSheaf X A B` are `m`-small.
* `AlgebraicGeometry.RingedSite.internalHomSheafSmallIso`: up to the universe of the sections
  `internalHomSheafSmall X A B` is `internalHomSheaf X A B`.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 0A8X](https://stacks.math.columbia.edu/tag/0A8X)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe m t u₁ v₁ w u v

namespace DCAG

/-! ### Local smallness from essential smallness -/

/-- The functors from an essentially `m`-small category to a locally `m`-small category form a
locally `m`-small category. -/
@[sga "4 I 1.1.1" "more general"]
theorem locallySmall_functor_of_essentiallySmall (C : Type u₁) [Category.{v₁} C]
    [EssentiallySmall.{m} C] (A : Type u) [Category.{v} A] [LocallySmall.{m} A] :
    LocallySmall.{m} (C ⥤ A) :=
  (locallySmall_congr (Equivalence.congrLeft (E := A) (equivSmallModel.{m} C))).mpr inferInstance

/-- The presheaves of modules with sections in `m` on an essentially `m`-small category form a
locally `m`-small category. -/
theorem locallySmall_presheafOfModules_of_essentiallySmall {C : Type u₁} [Category.{v₁} C]
    [EssentiallySmall.{m} C] (Rp : Cᵒᵖ ⥤ RingCat.{w}) :
    LocallySmall.{m} (PresheafOfModules.{m} Rp) :=
  have := locallySmall_functor_of_essentiallySmall.{m} Cᵒᵖ AddCommGrpCat.{m}
  locallySmall_of_faithful.{m} (PresheafOfModules.toPresheaf Rp)

/-! ### Shrinking a presheaf of abelian groups with small values -/

variable {C : Type u₁} [Category.{v₁} C]

/-- A presheaf of abelian groups `P` with `m`-small sections, with `P(X)` replaced by
`Shrink (P(X))`. -/
def shrinkPresheaf (P : Cᵒᵖ ⥤ AddCommGrpCat.{max m t}) [∀ X, Small.{m} (P.obj X)] :
    Cᵒᵖ ⥤ AddCommGrpCat.{m} where
  obj X := AddCommGrpCat.of (Shrink.{m} (P.obj X))
  map {X Y} f := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun x ↦ (Shrink.addEquiv (α := (P.obj Y : Type _))).symm
      ((P.map f).hom (Shrink.addEquiv (α := (P.obj X : Type _)) x))) (by intro a b; simp))
  map_id X := by ext x; simp
  map_comp f g := by ext x; simp

/-- Under `Shrink.addEquiv` the restriction maps of `shrinkPresheaf P` are those of `P`. -/
@[simp]
theorem shrinkPresheaf_map_apply (P : Cᵒᵖ ⥤ AddCommGrpCat.{max m t})
    [∀ X, Small.{m} (P.obj X)] {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (shrinkPresheaf.{m, t} P).obj X) :
    Shrink.addEquiv ((shrinkPresheaf.{m, t} P).map f x) = (P.map f).hom (Shrink.addEquiv x) :=
  (Shrink.addEquiv (α := (P.obj Y : Type _))).apply_symm_apply _

namespace SheafOfModules

/-! ### Shrinking a presheaf of modules with small values -/

variable (Rp : Cᵒᵖ ⥤ RingCat.{w}) (M : PresheafOfModules.{max m t} Rp)
  [∀ X, Small.{m} (M.obj X)]

/-- The sections of the presheaf of abelian groups of `M` are `m`-small. -/
instance small_presheaf_obj (X : Cᵒᵖ) : Small.{m} (M.presheaf.obj X) :=
  inferInstanceAs (Small.{m} (M.obj X))

/-- The `Rp(X)`-module structure on the sections of `shrinkPresheaf M.presheaf` over `X`. -/
instance module_shrinkPresheaf (X : Cᵒᵖ) :
    Module (Rp.obj X) ((shrinkPresheaf.{m, t} M.presheaf).obj X) :=
  inferInstanceAs (Module (Rp.obj X) (Shrink.{m} (M.presheaf.obj X)))

/-- The bijection `Shrink.addEquiv` commutes with the multiplication by scalars. -/
@[simp]
theorem shrinkPresheaf_addEquiv_smul (X : Cᵒᵖ) (r : Rp.obj X)
    (x : (shrinkPresheaf.{m, t} M.presheaf).obj X) :
    Shrink.addEquiv (r • x) = r • Shrink.addEquiv x :=
  map_smul (Shrink.linearEquiv (Rp.obj X) (M.presheaf.obj X)) r x

/-- A presheaf of modules `M` with `m`-small sections, with `M(X)` replaced by `Shrink (M(X))`. -/
def presheafShrink : PresheafOfModules.{m} Rp :=
  PresheafOfModules.ofPresheaf (shrinkPresheaf.{m, t} M.presheaf) (by
    intro X Y f r x
    apply (Shrink.addEquiv (α := (M.presheaf.obj Y : Type _))).injective
    rw [shrinkPresheaf_map_apply, shrinkPresheaf_addEquiv_smul, shrinkPresheaf_addEquiv_smul,
      shrinkPresheaf_map_apply]
    exact M.map_smul f r _)

/-- Up to the universe of the sections `presheafShrink M` is `M`. -/
def presheafShrinkIso :
    (presheafULift.{t} Rp).obj (presheafShrink.{m, t} Rp M) ≅ M :=
  PresheafOfModules.isoMk
    (fun X ↦ (ULift.moduleEquiv.trans
      (Shrink.linearEquiv (Rp.obj X) (M.presheaf.obj X))).toModuleIso)
    (fun {X Y} f ↦ by ext x; exact shrinkPresheaf_map_apply M.presheaf f x.down)

/-! ### Shrinking a sheaf of modules with small values -/

variable {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  (N : _root_.SheafOfModules.{max m t} R) [∀ X, Small.{m} (N.val.obj X)]

/-- A sheaf of modules `N` with `m`-small sections, with `N(X)` replaced by `Shrink (N(X))`. -/
def sheafShrink : _root_.SheafOfModules.{m} R where
  val := presheafShrink.{m, t} R.obj N.val
  isSheaf := Presheaf.isSheaf_of_isSheaf_comp J _ AddCommGrpCat.uliftFunctor.{t}
    ((Presheaf.isSheaf_of_iso_iff
      ((PresheafOfModules.toPresheaf R.obj).mapIso
        (presheafShrinkIso.{m, t} R.obj N.val))).mpr N.isSheaf)

/-- Up to the universe of the sections `sheafShrink N` is `N`. -/
def sheafShrinkIso : (moduleULift.{t} R).obj (sheafShrink.{m, t} R N) ≅ N where
  hom := ⟨(presheafShrinkIso.{m, t} R.obj N.val).hom⟩
  inv := ⟨(presheafShrinkIso.{m, t} R.obj N.val).inv⟩
  hom_inv_id := _root_.SheafOfModules.hom_ext (presheafShrinkIso.{m, t} R.obj N.val).hom_inv_id
  inv_hom_id := _root_.SheafOfModules.hom_ext (presheafShrinkIso.{m, t} R.obj N.val).inv_hom_id

end SheafOfModules

end DCAG

namespace AlgebraicGeometry.RingedSite

/-! ### The internal Hom on an essentially small ringed site -/

variable (X : RingedSite.{u, v, w}) [EssentiallySmall.{m} X.C]

/-- The sections of `internalHomSheaf X A B` are `m`-small if the site is essentially `m`-small. -/
instance small_internalHomSheaf_obj
    (A B : SheafOfModules.{m} (ringSheaf X.O)) (Y : X.Cᵒᵖ) :
    Small.{m} ((internalHomSheaf X A B).val.obj Y) :=
  have := DCAG.locallySmall_presheafOfModules_of_essentiallySmall.{m} (ORestr X.O.obj Y.unop)
  inferInstanceAs (Small.{m} ((restrFun X.O.obj Y.unop).obj (valOf X A) ⟶
    (restrFun X.O.obj Y.unop).obj (valOf X B)))

/-- The internal Hom of two sheaves of `O`-modules with sections in `m` on an essentially `m`-small
ringed site, as a sheaf of `O`-modules with sections in `m`. -/
def internalHomSheafSmall (A B : SheafOfModules.{m} (ringSheaf X.O)) :
    SheafOfModules.{m} (ringSheaf X.O) :=
  DCAG.SheafOfModules.sheafShrink.{m, max u v} (ringSheaf X.O)
    (internalHomSheaf X A B)

/-- Up to the universe of the sections `internalHomSheafSmall X A B` is `internalHomSheaf X A B`. -/
def internalHomSheafSmallIso
    (A B : SheafOfModules.{m} (ringSheaf X.O)) :
    (DCAG.SheafOfModules.moduleULift.{max u v} (ringSheaf X.O)).obj
        (internalHomSheafSmall X A B) ≅
      internalHomSheaf X A B :=
  DCAG.SheafOfModules.sheafShrinkIso.{m, max u v} (ringSheaf X.O)
    (internalHomSheaf X A B)

omit [EssentiallySmall.{m} X.C] in
private theorem internalHomPost_id
    (A B : SheafOfModules.{m} (ringSheaf X.O)) :
    internalHomPost X (A := A) (𝟙 B) = 𝟙 _ := by
  ext U a
  rfl

/-- The functor that sends `B` to the internal Hom `internalHomSheafSmall X A B`. -/
def internalHomSheafSmallFunctor
    (A : SheafOfModules.{m} (ringSheaf X.O)) :
    SheafOfModules.{m} (ringSheaf X.O) ⥤
      SheafOfModules.{m} (ringSheaf X.O) where
  obj B := internalHomSheafSmall X A B
  map {B C} f :=
    (DCAG.SheafOfModules.moduleULiftFullyFaithful.{max u v}
        (ringSheaf X.O)).preimage
      ((internalHomSheafSmallIso X A B).hom ≫ internalHomPost X f ≫
        (internalHomSheafSmallIso X A C).inv)
  map_id B := by
    apply (DCAG.SheafOfModules.moduleULiftFullyFaithful.{max u v}
      (ringSheaf X.O)).map_injective
    simp [internalHomPost_id]
  map_comp {B C D} f g := by
    apply (DCAG.SheafOfModules.moduleULiftFullyFaithful.{max u v}
      (ringSheaf X.O)).map_injective
    simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← internalHomPost_comp X A f g, Category.assoc]

/-- Under `internalHomSheafSmallIso` the morphism that `f` induces is `internalHomPost X f`. -/
theorem moduleULift_map_internalHomSheafSmallFunctor_map
    (A : SheafOfModules.{m} (ringSheaf X.O))
    {B C : SheafOfModules.{m} (ringSheaf X.O)} (f : B ⟶ C) :
    (DCAG.SheafOfModules.moduleULift.{max u v} (ringSheaf X.O)).map
        ((internalHomSheafSmallFunctor X A).map f) =
      (internalHomSheafSmallIso X A B).hom ≫ internalHomPost X f ≫
        (internalHomSheafSmallIso X A C).inv :=
  (DCAG.SheafOfModules.moduleULiftFullyFaithful.{max u v}
    (ringSheaf X.O)).map_preimage _

end AlgebraicGeometry.RingedSite

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafFlatCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.ModulesOnSites.Presheaf.TensorRightSplitExactness
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# Flat covers of sheaves of modules, and exactness of the tensor product

Let `O` be a sheaf of commutative rings on a site `C`. This file develops the flatness theory
of sheaves of `O`-modules needed for Stacks 03EX: *tensoring a short exact sequence of sheaves
of modules whose third term is flat with an arbitrary sheaf of modules again gives a short
exact sequence.*

Three things are built, in dependency order.

**Right exactness of the tensor product.** Tensoring presheaves of modules on the right with a
fixed presheaf of modules preserves all colimits, because colimits of presheaves of modules are
computed sectionwise and tensoring in `ModuleCat` has a right adjoint. The sheaf-level tensor
product `DCAG.SheafOfModules.Tensor.sheafTensor` is "forget to presheaves, tensor, sheafify",
and the forgetful functor does **not** preserve colimits, so the sheaf-level statement is not
formal. It is proved by going through the presheaf-level colimit: the comparison morphism from
the colimit of the underlying presheaves to the underlying presheaf of the colimit sheaf becomes
an isomorphism after sheafification, hence is locally bijective, and
`DCAG.isIso_sheafification_map_tensorRight_map` says that tensoring followed by sheafification
does not see a locally bijective morphism.

**Flat covers (Stacks 03EW).** The free presheaf of modules on the underlying presheaf of sets
of a presheaf of modules `M` surjects onto `M` and is sectionwise free, hence sectionwise flat;
since limits of presheaves of modules are also computed sectionwise, tensoring with it is left
exact. Sheafifying gives an epimorphism onto any sheaf of modules from a **flat** sheaf of
modules: right exactness of its tensor functor is the result above, and left exactness is the
composite of three left exact functors once the free cover is substituted for its sheafification,
which is legitimate because the unit of sheafification is locally bijective.

**Stacks 03EX.** Right exactness already gives exactness in the middle and an epimorphism on the
right, so only injectivity on the left is at issue. Following the source, one resolves `G` by a
flat `G'`, forms the 3-by-3 diagram of the `S`-sequence tensored with `G'' → G' → G`, and chases
it; `DCAG.mono_of_threeByThree` isolates that chase as a statement about an arbitrary abelian
category, proved with `CategoryTheory.Abelian.Pseudoelement`. The symmetry of the tensor product
(`DCAG.tensorObjComm`) is what lets the rows of the diagram — where the morphism varies in the
*second* tensor variable — inherit exactness from the first-variable statements.

## Main definitions

* `DCAG.freeCover` is the free presheaf of modules on the sections of a presheaf of modules,
  and `DCAG.fromFreeCover` the canonical surjection from it, both at module universe equal to
  the ring universe. `DCAG.freeCoverSplit` and `DCAG.fromFreeCoverSplit` are the same two
  at split universes and are what the sheaf-level half uses.
* `DCAG.tensorObjComm` is the symmetry of the objectwise tensor product of presheaves of
  modules, and `DCAG.tensorRightNatTrans` the natural transformation obtained by tensoring a
  morphism in the second variable.
* `DCAG.moduleSheafification` is the sheafification functor for presheaves of modules over the
  sheaf of rings underlying `O`, and `DCAG.tensorRightOf` is `DCAG.presheafTensorRight` with both of
  its module universes set to the module universe of the sheaf-level statements.

## Main results

* `DCAG.preservesColimitsOfSize_tensorRight`: tensoring presheaves of modules on the right
  preserves colimits.
* `DCAG.isColimitSheafTensorRightMapCocone` and
  `DCAG.preservesColimitsOfSize_sheafTensorRight`: the tensor product of sheaves of modules
  is right exact in the first variable.

## Implementation notes

### The module universe

The sheaf-level statements are at module universe `max t w` over a sheaf of rings in
`CommRingCat.{w}`, with `t` free and the site universes `u` and `v` independent of both. The
inequality `w ≤ max t w` is forced, and `max t w` is its general solution; nothing else is
pinned.

What forces it is the **flat cover**, which is a free module. The free module on a set in
`Type z` over a ring in `Type w` has carrier in `Type (max z w)`, so it is an object of
`PresheafOfModules.{z}` only when `w ≤ z`. For a module universe `z` not dominating `w` the
category contains no nonzero free module over `DCAG.ringPresheaf O` at all, so no flat-cover
route to 03EX exists there; `DCAG.sheafTensorRight_shortExact_of_flat` is therefore stated at
the universes where its proof's one universe-sensitive ingredient exists, and not at a free `z`.

Two single-universe declarations of Mathlib would pin the module universe to `w` itself, and
split-universe versions of both are used instead. `PresheafOfModules.freeObj` is stated for a
presheaf of sets in `Type u` over a presheaf of rings in `RingCat.{u}`, one universe serving as
both; `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.FreeSplitUniverse` reruns it as
`PresheafOfModules.freeSplitObj` with the two separated. `MonoidalCategory (ModuleCat.{u} R)` is
stated for a ring carrier in the module category's own `Type u`;
`Preliminaries.ModulesOnSites.TensorRightSplitUniverse` reruns the tensor-hom
adjunction and flatness as `ModuleCat.tensorRightSplit`, and
`Preliminaries.ModulesOnSites.Presheaf.TensorRightSplitExactness` reruns the
sectionwise colimit and limit arguments through it.

The presheaf-level helpers of this file about `DCAG.presheafTensorObj` and `DCAG.tensorMapRight`
(`DCAG.tensorRightNatTrans`, `DCAG.tensorObjComm` and their lemmas) are at a free module
universe `z`: they mention no free module and no monoidal structure, and their proofs are
`TensorProduct.ext` followed by `rfl`.

### The sheafification hypotheses

`HasSheafify` — weak sheafification *together with* left exactness of it — rather than
`HasWeakSheafify` is required, and is what Stacks assumes by working on a site: `ShortExact`
typechecks without any instance, but every tool for proving one needs
`SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf O)` to be abelian, and Mathlib's only
instance for that (`Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian`) is derived from the
sheafification adjunction and requires `HasSheafify`, not merely `HasWeakSheafify`.

At module universe `max t w` those binders are not an independent assumption:
`CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat` and
`CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat` produce all three
from `UnivLE.{max u v, max t w}`, which at `t := max u v` holds unconditionally.
`DCAG.sheafTensorRight_shortExact_of_flat_of_univLE` records that.

### Other choices

The flat cover is built from `PresheafOfModules.freeSplitObj` applied to the presheaf of
sections rather than from `PresheafOfModules.fromFreeYonedaCoproduct`, which is the direct
analogue of the source's `⨁ j_{Uᵢ!} O_{Uᵢ}`: the latter is stated in Mathlib only for a small
category with all four universes equal. The two agree, since the free module on the sections of
`M` is exactly the direct sum over pairs `(U, s)` with `s ∈ M(U)`.

`DCAG.sheafTensorMapRight_eq_zero` names
`CategoryTheory.Functor.preservesZeroMorphisms_of_isLeftAdjoint` explicitly: it is the instance
that typeclass search finds for `(DCAG.moduleSheafification O).PreservesZeroMorphisms`, but
only after exhausting the `Additive` and `Full` routes, which at a split module universe costs
more than the synthesis budget.

## References

* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TensorProduct

universe v u w z t s s'

namespace DCAG

section General

variable {D A B : Type*} [Category D] [Category A] [Category B]

/-- The image under `G` of a leg of a colimit cocone `s`, followed by the image of the
comparison morphism `hs.desc t`, is the image of the corresponding leg of `t`. -/
lemma mapCocone_ι_app_comp_map_desc {K : D ⥤ A} {s : Cocone K} (hs : IsColimit s)
    (G : A ⥤ B) (t : Cocone K) (j : D) :
    (G.mapCocone s).ι.app j ≫ G.map (hs.desc t) = (G.mapCocone t).ι.app j := by
  simp only [Functor.mapCocone_ι_app, ← G.map_comp, hs.fac]

/-- A functor which preserves a colimit cocone turns the comparison morphism to another
colimit cocone into an isomorphism. -/
lemma isIso_map_desc {K : D ⥤ A} {s : Cocone K} (hs : IsColimit s) (G : A ⥤ B)
    [PreservesColimitsOfShape D G] {t : Cocone K} (ht : IsColimit (G.mapCocone t)) :
    IsIso (G.map (hs.desc t)) := by
  rw [(isColimitOfPreserves G hs).uniq (G.mapCocone t) _
    (mapCocone_ι_app_comp_map_desc hs G t)]
  exact ((isColimitOfPreserves G hs).nonempty_isColimit_iff_isIso_desc).1 ⟨ht⟩

/-- Conversely, a functor which preserves a colimit cocone and turns the comparison morphism
to another cocone into an isomorphism sends that cocone to a colimit cocone. -/
noncomputable def isColimitMapCocone {K : D ⥤ A} {s : Cocone K} (hs : IsColimit s)
    (G : A ⥤ B) [PreservesColimitsOfShape D G] (t : Cocone K)
    (h : IsIso (G.map (hs.desc t))) : IsColimit (G.mapCocone t) := by
  haveI : IsIso ((isColimitOfPreserves G hs).desc (G.mapCocone t)) := by
    rw [← (isColimitOfPreserves G hs).uniq (G.mapCocone t) _
      (mapCocone_ι_app_comp_map_desc hs G t)]
    exact h
  exact (isColimitOfPreserves G hs).ofPointIso

end General

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- Tensoring presheaves of modules on the right with `F` preserves colimits. -/
instance preservesColimitsOfSize_tensorRight (F : PresheafOfModules.{w} (ringPresheaf O)) :
    PreservesColimitsOfSize.{w, w}
      (presheafTensorRight F : PresheafOfModules.{w} (ringPresheaf O) ⥤ _) where
  preservesColimitsOfShape := ⟨⟨fun hc ↦ ⟨by
    refine PresheafOfModules.evaluationJointlyReflectsColimits _ _ (fun X ↦ ?_)
    haveI : PreservesColimits (MonoidalCategory.tensorRight
        (show ModuleCat.{w} ((ringPresheaf O).obj X) from F.obj X)) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
    exact isColimitOfPreserves (MonoidalCategory.tensorRight
      (show ModuleCat.{w} ((ringPresheaf O).obj X) from F.obj X))
      (isColimitOfPreserves (PresheafOfModules.evaluation _ X) hc)⟩⟩⟩

/-- Tensoring presheaves of modules on the right with `F` preserves finite colimits. -/
instance preservesFiniteColimits_tensorRight (F : PresheafOfModules.{w} (ringPresheaf O)) :
    PreservesFiniteColimits
      (presheafTensorRight F : PresheafOfModules.{w} (ringPresheaf O) ⥤ _) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- Tensoring on the right, as a functor of the *second* variable: the natural
transformation `presheafTensorRight N ⟶ presheafTensorRight N'` induced by `α : N ⟶ N'`. -/
noncomputable def tensorRightNatTrans {N N' : PresheafOfModules.{z} (ringPresheaf O)}
    (α : N ⟶ N') :
    (presheafTensorRight N : PresheafOfModules.{z} (ringPresheaf O) ⥤ _) ⟶ presheafTensorRight N'
      where
  app M := tensorMapRight M α
  naturality _ _ _ := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    rfl

/-- The component of `DCAG.tensorRightNatTrans α` at `M` is `DCAG.tensorMapRight M α`. -/
@[simp]
lemma tensorRightNatTrans_app {N N' : PresheafOfModules.{z} (ringPresheaf O)} (α : N ⟶ N')
    (M : PresheafOfModules.{z} (ringPresheaf O)) :
    (tensorRightNatTrans α).app M = tensorMapRight M α := rfl

section Sheaf

variable {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max t w}]
  [HasWeakSheafify J AddCommGrpCat.{max t w}]

/-- Sheafification of presheaves of modules over the sheaf of rings underlying `O`. -/
noncomputable abbrev moduleSheafification
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (O : Sheaf J CommRingCat.{w}) :
    PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj ⥤
      SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O) :=
  PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)

variable (O : Sheaf J CommRingCat.{w})

/-- The identity of the presheaf of rings underlying `O`, viewed as the locally bijective
comparison morphism to the underlying presheaf of the associated sheaf of rings. This is the
form in which the sheafification functor for presheaves of modules consumes it. -/
noncomputable abbrev ringSheafCompare
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    ringPresheaf O.obj ⟶ (DCAG.SheafOfModules.Tensor.ringSheaf O).obj :=
  𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj

-- The two sheafification binders of this section are omitted so that the universe `t`, which
-- occurs in them and nowhere in the conclusions, does not become an undeterminable parameter
-- of these two instances: with it present, typeclass synthesis cannot use them at all.
omit [J.WEqualsLocallyBijective AddCommGrpCat.{max t w}]
  [HasWeakSheafify J AddCommGrpCat.{max t w}] in
/-- The morphism `DCAG.ringSheafCompare O` is locally injective. -/
instance isLocallyInjective_ringSheafCompare :
    Presheaf.IsLocallyInjective J (ringSheafCompare O) :=
  Presheaf.isLocallyInjective_of_injective _ _ fun _ _ _ h ↦ h

omit [J.WEqualsLocallyBijective AddCommGrpCat.{max t w}]
  [HasWeakSheafify J AddCommGrpCat.{max t w}] in
/-- The morphism `DCAG.ringSheafCompare O` is locally surjective. -/
instance isLocallySurjective_ringSheafCompare :
    Presheaf.IsLocallySurjective J (ringSheafCompare O) :=
  Presheaf.isLocallySurjective_of_surjective _ _ fun _ b ↦ ⟨b, rfl⟩

/-- `DCAG.presheafTensorRight` with both of its module universes set to `max t w`, which makes it an
endofunctor and is the shape in which the sheaf-level statements use it. -/
noncomputable abbrev tensorRightOf
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (N : PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj ⥤
      PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj :=
  presheafTensorRight N

/-- Tensoring presheaves of modules on the right with `N` preserves colimits. -/
instance preservesColimitsOfSize_tensorRightOf
    (N : PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PreservesColimitsOfSize.{max t w, max t w} (tensorRightOf O N) :=
  preservesColimitsOfSize_tensorRight_split (O := O.obj) N

/-- Tensoring presheaves of modules on the right with `N` preserves finite colimits. -/
instance preservesFiniteColimits_tensorRightOf
    (N : PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PreservesFiniteColimits (tensorRightOf O N) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- Sheafifying the underlying presheaf of modules of a sheaf of modules gives it back:
the counit of the sheafification adjunction is an isomorphism. -/
noncomputable def forgetCompModuleSheafificationIso :
    SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙ moduleSheafification O ≅
      𝟭 _ := by
  have e := asIso ((PresheafOfModules.sheafificationAdjunction
    (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).counit)
  exact e

/-- **The tensor product of sheaves of modules is right exact in the first variable.**

A colimit cocone of sheaves of modules stays a colimit after tensoring with a fixed sheaf of
modules. The forgetful functor to presheaves of modules does *not* preserve colimits, so the
proof goes through the presheaf-level colimit: the comparison morphism from it to the
underlying presheaf of the colimit sheaf is locally bijective, and
`DCAG.isIso_sheafification_map_tensorRight_map` says that tensoring and then sheafifying
does not see a locally bijective morphism in the first variable. -/
@[ega "0 4.1.5" "partial"]
noncomputable def isColimitSheafTensorRightMapCocone
    (F : SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    {D : Type s} [Category.{s'} D]
    {K : D ⥤ SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    [HasColimitsOfShape D
      (PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)]
    [PreservesColimitsOfShape D (tensorRightOf O F.val)]
    (c : Cocone K) (hc : IsColimit c) :
    IsColimit (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max t w, max t w} O).flip.obj
      F).mapCocone c) := by
  have hP : IsColimit (colimit.cocone
      (K ⋙ SheafOfModules.forget.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O))) :=
    colimit.isColimit _
  haveI : PreservesColimitsOfShape D
      (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙ moduleSheafification O) :=
    preservesColimitsOfShape_of_natIso (forgetCompModuleSheafificationIso O).symm
  haveI hu : IsIso ((moduleSheafification O).map
      (hP.desc ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O)).mapCocone c))) :=
    isIso_map_desc hP (moduleSheafification O) (isColimitOfPreserves
      (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
        moduleSheafification O) hc)
  have hW := W_toPresheaf_map_of_isIso (O := O.obj) (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
    (ringSheafCompare O) _ hu
  haveI := hW.isLocallyInjective
  haveI := hW.isLocallySurjective
  haveI : PreservesColimitsOfSize.{s', s} (DCAG.SheafOfModules.Tensor.sheafification O) :=
    (DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).leftAdjoint_preservesColimits
  refine isColimitMapCocone hP
    (tensorRightOf O F.val ⋙ DCAG.SheafOfModules.Tensor.sheafification O)
    ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O)).mapCocone c) ?_
  rw [DCAG.SheafOfModules.Tensor.sheafification_def]
  exact isIso_sheafification_map_tensorRight_map (O := O.obj)
    (R := DCAG.SheafOfModules.Tensor.ringSheaf O) (N := F.val) (ringSheafCompare O)
    (hP.desc ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O)).mapCocone c))

/-- Tensoring sheaves of modules on the right with `F` preserves colimits. -/
instance preservesColimitsOfSize_sheafTensorRight
    (F : SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PreservesColimitsOfSize.{max t w, max t w}
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max t w, max t w} O).flip.obj F) where
  preservesColimitsOfShape :=
    ⟨⟨fun hc ↦ ⟨isColimitSheafTensorRightMapCocone O F _ hc⟩⟩⟩

/-- Tensoring sheaves of modules on the right with `F` preserves finite colimits. -/
instance preservesFiniteColimits_sheafTensorRight
    (F : SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max t w, max t w} O).flip.obj F) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

section FlatCover

variable [HasSheafify J AddCommGrpCat.{max t w}]
  (G : SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O))

/-- Sheafifying the underlying presheaf of modules of a sheaf of modules returns it. -/
noncomputable def sheafifyValIso : (moduleSheafification O).obj G.val ≅ G :=
  (forgetCompModuleSheafificationIso O).app G

end FlatCover

end Sheaf

/-! ### The sheafification hypotheses discharged by the universe inequality

The sheafification binders of the previous section are not an extra assumption on top of
`max u v ≤ max t w`: they follow from it. This section records that, so that `max t w` is
visibly a universe at which Stacks 03EX is available rather than one at which it might be
vacuous. -/

end DCAG

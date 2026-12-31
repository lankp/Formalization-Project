/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/
RestrictionPreservesInjectivesEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionExact
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.Categories.Comma.Over.EssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactness
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# The extension by zero preserves monomorphisms, for essentially small sites

Let `(C, J)` be an essentially small site whose objects may lie in a larger universe than its
morphisms, `R` a sheaf of rings on it and `U` an object of `C`. The restriction of sheaves of
`R`-modules to `C/U` has a left adjoint, the extension by zero. It is the sheafification of a
presheaf whose sections over `V` are the direct sum of the modules `G(φ)` over all `φ : V ⟶ U`. So
it preserves monomorphisms.

## Main definitions

* `DCAG.Sites.ExtensionByZero.OfEssentiallySmall.extensionByZeroPresheafSectionIso`: the sections
  over `V` of the presheaf.

## Main results

* `DCAG.Sites.ExtensionByZero.OfEssentiallySmall.extensionByZero_preservesMonomorphisms`: the
  extension by zero preserves monomorphisms.

## References

* [Stacks Project, Tag 03DI](https://stacks.math.columbia.edu/tag/03DI)
* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero.OfEssentiallySmall

universe u c

variable {C : Type c} [Category.{u} C] [EssentiallySmall.{u} C]
  (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) (U : C)

/-- The family of the modules `G(φ)`, for `φ : V ⟶ U`. -/
abbrev extensionByZeroSummands (G : SheafOfModules.{u} (R.over U)) (V : C) :
    (V ⟶ U) → ModuleCat (R.obj.obj (op V)) :=
  fun φ ↦ G.val.obj (op (Over.mk φ))

variable (S : Cᵒᵖ ⥤ RingCat.{u})

/-- The restriction of presheaves of modules to `C/U` has a left adjoint. -/
instance presheafRestrictionIsRightAdjoint :
    (PresheafOfModules.pushforward.{u} (F := Over.forget U)
      (𝟙 ((Over.forget U).op ⋙ S))).IsRightAdjoint :=
  PresheafOfModules.isRightAdjoint_pushforward_of_essentiallySmall.{u} _

/-- The restriction to `C/U` of presheaves of modules over a sheaf of rings has a left adjoint. -/
instance presheafRestrictionSheafIsRightAdjoint :
    (PresheafOfModules.pushforward.{u} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).IsRightAdjoint :=
  presheafRestrictionIsRightAdjoint U R.obj

/-- The sections over `V` of the presheaf whose sheafification is the extension by zero of `G` are
the direct sum of the modules `G(φ)` over all `φ : V ⟶ U`. See [Stacks, Tag 03DI]. -/
noncomputable def extensionByZeroPresheafSectionIso
    (G : SheafOfModules.{u} (R.over U)) (V : C) :
    ((PresheafOfModules.pullback.{u} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).obj G.val).obj (op V) ≅
      (∐ extensionByZeroSummands J R U G V) := by
  let comparison : (∐ extensionByZeroSummands J R U G V) ⟶
      ((PresheafOfModules.pullback.{u} (F := Over.forget U) (R := R.obj)
        (S := (R.over U).obj) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).obj
          G.val).obj (op V) :=
    Sigma.desc fun φ ↦
      (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
        (F := Over.forget U) (R := R.obj) (S := (R.over U).obj)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).unit.app G.val).app
          (op (Over.mk φ)))
  have : IsIso comparison := by
    change IsIso (((PresheafOfModules.evaluation R.obj (op V)).mapIso
      (directSumPresheafIso U R.obj G.val)).hom)
    infer_instance
  exact (asIso comparison).symm

/-- On the summand of `φ : V ⟶ U`, the inverse of `extensionByZeroPresheafSectionIso` is the unit of
the adjunction for presheaves at `φ`. -/
theorem extensionByZeroPresheafSectionIso_inv_ι
    (G : SheafOfModules.{u} (R.over U)) (V : C) (φ : V ⟶ U) :
    HEq (Limits.Sigma.ι (extensionByZeroSummands J R U G V) φ ≫
      (extensionByZeroPresheafSectionIso J R U G V).inv)
    (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
      (F := Over.forget U) (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).unit.app G.val).app
        (op (Over.mk φ))) :=
  heq_of_eq (Sigma.ι_comp_desc _ φ)

variable [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction of sheaves of modules to `C/U` has a left adjoint, the extension by zero. -/
instance sheafRestrictionIsRightAdjoint :
    (SheafOfModules.pushforward.{u} (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).IsRightAdjoint :=
  have := presheafRestrictionSheafIsRightAdjoint J R U
  (SheafOfModules.PullbackConstruction.adjunction.{u}
    (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).isRightAdjoint

/-- The map between the direct sums over all `φ : V ⟶ U` of the modules `G(φ)` and `H(φ)` that a
morphism `f : G ⟶ H` induces. -/
noncomputable def extensionByZeroSummandsMap {G H : SheafOfModules.{u} (R.over U)}
    (f : G ⟶ H) (V : C) :
    (∐ extensionByZeroSummands J R U G V) ⟶ (∐ extensionByZeroSummands J R U H V) :=
  Limits.Sigma.map
    (g := extensionByZeroSummands J R U G V)
    (f := extensionByZeroSummands J R U H V)
    (fun φ ↦ (f.val.app (op (Over.mk φ)) :
      extensionByZeroSummands J R U G V φ ⟶ extensionByZeroSummands J R U H V φ))

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- If `f` is a monomorphism, then so is `extensionByZeroSummandsMap`. -/
lemma extensionByZeroSummandsMap_mono {G H : SheafOfModules.{u} (R.over U)}
    (f : G ⟶ H) (V : C) [Mono f] :
    Mono (extensionByZeroSummandsMap J R U f V) := by
  have hval : Mono f.val := by
    change Mono ((SheafOfModules.forget (R.over U)).map f)
    infer_instance
  exact DCAG.Sites.OverModules.mono_sigmaMap _ fun φ ↦
    (ModuleCat.mono_iff_injective _).2 (PresheafOfModules.injective_of_mono f.val (op (Over.mk φ)))

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The isomorphism `extensionByZeroPresheafSectionIso` is natural in the sheaf of modules. -/
lemma extensionByZeroSectionMap_naturality
    {G H : SheafOfModules.{u} (R.over U)} (f : G ⟶ H) (V : C) :
    ((PresheafOfModules.pullback.{u} (F := Over.forget U)
        (R := R.obj) (S := (R.over U).obj)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).map f.val).app (op V) ≫
      (extensionByZeroPresheafSectionIso J R U H V).hom =
      (extensionByZeroPresheafSectionIso J R U G V).hom ≫
      extensionByZeroSummandsMap J R U f V := by
  let eH := extensionByZeroPresheafSectionIso J R U H V
  let adj := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := Over.forget U)
    (R := R.obj) (S := (R.over U).obj) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom
  refine (Iso.inv_comp_eq (extensionByZeroPresheafSectionIso J R U G V)).1
    (Sigma.hom_ext _ _ fun φ ↦ ?_)
  have hG := eq_of_heq (extensionByZeroPresheafSectionIso_inv_ι J R U G V φ)
  have hH : (adj.unit.app H.val).app (op (Over.mk φ)) ≫ eH.hom =
      Sigma.ι (extensionByZeroSummands J R U H V) φ :=
    ((Iso.comp_inv_eq eH).1
      (eq_of_heq (extensionByZeroPresheafSectionIso_inv_ι J R U H V φ))).symm
  have hf := congrArg (fun g ↦ g.app (op (Over.mk φ))) (adj.unit.naturality f.val)
  have hι := Limits.Sigma.ι_map (g := extensionByZeroSummands J R U G V)
    (f := extensionByZeroSummands J R U H V)
    (fun ψ ↦ (f.val.app (op (Over.mk ψ)) :
      extensionByZeroSummands J R U G V ψ ⟶ extensionByZeroSummands J R U H V ψ)) φ
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _ ≫ eH.hom) hG).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eH.hom) hf.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (f.val.app (op (Over.mk φ)) ≫ ·) hH).trans hι.symm)))))

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A monomorphism of sheaves of modules on `C/U` induces a monomorphism of the presheaves whose
sheafifications are the extensions by zero. -/
lemma extensionByZeroPresheaf_map_mono {G H : SheafOfModules.{u} (R.over U)}
    (f : G ⟶ H) [Mono f] :
    Mono ((PresheafOfModules.pullback.{u} (F := Over.forget U)
      (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).map f.val) := by
  apply PresheafOfModules.mono_of_injective
  rintro ⟨V⟩
  rw [← ModuleCat.mono_iff_injective,
    (Iso.eq_comp_inv _).2 (extensionByZeroSectionMap_naturality J R U f V)]
  have := extensionByZeroSummandsMap_mono J R U f V
  infer_instance

/-- The extension by zero of sheaves of modules from `C/U` preserves monomorphisms. -/
lemma extensionByZero_preservesMonomorphisms :
    Functor.PreservesMonomorphisms (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) := by
  have := presheafRestrictionSheafIsRightAdjoint J R U
  have : HasSheafify J AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{u} J AddCommGrpCat.{u}
  refine ⟨fun {G H} f _ ↦ ?_⟩
  have := extensionByZeroPresheaf_map_mono J R U f
  let e := SheafOfModules.pullbackIso (𝟙 (R.over U))
  have hcomp : Mono ((SheafOfModules.forget (R.over U) ⋙
      PresheafOfModules.pullback.{u} (F := Over.forget U)
        (R := R.obj) (S := (R.over U).obj)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom ⋙
      PresheafOfModules.sheafification (𝟙 R.obj)).map f) := by
    change Mono ((PresheafOfModules.sheafification (𝟙 R.obj)).map
      ((PresheafOfModules.pullback.{u} (F := Over.forget U)
        (R := R.obj) (S := (R.over U).obj)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).map f.val))
    infer_instance
  rw [← NatIso.naturality_2 e f]
  infer_instance

end DCAG.Sites.ExtensionByZero.OfEssentiallySmall

end

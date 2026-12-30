/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.ExtensionByZeroAdjunction
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Pullback
import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Extension by zero of sheaves of modules is exact

Let `U` be an object of a ringed site `(C, O)` and `j_!` the extension by zero from `C/U`.

## Main definitions

* `DCAG.Sites.ExtensionByZero.extensionByZeroSummandsMap`: the map induced by a morphism of sheaves
  on the direct sums that define `j_!`.

## Main results

* `DCAG.Sites.ExtensionByZero.extensionByZero_exact`: `j_!` is exact.
* `DCAG.Sites.ExtensionByZero.extensionByZero_exact_iff`: a short complex on `C/U` is exact if and
  only if its extension by zero is.

## References

* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
* [Stacks Project, Tag 0E8G](https://stacks.math.columbia.edu/tag/0E8G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero

universe u

/-- A coproduct of monomorphisms of modules is a monomorphism: Grothendieck's axiom AB4 for
`ModuleCat`, specialized to the map of coproducts induced by a family of maps. -/
lemma mono_sigmaMap {R : Type u} [Ring R] {ι : Type u} {A B : ι → ModuleCat.{u} R}
    (p : ∀ i, A i ⟶ B i) (hp : ∀ i, Mono (p i)) : Mono (Limits.Sigma.map p) := by
  have happ : ∀ X : Discrete ι, Mono ((Discrete.natTrans
      (F := Discrete.functor A) (G := Discrete.functor B)
      fun X : Discrete ι => p X.as).app X) := fun ⟨i⟩ => hp i
  have : Mono (Discrete.natTrans (F := Discrete.functor A) (G := Discrete.functor B)
      fun X : Discrete ι => p X.as) := NatTrans.mono_of_mono_app _
  change Mono ((colim (J := Discrete ι) (C := ModuleCat.{u} R)).map
    (Discrete.natTrans (F := Discrete.functor A) (G := Discrete.functor B)
      fun X : Discrete ι => p X.as))
  infer_instance

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
  (R : Sheaf J RingCat.{u}) (U : C)
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction of sheaves of modules along `Over.forget U` has a left adjoint, namely
extension by zero. -/
@[stacks 03DI "restriction to C/U has a left adjoint"]
instance sheafRestrictionIsRightAdjoint :
    (SheafOfModules.pushforward.{u} (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).IsRightAdjoint :=
  have := presheafRestrictionIsRightAdjoint J R U
  (SheafOfModules.PullbackConstruction.adjunction.{u}
    (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).isRightAdjoint

/-- The map of direct sums induced on the sections over `V` of the extension-by-zero presheaf by
a map `f : G ⟶ H` of sheaves of `R_U`-modules: on the summand indexed by `φ : V ⟶ U` it is the
component of `f` at `φ`. -/
noncomputable def extensionByZeroSummandsMap {G H : SheafOfModules.{u} (R.over U)}
    (f : G ⟶ H) (V : C) :
    (∐ extensionByZeroSummands J R U G V) ⟶ (∐ extensionByZeroSummands J R U H V) :=
  Limits.Sigma.map
    (g := extensionByZeroSummands J R U G V)
    (f := extensionByZeroSummands J R U H V)
    (fun φ => (f.val.app (op (Over.mk φ)) :
      extensionByZeroSummands J R U G V φ ⟶ extensionByZeroSummands J R U H V φ))

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- `extensionByZeroSummandsMap` is a monomorphism as soon as `f` is: each summand component is
a monomorphism of modules, and `ModuleCat` satisfies AB4. -/
lemma extensionByZeroSummandsMap_mono {G H : SheafOfModules.{u} (R.over U)}
    (f : G ⟶ H) (V : C) [Mono f] :
    Mono (extensionByZeroSummandsMap J R U f V) := by
  have hval : Mono f.val := by
    change Mono ((SheafOfModules.forget (R.over U)).map f)
    infer_instance
  refine mono_sigmaMap _ fun φ => ?_
  exact (ModuleCat.mono_iff_injective _).2
    (PresheafOfModules.injective_of_mono f.val (op (Over.mk φ)))

/-- `extensionByZeroPresheafSectionIso_inv_ι` as an equality of morphisms of modules. -/
private lemma sigma_ι_comp_sectionIso_inv (G : SheafOfModules.{u} (R.over U)) (V : C)
    (φ : V ⟶ U) :
    Sigma.ι (extensionByZeroSummands J R U G V) φ ≫
      (extensionByZeroPresheafSectionIso J R U G V).inv =
    ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := Over.forget U)
      (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).unit.app G.val).app
        (op (Over.mk φ)) :=
  eq_of_heq (extensionByZeroPresheafSectionIso_inv_ι J R U G V φ)

/-- The direct-sum formula of Stacks 03DI is natural in the sheaf of modules: the map induced by
`f : G ⟶ H` on the sections of the extension-by-zero presheaf over `V` is
`extensionByZeroSummandsMap`. -/
lemma extensionByZeroSectionMap_naturality
    {G H : SheafOfModules.{u} (R.over U)} (f : G ⟶ H) (V : C) :
    ((PresheafOfModules.pullback.{u} (F := Over.forget U)
        (R := R.obj) (S := (R.over U).obj)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).map f.val).app (op V) ≫
      (extensionByZeroPresheafSectionIso J R U H V).hom =
      (extensionByZeroPresheafSectionIso J R U G V).hom ≫
      extensionByZeroSummandsMap J R U f V := by
  let eG := extensionByZeroPresheafSectionIso J R U G V
  let eH := extensionByZeroPresheafSectionIso J R U H V
  let P : PresheafOfModules (R.over U).obj ⥤ PresheafOfModules R.obj :=
    PresheafOfModules.pullback.{u} (F := Over.forget U)
      (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom
  let adj : P ⊣ PresheafOfModules.pushforward.{u} (F := Over.forget U)
      (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom :=
    PresheafOfModules.pullbackPushforwardAdjunction.{u}
      (F := Over.forget U) (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom
  apply (Iso.inv_comp_eq eG).1
  apply Sigma.hom_ext
  intro φ
  have hG' := sigma_ι_comp_sectionIso_inv J R U G V φ
  have hnat' :
      ((adj.unit.app G.val).app (op (Over.mk φ))) ≫ (P.map f.val).app (op V) =
        f.val.app (op (Over.mk φ)) ≫ ((adj.unit.app H.val).app (op (Over.mk φ))) :=
    (congrArg (fun g => g.app (op (Over.mk φ))) (adj.unit.naturality f.val)).symm
  have hUnit : ((adj.unit.app H.val).app (op (Over.mk φ))) ≫ eH.hom =
      Sigma.ι (extensionByZeroSummands J R U H V) φ :=
    ((Iso.comp_inv_eq eH).1 (sigma_ι_comp_sectionIso_inv J R U H V φ)).symm
  have hι : (f.val.app (op (Over.mk φ)) :
        extensionByZeroSummands J R U G V φ ⟶ extensionByZeroSummands J R U H V φ) ≫
      Sigma.ι (extensionByZeroSummands J R U H V) φ =
      Sigma.ι (extensionByZeroSummands J R U G V) φ ≫
        extensionByZeroSummandsMap J R U f V :=
    (Limits.Sigma.ι_map (g := extensionByZeroSummands J R U G V)
      (f := extensionByZeroSummands J R U H V)
      (fun ψ => (f.val.app (op (Over.mk ψ)) :
        extensionByZeroSummands J R U G V ψ ⟶ extensionByZeroSummands J R U H V ψ)) φ).symm
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun x => x ≫ ((P.map f.val).app (op V) ≫ eH.hom)) hG').trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun x => x ≫ eH.hom) hnat').trans
          ((Category.assoc _ _ _).trans
            ((congrArg (fun x => f.val.app (op (Over.mk φ)) ≫ x) hUnit).trans hι)))))

/-- Extension by zero preserves monomorphisms. -/
lemma extensionByZero_preservesMonomorphisms :
    Functor.PreservesMonomorphisms (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) := by
  have := presheafRestrictionIsRightAdjoint J R U
  constructor
  intro G H f hf
  have hP : Mono ((PresheafOfModules.pullback.{u} (F := Over.forget U)
      (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).map f.val) := by
    apply PresheafOfModules.mono_of_injective
    intro X
    let V := unop X
    rw [← ModuleCat.mono_iff_injective]
    have hcomp :
        ((PresheafOfModules.pullback.{u} (F := Over.forget U)
          (R := R.obj) (S := (R.over U).obj)
          (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).map f.val).app (op V) =
        ((extensionByZeroPresheafSectionIso J R U G V).hom ≫
          extensionByZeroSummandsMap J R U f V) ≫
            (extensionByZeroPresheafSectionIso J R U H V).inv :=
      (Iso.eq_comp_inv _).2 (extensionByZeroSectionMap_naturality J R U f V)
    have hσ : Mono (extensionByZeroSummandsMap J R U f V) :=
      have : Mono f := hf
      extensionByZeroSummandsMap_mono J R U f V
    have hmono : Mono (((extensionByZeroPresheafSectionIso J R U G V).hom ≫
        extensionByZeroSummandsMap J R U f V) ≫
          (extensionByZeroPresheafSectionIso J R U H V).inv) := by
      have := hσ
      infer_instance
    rw [hcomp]
    exact hmono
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
    have : Mono ((PresheafOfModules.pullback.{u} (F := Over.forget U)
        (R := R.obj) (S := (R.over U).obj)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).map f.val) := hP
    infer_instance
  have hmap : (SheafOfModules.pullback.{u} (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).map f =
      (e.app G).hom ≫ ((SheafOfModules.forget (R.over U) ⋙
        PresheafOfModules.pullback.{u} (F := Over.forget U)
          (R := R.obj) (S := (R.over U).obj)
          (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom ⋙
        PresheafOfModules.sheafification (𝟙 R.obj)).map f) ≫ (e.app H).inv := by
    apply (cancel_mono (e.app H).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact e.hom.naturality f
  rw [hmap]
  have : Mono ((SheafOfModules.forget (R.over U) ⋙
      PresheafOfModules.pullback.{u} (F := Over.forget U)
        (R := R.obj) (S := (R.over U).obj)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom ⋙
      PresheafOfModules.sheafification (𝟙 R.obj)).map f) := hcomp
  infer_instance

/-- **Stacks 03DJ.** Extension by zero of sheaves of modules along the localization `C/U ⟶ C`
is exact. -/
@[stacks 03DJ,
  stacks 04IX "extension by zero"]
theorem extensionByZero_exact :
    exactFunctor _ _ (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) := by
  have := presheafRestrictionIsRightAdjoint J R U
  rw [exactFunctor_iff]
  refine ⟨?_, ?_⟩
  · let F := SheafOfModules.pullback.{u} (F := Over.forget U)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
    let adj := SheafOfModules.pullbackPushforwardAdjunction
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
    have : (SheafOfModules.pushforward.{u} (F := Over.forget U)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).Additive := by
      constructor
      intro X Y f g
      ext V x
      rfl
    have : F.Additive := adj.left_adjoint_additive
    have : Functor.PreservesMonomorphisms F := extensionByZero_preservesMonomorphisms J R U
    have : PreservesColimits F := adj.leftAdjoint_preservesColimits
    have : Functor.PreservesHomology F :=
      Functor.preservesHomology_of_preservesMonos_and_cokernels F
    exact Functor.preservesFiniteLimits_of_preservesHomology F
  · let F := SheafOfModules.pullback.{u} (F := Over.forget U)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
    have : PreservesColimitsOfSize.{0, 0} F :=
      (SheafOfModules.pullbackPushforwardAdjunction
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).leftAdjoint_preservesColimits
    exact PreservesColimitsOfSize.preservesFiniteColimits F

/-- Extension by zero preserves finite limits. -/
instance instPreservesFiniteLimitsExtensionByZero :
    PreservesFiniteLimits (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) :=
  ((exactFunctor_iff _).mp (extensionByZero_exact J R U)).1

end DCAG.Sites.ExtensionByZero

-- ===== merged from DCAG.Ch18.Sec19.ExtensionByZeroReflectsExactness =====

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero

universe u

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
  (R : Sheaf J RingCat.{u}) (U : C)
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The unit of the presheaf extension/restriction adjunction is a monomorphism: on the
sections over an object `V ⟶ U` of the slice site it is the inclusion of the summand of
`∐ extensionByZeroSummands` indexed by that object. -/
private lemma presheafUnit_mono (G : SheafOfModules.{u} (R.over U)) :
    Mono ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := Over.forget U)
      (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).unit.app G.val) := by
  apply PresheafOfModules.mono_of_injective
  intro X
  have hinj : Function.Injective (ConcreteCategory.hom
      (Sigma.ι (extensionByZeroSummands J R U G X.unop.left) X.unop.hom ≫
        (extensionByZeroPresheafSectionIso J R U G X.unop.left).inv)) := by
    apply (ModuleCat.mono_iff_injective _).1
    infer_instance
  rw [sigma_ι_comp_sectionIso_inv J R U G X.unop.left X.unop.hom] at hinj
  exact hinj

/-- The unit of the extension-by-zero/restriction adjunction of *sheaves* of modules is a
monomorphism: the presheaf-level unit is injective and sheafification is locally injective,
which on a separated presheaf is injectivity. -/
private theorem unit_mono
    [(PresheafOfModules.pushforward.{u} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).IsRightAdjoint]
    (G : SheafOfModules.{u} (R.over U)) :
    Mono ((SheafOfModules.PullbackConstruction.adjunction.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).unit.app G) := by
  let pAdj := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := Over.forget U)
    (R := R.obj) (S := (R.over U).obj) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom
  let P := (PresheafOfModules.pullback.{u} (F := Over.forget U) (R := R.obj)
    (S := (R.over U).obj) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).obj G.val
  let sAdj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  let A := SheafOfModules.PullbackConstruction.adjunction.{u}
    (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
  let push := PresheafOfModules.pushforward.{u} (F := Over.forget U) (R := R.obj)
    (S := (R.over U).obj) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom
  have hform : (SheafOfModules.forget (R.over U)).map (A.unit.app G) =
      pAdj.unit.app G.val ≫ push.map (sAdj.unit.app P) := by
    dsimp [A, P, pAdj, sAdj, push, SheafOfModules.PullbackConstruction.adjunction,
      Adjunction.mkOfHomEquiv]
    rfl
  -- the presheaf-level unit is injective, hence locally injective
  have hp : Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf (R.over U).obj).map (pAdj.unit.app G.val)) := by
    have hpm : Mono (pAdj.unit.app G.val) := presheafUnit_mono J R U G
    have hm : Mono ((PresheafOfModules.toPresheaf (R.over U).obj).map
        (pAdj.unit.app G.val)) :=
      Functor.map_mono (PresheafOfModules.toPresheaf (R.over U).obj) (pAdj.unit.app G.val)
    exact Presheaf.isLocallyInjective_of_injective _ _ fun X =>
      (AddCommGrpCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hm X)
  -- the unit of sheafification is locally injective, and restriction to the slice site is
  -- along a cocontinuous functor, so it stays locally injective there
  have hs : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf R.obj).map (sAdj.unit.app P)) := by
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact (J.W_toSheafify P.presheaf).isLocallyInjective
  let ψ := (PresheafOfModules.toPresheaf R.obj).map (sAdj.unit.app P)
  have hs' : Presheaf.IsLocallyInjective (J.over U)
      (Functor.whiskerLeft (Over.forget U).op ψ) :=
    Presheaf.isLocallyInjective_whisker (J.over U) J (Over.forget U) ψ
  have hpush : (PresheafOfModules.toPresheaf (R.over U).obj).map
      (push.map (sAdj.unit.app P)) = Functor.whiskerLeft (Over.forget U).op ψ := rfl
  have hpushlocal : Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf (R.over U).obj).map
        (push.map (sAdj.unit.app P))) := by
    rwa [hpush]
  have hcomp : Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf (R.over U).obj).map
        (pAdj.unit.app G.val ≫ push.map (sAdj.unit.app P))) := by
    have hcomp' : Presheaf.IsLocallyInjective (J.over U)
        ((PresheafOfModules.toPresheaf (R.over U).obj).map (pAdj.unit.app G.val) ≫
          (PresheafOfModules.toPresheaf (R.over U).obj).map
            (push.map (sAdj.unit.app P))) := inferInstance
    simpa only [Functor.map_comp] using hcomp'
  -- the source is a sheaf, hence separated, so local injectivity is injectivity
  let Fsrc := (SheafOfModules.toSheaf (R.over U)).obj G
  let f := (SheafOfModules.toSheaf (R.over U)).map (A.unit.app G)
  let fP := (sheafToPresheaf (J.over U) AddCommGrpCat.{u}).map f
  have hsep : Presieve.IsSeparated (J.over U)
      (Fsrc.obj ⋙ CategoryTheory.forget AddCommGrpCat.{u}) := by
    intro X S hS _ t₁ t₂ h₁ h₂
    exact Fsrc.property.isSeparated X S hS t₁ t₂ fun Y g hg => (h₁ g hg).trans (h₂ g hg).symm
  have hlocalP : Presheaf.IsLocallyInjective (J.over U) fP := by
    change Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf (R.over U).obj).map
        ((SheafOfModules.forget (R.over U)).map (A.unit.app G)))
    rw [hform]
    exact hcomp
  have hmonoP : Mono fP :=
    (NatTrans.mono_iff_mono_app fP).2 fun X =>
      (AddCommGrpCat.mono_iff_injective _).2
        ((Presheaf.isLocallyInjective_iff_injective_of_separated (J.over U) fP hsep).mp
          hlocalP X)
  exact Functor.mono_of_mono_map (SheafOfModules.toSheaf (R.over U))
    (Functor.mono_of_mono_map _ hmonoP)

/-- **Stacks 0E8G.** Extension by zero from the slice site reflects, as well as preserves,
exactness of complexes of sheaves of modules. -/
@[stacks 0E8G]
theorem extensionByZero_exact_iff
    (S : ShortComplex (SheafOfModules.{u} (R.over U))) :
    (S.map (SheafOfModules.pullback.{u} (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)))).Exact ↔ S.Exact := by
  have := presheafRestrictionIsRightAdjoint J R U
  let F := SheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
  let A := SheafOfModules.PullbackConstruction.adjunction.{u}
    (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
  have : ∀ X : SheafOfModules.{u} (R.over U), Mono (A.unit.app X) := unit_mono J R U
  have : (SheafOfModules.forget (R.over U) ⋙
      PresheafOfModules.pullback.{u} (F := Over.forget U) (R := R.obj)
        (S := (R.over U).obj) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom ⋙
      PresheafOfModules.sheafification (R₀ := R.obj) (𝟙 R.obj)).Faithful :=
    A.faithful_L_of_mono_unit_app
  have : F.Faithful := CategoryTheory.Functor.Faithful.of_iso
    (SheafOfModules.pullbackIso (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).symm
  have hpres := (exactFunctor_iff F).mp (extensionByZero_exact J R U)
  have : PreservesFiniteLimits F := hpres.1
  have : PreservesFiniteColimits F := hpres.2
  simpa only [F] using ShortComplex.exact_map_iff_of_faithful S F

end DCAG.Sites.ExtensionByZero

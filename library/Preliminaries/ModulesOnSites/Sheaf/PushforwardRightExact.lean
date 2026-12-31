/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.SitesAndSheaves.Cocontinuous.AlmostCocontinuousDefs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The pushforward along an almost cocontinuous functor preserves surjections

Let `v` be a continuous and almost cocontinuous functor of sites.

## Main results

* `CategoryTheory.Presheaf.isLocallySurjective_whiskerLeft_of_isAlmostCocontinuous`: restriction
  along `v` preserves locally surjective morphisms of sheaves.

## References

* [Stacks Project, Tag 04BD](https://stacks.math.columbia.edu/tag/04BD)
* [Stacks Project, Tag 04B7](https://stacks.math.columbia.edu/tag/04B7)
* [Stacks Project, Tag 04BA](https://stacks.math.columbia.edu/tag/04BA)
* [Stacks Project, Tag 04J4](https://stacks.math.columbia.edu/tag/04J4)
* [Stacks Project, Tag 0791](https://stacks.math.columbia.edu/tag/0791)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u uC vC uD vD m r

namespace CategoryTheory.Presheaf

section Empty

variable {D : Type*} [Category* D] (K : GrothendieckTopology D)
  {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]
  [K.HasSheafCompose (forget A)]

/-- A sheaf has exactly one section over an object covered by the empty sieve. -/
@[sga "4 II 4.6.2" "partial"]
public theorem exists_eq_section_of_sheafTheoreticallyEmptySite
    {P : Dᵒᵖ ⥤ A} (hP : IsSheaf K P) {V : D} (hV : SheafTheoreticallyEmptySite K V) :
    ∃ t : ToType (P.obj (op V)), ∀ s : ToType (P.obj (op V)), s = t := by
  have h : Presieve.IsSheaf K (P ⋙ forget A) :=
    (isSheaf_iff_isSheaf_of_type K _).1 (GrothendieckTopology.HasSheafCompose.isSheaf P hP)
  obtain ⟨t, -, ht⟩ := h (⊥ : Sieve V) hV (fun _ _ h ↦ ((Sieve.bot_apply _).1 h).elim)
    (by intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _; exact ((Sieve.bot_apply _).1 h₁).elim)
  exact ⟨t, fun s ↦ ht s (by intro Y f hf; exact ((Sieve.bot_apply _).1 hf).elim)⟩

/-- Over a sheaf theoretically empty object every morphism of sheaves is surjective on sections,
both source and target having exactly one section there. -/
public theorem exists_app_eq_of_sheafTheoreticallyEmptySite
    {P Q : Dᵒᵖ ⥤ A} (hP : IsSheaf K P) (hQ : IsSheaf K Q) (α : P ⟶ Q)
    {V : D} (hV : SheafTheoreticallyEmptySite K V) (s : ToType (Q.obj (op V))) :
    ∃ t : ToType (P.obj (op V)), α.app (op V) t = s := by
  obtain ⟨t, -⟩ := exists_eq_section_of_sheafTheoreticallyEmptySite K hP hV
  obtain ⟨tQ, hQ'⟩ := exists_eq_section_of_sheafTheoreticallyEmptySite K hQ hV
  exact ⟨t, (hQ' _).trans (hQ' s).symm⟩

end Empty

section Transfer

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]

/-- The restriction along an almost cocontinuous functor of a locally surjective morphism of sheaves
is locally surjective. -/
public theorem isLocallySurjective_whiskerLeft_of_isAlmostCocontinuous
    {v : C ⥤ D} {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget A)] (hv : IsAlmostCocontinuous v J K)
    {P Q : Dᵒᵖ ⥤ A} (hP : IsSheaf K P) (hQ : IsSheaf K Q) {α : P ⟶ Q}
    (hα : IsLocallySurjective K α) :
    IsLocallySurjective J (Functor.whiskerLeft v.op α) := by
  have := hα
  constructor
  intro U s
  obtain ⟨T, hT, hle⟩ := hv U (imageSieve_mem K α (U := op (v.obj U)) s)
  refine J.superset_covering (fun W f hf ↦ ?_) hT
  rcases hle f hf with hemp | ⟨t, ht⟩
  · exact exists_app_eq_of_sheafTheoreticallyEmptySite K hP hQ α hemp _
  · exact ⟨t, ht⟩

end Transfer

end CategoryTheory.Presheaf

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]
  (v : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [v.IsContinuous J K]

/-- The direct image along an almost cocontinuous continuous functor takes locally surjective
morphisms of sheaves to locally surjective morphisms. -/
public theorem isLocallySurjective_sheafPushforwardContinuous_map_of_isAlmostCocontinuous
    [K.HasSheafCompose (forget A)] (hv : IsAlmostCocontinuous v J K)
    {F G : Sheaf K A} {α : F ⟶ G} (hα : IsLocallySurjective α) :
    IsLocallySurjective ((v.sheafPushforwardContinuous A J K).map α) :=
  Presheaf.isLocallySurjective_whiskerLeft_of_isAlmostCocontinuous hv F.property G.property hα

end CategoryTheory.Sheaf

namespace CategoryTheory.Functor

section General

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  (v : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [v.IsContinuous J K]

/-- The pushforward of sheaves with values in a preadditive category is additive. -/
public instance additive_sheafPushforwardContinuous
    (A : Type*) [Category* A] [Preadditive A] :
    (v.sheafPushforwardContinuous A J K).Additive where
  map_add := rfl

end General

end CategoryTheory.Functor

namespace DCAG.SheafOfModules.PushforwardRightExact

section Pushforward

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (v : C ⥤ D) [v.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (v.sheafPushforwardContinuous RingCat.{u} J K).obj R)

end Pushforward

end DCAG.SheafOfModules.PushforwardRightExact

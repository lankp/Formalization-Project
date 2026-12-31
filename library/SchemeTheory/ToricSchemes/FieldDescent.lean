/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.Categories.Monoidal.FaithfulAction
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.BaseChange
public import SchemeTheory.ToricSchemes.FieldDescent.Defs
public import SchemeTheory.ToricSchemes.StableOpen
import SchemeTheory.Descent.ExtensionDescent
import SchemeTheory.Descent.FpqcLocalAtTarget

/-!
# Descent of morphisms and actions along an extension of the base field

Let $K$ be an extension of a field $k$. A morphism of schemes over $k$ is determined by its base
change to $K$. Hence, an action of $T_K$ on $Y_K$ is the base change of an action of $T$ on $Y$ as
soon as its action map is the base change of a morphism over $k$. This holds if there is a dense
open subscheme of $Y$ on which the action is defined over $k$.

The base change is Mathlib's functor `Over.pullback`. As a functor it is compatible with
compositions, and it is monoidal for the fibre products over the base fields, that is, compatible
with them (`rem:base-change`, first sentence).

## Main definitions

* `DCAG.Toric.fieldExtensionOverOpenIso`: the base change of an open subscheme is its
  inverse image in the base change of the scheme.

## Main results

* `DCAG.Toric.singleton_fieldExtensionProj_mem_fpqcPrecoverage`: the projection from a base
  change is an fpqc covering.
* `DCAG.Toric.exists_fieldExtension_map_eq`: a morphism over $K$ is defined over $k$ if its
  restriction to a dense open subscheme is.
* `DCAG.Toric.exists_modObj_of_fieldExtension`: the descent of an action.
* `DCAG.Toric.IsStable.of_fieldExtension`: an open subscheme is stable if its base change
  is.

## Tags

base change, group action, descent
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Functor

universe u

namespace DCAG.Toric

open scoped Obj

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

@[reassoc]
theorem fieldExtension_map_left_comp_proj {X Y : Over (Spec (.of k))} (f : X ⟶ Y) :
    ((fieldExtension K).map f).left ≫ fieldExtensionProj K Y = fieldExtensionProj K X ≫ f.left := by
  simp [fieldExtensionProj]

variable {K} in
/-- A morphism to a base change is determined by its composition with the projection. -/
theorem fieldExtension_hom_ext_iff {W : Over (Spec (.of K))} {X : Over (Spec (.of k))}
    {f g : W ⟶ (fieldExtension K).obj X} :
    f = g ↔ f.left ≫ fieldExtensionProj K X = g.left ≫ fieldExtensionProj K X :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ Over.OverMorphism.ext (pullback.hom_ext h ((Over.w f).trans
    (Over.w g).symm))⟩

/-- The base change of a morphism is a base change along the projection. -/
theorem isPullback_fieldExtension_map_left {X Y : Over (Spec (.of k))} (f : X ⟶ Y) :
    IsPullback (fieldExtensionProj K X) ((fieldExtension K).map f).left f.left
      (fieldExtensionProj K Y) := by
  refine IsPullback.of_bot ?_ (fieldExtension_map_left_comp_proj K f).symm
    (IsPullback.of_hasPullback Y.hom _)
  have h1 : ((fieldExtension K).map f).left ≫ pullback.snd Y.hom _ = pullback.snd X.hom _ :=
    Over.w ((fieldExtension K).map f)
  rw [h1, Over.w f]
  exact IsPullback.of_hasPullback X.hom _

/-- **Remark 5.17 (covering)** (`rem:base-change`).

Source statement: "the projection from $Z \times_k \operatorname{Spec}(\overline{k})$ to $Z$ is
flat, affine, and surjective. Hence, [...] it is an fpqc covering."

The projection from the base change to $K$ is an fpqc covering. That it is flat, affine and
surjective are instances of Mathlib. -/
@[paper Lan26n "rem:base-change" "(covering)"]
theorem singleton_fieldExtensionProj_mem_fpqcPrecoverage (X : Over (Spec (.of k))) :
    Presieve.singleton (fieldExtensionProj K X) ∈ Scheme.fpqcPrecoverage X.left :=
  (fieldExtensionProj K X).singleton_mem_fpqcPrecoverage

/-- **Remark 5.17 (morphisms)** (`rem:base-change`).

Source statement: "a morphism over $k$ is determined by its base change to $\overline{k}$."

A morphism over $k$ is determined by its base change to $K$. -/
@[paper Lan26n "rem:base-change" "(morphisms)"]
instance instFaithfulFieldExtension : (fieldExtension (k := k) K).Faithful where
  map_injective {X Y f g} h := by
    have : Epi (fieldExtensionProj K X) := Flat.epi_of_flat_of_surjective _
    refine Over.OverMorphism.ext ?_
    rw [← cancel_epi (fieldExtensionProj K X), ← fieldExtension_map_left_comp_proj, h,
      fieldExtension_map_left_comp_proj]

/-- **Remark 5.17 (isomorphisms)** (`rem:base-change`).

Source statement: "a morphism over $k$ whose base change to $\overline{k}$ is an isomorphism is an
isomorphism."

A morphism over $k$ is an isomorphism if its base change to $K$ is. -/
@[paper Lan26n "rem:base-change" "(isomorphisms)"]
theorem isIso_of_isIso_fieldExtension_map {X Y : Over (Spec (.of k))} (f : X ⟶ Y)
    [h : IsIso ((fieldExtension K).map f)] : IsIso f := by
  have h1 : IsIso ((fieldExtension K).map f).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((fieldExtension K).map f)))
  have : IsIso ((Over.forget _).map f) := MorphismProperty.of_isPullback_of_descendsAlong
    (P := .isomorphisms Scheme.{u}) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (isPullback_fieldExtension_map_left K f).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h1
  exact isIso_of_reflects_iso f (Over.forget _)

/-- Let $i \colon U \to X$ be a morphism whose base change to $K$ is scheme-theoretically dominant,
for instance a dense open immersion into a scheme whose base change is reduced. A morphism from the
base change of $X$ to the base change of a separated scheme $Y$ is defined over $k$ if its
composition with the base change of $i$ is. -/
theorem exists_fieldExtension_map_eq {U X Y : Over (Spec (.of k))} [IsSeparated Y.hom] (i : U ⟶ X)
    [QuasiCompact i.left] [h : IsSchemeTheoreticallyDominant ((fieldExtension K).map i).left]
    (g : U ⟶ Y) (h' : (fieldExtension K).obj X ⟶ (fieldExtension K).obj Y)
    (w : (fieldExtension K).map i ≫ h' = (fieldExtension K).map g) :
    ∃ f : X ⟶ Y, i ≫ f = g ∧ (fieldExtension K).map f = h' := by
  have hp := isPullback_fieldExtension_map_left K i
  have h1 : IsSchemeTheoreticallyDominant (pullback.snd i.left (fieldExtensionProj K X)) := by
    rw [← hp.isoPullback_inv_snd]
    infer_instance
  obtain ⟨f, hf, hf', hf''⟩ := exists_extension_of_flat_surjective (x := X.hom) (y := Y.hom) i.left
    g.left ((Over.w g).trans (Over.w i).symm) (fieldExtensionProj K X)
    (h'.left ≫ fieldExtensionProj K Y) (by
      rw [Category.assoc, pullback.condition, pullback.condition]
      exact congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) (Over.w h')) (by
      rw [← hp.isoPullback_inv_fst, ← hp.isoPullback_inv_snd, Category.assoc, Category.assoc,
        ← fieldExtension_map_left_comp_proj, ← w, Over.comp_left, Category.assoc])
  refine ⟨Over.homMk f hf, Over.OverMorphism.ext hf',
    Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)⟩
  · exact (fieldExtension_map_left_comp_proj K _).trans hf''
  · exact (Over.w ((fieldExtension K).map (Over.homMk f hf))).trans (Over.w h').symm

/-- **Descent of an action.** Let $T$ be a group scheme over $k$, let $e \colon U \to Y$ be a
morphism to a separated scheme and let $T_K$ act on $Y_K$. Suppose that the composition of the base
change of $T \times U \to T \times Y$ with this action is the base change of a morphism $g \colon T
\times U \to Y$. If the base change of $T \times U \to T \times Y$ is scheme-theoretically dominant,
then the action of $T_K$ is the base change of an action of $T$ on $Y$, whose restriction to $T
\times U$ is $g$. -/
theorem exists_modObj_of_fieldExtension {T U Y : Over (Spec (.of k))} [GrpObj T]
    [IsSeparated Y.hom] (e : U ⟶ Y) (g : T ⊗ U ⟶ Y)
    [hY : ModObj ((fieldExtension K).obj T) ((fieldExtension K).obj Y)]
    (hg : LaxMonoidal.μ (fieldExtension K) T U ≫ (fieldExtension K).map g =
      (fieldExtension K).obj T ◁ (fieldExtension K).map e ≫
        ModObj.smul (M := (fieldExtension K).obj T) (X := (fieldExtension K).obj Y))
    [QuasiCompact (T ◁ e).left]
    [IsSchemeTheoreticallyDominant ((fieldExtension K).map (T ◁ e)).left] :
    ∃ _ : ModObj T Y, (fieldExtension K).modObjObj T Y = hY ∧
      T ◁ e ≫ ModObj.smul (M := T) (X := Y) = g := by
  let F := fieldExtension (k := k) K
  obtain ⟨m, hm, hm'⟩ := exists_fieldExtension_map_eq K (T ◁ e) g
    (inv (LaxMonoidal.μ F T Y) ≫ ModObj.smul (M := F.obj T) (X := F.obj Y)) (by
      rw [← cancel_epi (LaxMonoidal.μ F T U), ← LaxMonoidal.μ_natural_right_assoc,
        IsIso.hom_inv_id_assoc]
      exact hg.symm)
  let a : ModObj T Y := ModObj.ofFaithful F m (by rw [hm', IsIso.hom_inv_id_assoc])
  refine ⟨a, ModObj.ext _ _ ?_, hm⟩
  change LaxMonoidal.μ F T Y ≫ F.map m = _
  rw [hm', IsIso.hom_inv_id_assoc]

/-- An open subscheme is stable under a group scheme if its base change is stable under the base
change of the group scheme. -/
theorem IsStable.of_fieldExtension {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]
    {W : Z.left.Opens}
    (h : IsStable ((fieldExtension K).obj T) (fieldExtensionProj K Z ⁻¹ᵁ W)) : IsStable T W := by
  let F := fieldExtension (k := k) K
  have : IsIso (LaxMonoidal.μ F T Z).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (LaxMonoidal.μ F T Z)))
  let q := (LaxMonoidal.μ F T Z).left ≫ fieldExtensionProj K (T ⊗ Z)
  have key {f : T ⊗ Z ⟶ Z} {f' : F.obj T ⊗ F.obj Z ⟶ F.obj Z}
      (hf : LaxMonoidal.μ F T Z ≫ F.map f = f') :
      q ⁻¹' (f.left ⁻¹ᵁ W) = (f'.left ⁻¹ᵁ fieldExtensionProj K Z ⁻¹ᵁ W : Set _) := by
    have h1 : q ≫ f.left = f'.left ≫ fieldExtensionProj K Z := by
      rw [← hf, Over.comp_left, Category.assoc, Category.assoc, fieldExtension_map_left_comp_proj]
    change (q ≫ f.left) ⁻¹' (W : Set _) = (f'.left ≫ fieldExtensionProj K Z) ⁻¹' (W : Set _)
    rw [h1]
  refine TopologicalSpace.Opens.ext (q.surjective.preimage_injective ?_)
  exact (key rfl).trans ((congrArg _ h).trans (key (Monoidal.μ_snd F T Z)).symm)

/-- If $T$ is of finite type over $k$ and $U$ is Noetherian, then $T \times_k U$ is Noetherian. -/
theorem isNoetherian_tensorObj_left (T U : Over (Spec (.of k))) [LocallyOfFiniteType T.hom]
    [QuasiCompact T.hom] [IsNoetherian U.left] : IsNoetherian (T ⊗ U).left := by
  let p : (T ⊗ U).left ⟶ U.left := pullback.snd T.hom U.hom
  exact
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }

/-- A torus is of finite type over $k$, since its base change to $K$ is ([Stacks, Tag 02KZ]). -/
theorem IsTorus.locallyOfFiniteType_and_quasiCompact (T : Over (Spec (.of k))) [GrpObj T]
    [h : IsTorus K T] : LocallyOfFiniteType T.hom ∧ QuasiCompact T.hom := by
  obtain ⟨M, _, _, _, e, -⟩ := h.isSplitTorus.exists_iso
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have h1 : e.hom.left ≫ (splitTorus K M).hom = pullback.snd T.hom b := Over.w e.hom
  have h2 : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have h3 : QuasiCompact (splitTorus K M).hom := inferInstanceAs (QuasiCompact (Spec.map _))
  have := DCAG.Descent.quasiCompact_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have hb : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) b :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact ⟨MorphismProperty.of_pullback_snd_of_descendsAlong (P := @LocallyOfFiniteType) hb
      (h1 ▸ inferInstance),
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @QuasiCompact) hb
      (h1 ▸ inferInstance)⟩

section Open

variable {Z Z₁ Z₂ : Over (Spec (.of k))}

/-- The base change to $K$ of an open subscheme $U$ of $Z$ is the inverse image of $U$ in the base
change of $Z$. -/
noncomputable def fieldExtensionOverOpenIso (U : Z.left.Opens) :
    (fieldExtension K).obj (overOpen U) ≅ overOpen (fieldExtensionProj K Z ⁻¹ᵁ U) :=
  have h : IsPullback (fieldExtensionProj K (overOpen U))
      ((fieldExtension K).map (overOpenι U)).left U.ι (fieldExtensionProj K Z) :=
    isPullback_fieldExtension_map_left K (overOpenι U)
  have h' : IsPullback (fieldExtensionProj K Z ∣_ U) (fieldExtensionProj K Z ⁻¹ᵁ U).ι U.ι
      (fieldExtensionProj K Z) :=
    isPullback_morphismRestrict (fieldExtensionProj K Z) U
  Over.isoMk (h.isoIsPullback _ _ h') ((IsPullback.isoIsPullback_hom_snd_assoc _ _ h h' _).trans
    (Over.w ((fieldExtension K).map (overOpenι U))))

@[reassoc (attr := simp)]
theorem fieldExtensionOverOpenIso_hom_comp_overOpenι (U : Z.left.Opens) :
    (fieldExtensionOverOpenIso K U).hom ≫ overOpenι (fieldExtensionProj K Z ⁻¹ᵁ U) =
      (fieldExtension K).map (overOpenι U) :=
  Over.OverMorphism.ext (IsPullback.isoIsPullback_hom_snd _ _ _ _)

@[reassoc (attr := simp)]
theorem fieldExtensionOverOpenIso_hom_left_comp (U : Z.left.Opens) :
    (fieldExtensionOverOpenIso K U).hom.left ≫ (fieldExtensionProj K Z ∣_ U) =
      fieldExtensionProj K (overOpen U) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The base change of a morphism of open subschemes, in terms of the functor of base change. -/
theorem isBaseChangeOf_iff {U₁ : Z₁.left.Opens} {U₂ : Z₂.left.Opens}
    (φ : overOpen U₁ ⟶ overOpen U₂)
    (φ' : overOpen (fieldExtensionProj K Z₁ ⁻¹ᵁ U₁) ⟶ overOpen (fieldExtensionProj K Z₂ ⁻¹ᵁ U₂)) :
    IsBaseChangeOf K φ φ' ↔ (fieldExtensionOverOpenIso K U₁).hom ≫ φ' =
      (fieldExtension K).map φ ≫ (fieldExtensionOverOpenIso K U₂).hom := by
  have : IsIso (fieldExtensionOverOpenIso K U₁).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (fieldExtensionOverOpenIso K U₁).hom))
  rw [← cancel_mono (overOpenι _), Category.assoc, Category.assoc,
    fieldExtensionOverOpenIso_hom_comp_overOpenι, ← Functor.map_comp, fieldExtension_hom_ext_iff,
    fieldExtension_map_left_comp_proj, IsBaseChangeOf,
    ← cancel_epi (fieldExtensionOverOpenIso K U₁).hom.left,
    fieldExtensionOverOpenIso_hom_left_comp_assoc]
  simp only [Over.comp_left, Category.assoc, overOpenι, Over.homMk_left]

omit [Field k] in
/-- The product of a morphism with an object is a base change of this morphism. -/
theorem isPullback_whiskerLeft_left {S : Scheme.{u}} (T : Over S) {X Y : Over S} (f : X ⟶ Y) :
    IsPullback (T ◁ f).left (snd T X).left (snd T Y).left f.left := by
  refine IsPullback.of_right (h₁₂ := (fst T Y).left) (h₂₂ := Y.hom) (v₁₃ := T.hom) ?_
    (Over.whiskerLeft_left_snd f) (IsPullback.of_hasPullback T.hom Y.hom)
  have h : (T ◁ f).left ≫ (fst T Y).left = (fst T X).left := Over.whiskerLeft_left_fst f
  rw [Over.w f, h]
  exact IsPullback.of_hasPullback T.hom X.hom

/-- The base change of an open immersion with nonempty source is scheme-theoretically dominant if
the base change of the target is, up to isomorphism, an integral product. -/
theorem isSchemeTheoreticallyDominant_fieldExtension_map {T X Y : Over (Spec (.of k))}
    (j : X ⟶ T ⊗ Y) [h : IsOpenImmersion j.left] [Nonempty X.left]
    [IsIntegral ((fieldExtension K).obj T ⊗ (fieldExtension K).obj Y).left] :
    IsSchemeTheoreticallyDominant ((fieldExtension K).map j).left := by
  let F := fieldExtension (k := k) K
  have : IsIso (inv (LaxMonoidal.μ F T Y)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (inv (LaxMonoidal.μ F T Y))))
  have : Nonempty (F.obj X).left :=
    ⟨((fieldExtensionProj K X).surjective (Classical.arbitrary _)).choose⟩
  have : Nonempty (F.obj (T ⊗ Y)).left := ⟨(F.map j).left (Classical.arbitrary _)⟩
  have : IsIntegral (F.obj (T ⊗ Y)).left :=
    isIntegral_of_isOpenImmersion (inv (LaxMonoidal.μ F T Y)).left
  have h1 : IsOpenImmersion (F.map j).left :=
    MorphismProperty.of_isPullback (isPullback_fieldExtension_map_left K j) h
  have : IsDominant (F.map j).left :=
    ⟨h1.isOpen_range.dense ⟨_, Classical.arbitrary _, rfl⟩⟩
  exact .of_isDominant _

section Equivariant

variable {K} {T : Over (Spec (.of k))} [GrpObj T] [ModObj T Z₁] {U₁ : Z₁.left.Opens}
  {U₂ : Z₂.left.Opens} {φ : overOpen U₁ ≅ overOpen U₂}
  {φ' : overOpen (fieldExtensionProj K Z₁ ⁻¹ᵁ U₁) ≅ overOpen (fieldExtensionProj K Z₂ ⁻¹ᵁ U₂)}
  (hφ : IsBaseChangeOf K φ.hom φ'.hom)
  [hZ : ModObj ((fieldExtension K).obj T) ((fieldExtension K).obj Z₂)]
  (h₁ : IsStable ((fieldExtension K).obj T) (fieldExtensionProj K Z₁ ⁻¹ᵁ U₁))
  (h₂ : IsStable ((fieldExtension K).obj T) (fieldExtensionProj K Z₂ ⁻¹ᵁ U₂))
  (h : letI := h₁.modObj; letI := h₂.modObj; IsModHom ((fieldExtension K).obj T) φ'.hom)

include hφ h

/-- If the base change of $\phi \colon U_1 \to U_2$ is equivariant for the action of $T_K$, then so
is the base change of the composition of $\phi$ with the inclusion of $U_2$. -/
theorem isModHom_fieldExtension_map_comp_overOpenι :
    letI := (h₁.of_fieldExtension K).modObj
    IsModHom ((fieldExtension K).obj T) ((fieldExtension K).map (φ.hom ≫ overOpenι U₂)) := by
  let F := fieldExtension (k := k) K
  have h₁' : IsStable T U₁ := h₁.of_fieldExtension K
  let := h₁'.modObj
  let := h₁.modObj
  let := h₂.modObj
  let e := φ.hom ≫ overOpenι U₂
  have he : F.map e = (fieldExtensionOverOpenIso K U₁).hom ≫ φ'.hom ≫ overOpenι _ := by
    rw [← Category.assoc, (isBaseChangeOf_iff K _ _).1 hφ, Category.assoc,
      fieldExtensionOverOpenIso_hom_comp_overOpenι, ← Functor.map_comp]
  have := h₁'.isModHom_overOpenι
  have := h₁.isModHom_overOpenι
  have := h₂.isModHom_overOpenι
  have : IsModHom (F.obj T) ((fieldExtensionOverOpenIso K U₁).hom ≫ overOpenι _) := by
    rw [fieldExtensionOverOpenIso_hom_comp_overOpenι]
    exact ⟨ModObj.smul_comp_map F _⟩
  have : IsModHom (F.obj T) (fieldExtensionOverOpenIso K U₁).hom :=
    ModObj.isModHom_of_comp_mono _ (overOpenι _)
  rw [he]
  infer_instance

/-- The restriction of the action of $T_K$ to $(T \times U_2)_K$ is the base change of the morphism
$(t, u) \mapsto \phi(t \phi^{-1}(u))$. -/
theorem μ_comp_fieldExtension_map_smul :
    letI := (h₁.of_fieldExtension K).modObj
    LaxMonoidal.μ (fieldExtension K) T (overOpen U₂) ≫ (fieldExtension K).map
        (T ◁ φ.inv ≫ ModObj.smul (M := T) (X := overOpen U₁) ≫ φ.hom ≫ overOpenι U₂) =
      (fieldExtension K).obj T ◁ (fieldExtension K).map (overOpenι U₂) ≫
        ModObj.smul (M := (fieldExtension K).obj T) (X := (fieldExtension K).obj Z₂) := by
  let F := fieldExtension (k := k) K
  let e := φ.hom ≫ overOpenι U₂
  let := (h₁.of_fieldExtension K).modObj
  have := isModHom_fieldExtension_map_comp_overOpenι hφ h₁ h₂ h
  have h1 : F.map φ.inv ≫ F.map e = F.map (overOpenι U₂) := by
    rw [← F.map_comp, Iso.inv_hom_id_assoc]
  have h2 : ModObj.smul (M := F.obj T) (X := F.obj (overOpen U₁)) ≫ F.map e =
    F.obj T ◁ F.map e ≫ ModObj.smul (M := F.obj T) (X := F.obj Z₂) := IsModHom.smul_hom
  rw [← h1, MonoidalCategory.whiskerLeft_comp_assoc, ← h2, F.map_comp, F.map_comp,
    ← LaxMonoidal.μ_natural_right_assoc]
  exact congrArg _ (Category.assoc _ _ _).symm

/-- **Descent of an action along an equivariant isomorphism of open subschemes.** Let $T$ be of
finite type and act on $Z_1$, let $\phi \colon U_1 \to U_2$ be an isomorphism between open
subschemes of $Z_1$ and $Z_2$ and suppose that $T_K$ acts on the base change of $Z_2$ such that the
base changes of $U_1$ and $U_2$ are stable and the base change of $\phi$ is equivariant. Then the
action of $T_K$ is the base change of an action of $T$ on $Z_2$, the open subschemes $U_1$ and $U_2$
are stable under $T$, and $\phi$ is equivariant. -/
theorem exists_modObj_of_isBaseChangeOf [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    [IsSeparated Z₂.hom] [IsNoetherian Z₂.left]
    [IsIntegral ((fieldExtension K).obj T ⊗ (fieldExtension K).obj Z₂).left]
    [Nonempty (T ⊗ overOpen U₁).left] :
    ∃ (_ : ModObj T Z₂) (h₁ : IsStable T U₁) (h₂ : IsStable T U₂),
      (fieldExtension K).modObjObj T Z₂ = hZ ∧
        letI := h₁.modObj; letI := h₂.modObj; IsModHom T φ.hom := by
  have h₁' : IsStable T U₁ := h₁.of_fieldExtension K
  let := h₁'.modObj
  let e := φ.hom ≫ overOpenι U₂
  have h3 : IsPullback (T ◁ overOpenι U₂).left _ _ U₂.ι := isPullback_whiskerLeft_left T _
  have : QuasiCompact (T ◁ overOpenι U₂).left := by
    have : IsNoetherian (overOpen U₂).left :=
      { toIsLocallyNoetherian := inferInstanceAs (IsLocallyNoetherian U₂)
        toCompactSpace := isCompact_iff_compactSpace.1
          (TopologicalSpace.NoetherianSpace.isCompact _) }
    have := isNoetherian_tensorObj_left T (overOpen U₂)
    infer_instance
  have : IsOpenImmersion (T ◁ overOpenι U₂).left :=
    MorphismProperty.of_isPullback h3.flip inferInstance
  have : Nonempty (T ⊗ overOpen U₂).left := .map (T ◁ φ.hom).left ‹_›
  have := isSchemeTheoreticallyDominant_fieldExtension_map K (T ◁ overOpenι U₂)
  obtain ⟨a, ha, hm⟩ := exists_modObj_of_fieldExtension K (overOpenι U₂) _
    (μ_comp_fieldExtension_map_smul hφ h₁ h₂ h)
  have h₂' : IsStable T U₂ := IsStable.of_fieldExtension K (ha.symm ▸ h₂)
  let := h₂'.modObj
  have := h₂'.isModHom_overOpenι
  have : IsModHom T e := ⟨by
    change ModObj.smul (M := T) (X := overOpen U₁) ≫ e =
      T ◁ (φ.hom ≫ overOpenι U₂) ≫ ModObj.smul (M := T) (X := Z₂)
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hm, whiskerLeft_hom_inv_assoc]⟩
  exact ⟨a, h₁', h₂', ha, ModObj.isModHom_of_comp_mono _ (overOpenι U₂)⟩

end Equivariant

end Open

end DCAG.Toric

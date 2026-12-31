/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/InjectiveHull/Basic/Existence.lean
StacksFrontier/Algebra/Module/InjectiveHull/Injective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Order.Zorn
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.Tags.StacksAttribute

/-!
# Injective hulls

An injective hull of `M` is an essential monomorphism from `M` to an injective object. Every module
has one: embed it in an injective module, and take a maximal essential extension there.

## Main definitions

* `Module.IsInjectiveHull`: an essential monomorphism into an injective object.

## Main results

* `Module.isEssentialMono_iff_exists_smul_mem_range`: a monomorphism of modules is essential if and
  only if every nonzero element of its target has a nonzero multiple in its image.
* `Module.exists_isInjectiveHull`: every module has an injective hull.
* `Module.injective_iff_isIso_essentialMono`: a module is injective if and only if every essential
  monomorphism from it is an isomorphism.
* `Module.injective_iff_eq_of_essential_extension`: a submodule of an injective module is injective
  if and only if it has no proper essential extension in it.

## References

* [Stacks Project, Tag 08XS](https://stacks.math.columbia.edu/tag/08XS)
* [Stacks Project, Tag 08Y2](https://stacks.math.columbia.edu/tag/08Y2)
* [Stacks Project, Tag 08Y3](https://stacks.math.columbia.edu/tag/08Y3)
* [Stacks Project, Tag 08Y4](https://stacks.math.columbia.edu/tag/08Y4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace Module

/-- An injective hull is an essential monomorphism into an injective object. It is an abbreviation,
so that its two parts can be used without unfolding. -/
@[stacks 08Y2]
abbrev IsInjectiveHull {𝒜 : Type u} [Category.{v} 𝒜]
    [Limits.HasZeroObject 𝒜] [Limits.HasPullbacks 𝒜] {M I : 𝒜} (i : M ⟶ I) [Mono i] : Prop :=
  CategoryTheory.Injective I ∧ IsEssentialMono i

/-- A retract of an injective module is injective. -/
theorem Injective.of_retract {R : Type u} [Ring R] {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Injective R M] (i : N →ₗ[R] M) (r : M →ₗ[R] N)
    (h : ∀ x, r (i x) = x) : Module.Injective R N where
  out _ _ _ _ _ _ f hf g :=
    have ⟨k, hk⟩ := Module.Injective.out f hf (i ∘ₗ g)
    ⟨r ∘ₗ k, fun x ↦ (congrArg r (hk x)).trans (h _)⟩

add_to_stacks 08Y4 "extend_map" CategoryTheory.Injective.factorThru
add_to_stacks 08Y4 "extend_map" CategoryTheory.Injective.comp_factorThru

/-- A morphism whose restriction to an essential subobject is a monomorphism is a monomorphism. -/
@[stacks 08Y4 "injective_extension"]
theorem mono_of_isEssentialMono_of_comp_mono {C : Type u} [Category.{v} C] [Abelian C] {A B J : C}
    (i : A ⟶ B) [Mono i] (f : B ⟶ J) (hi : IsEssentialMono i) [Mono (i ≫ f)] : Mono f := by
  have hinf : kernelSubobject f ⊓ Subobject.mk i = ⊥ := by
    rw [inf_comm, Subobject.inf_eq_map_pullback]
    have : Mono ((Subobject.mk i).arrow ≫ f) := by
      rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc]; infer_instance
    rw [Subobject.pullback_kernelSubobject, Subobject.kernelSubobject_eq_bot_of_mono,
      Subobject.map_bot]
  have hK : kernelSubobject f = ⊥ := by_contra fun h ↦ hi _ h hinf
  refine Preadditive.mono_of_cancel_zero f fun g hg ↦ ?_
  have h0 : (kernelSubobject f).arrow = 0 := by rw [hK, Subobject.bot_arrow]
  rw [← factorThruKernelSubobject_comp_arrow f g hg, h0, comp_zero]

section Modules

variable {R : Type u} [Ring R]

/-- A monomorphism of modules is essential if and only if every nonzero element of its target has a
nonzero multiple in its image. -/
theorem isEssentialMono_iff_exists_smul_mem_range {A B : ModuleCat.{v} R} (f : A ⟶ B) [Mono f] :
    IsEssentialMono f ↔
      ∀ x : B, x ≠ 0 → ∃ r : R, r • x ∈ LinearMap.range f.hom ∧ r • x ≠ 0 := by
  let e : A ≅ ModuleCat.of R (LinearMap.range f.hom) := (LinearEquiv.ofInjective f.hom
    ((ModuleCat.mono_iff_injective f).mp inferInstance)).toModuleIso
  rw [← isEssentialMono_subtype_iff (LinearMap.range f.hom), IsEssentialMono, IsEssentialMono,
    Subobject.mk_eq_mk_of_comm f (ModuleCat.ofHom (LinearMap.range f.hom).subtype) e rfl]

/-- A submodule `A` has a maximal disjoint submodule `C`, and `A` is essential in the quotient by
`C`. -/
private theorem exists_essential_quotient {M : Type v} [AddCommGroup M] [Module R M]
    (A : Submodule R M) : ∃ C : Submodule R M, Disjoint A C ∧
      ∀ x ∉ C, ∃ r : R, r • x ∈ A ⊔ C ∧ r • x ∉ C := by
  obtain ⟨C, -, hC⟩ := zorn_le_nonempty₀ {C : Submodule R M | Disjoint A C} (fun c hc hchain y hy ↦
    ⟨sSup c, hchain.directedOn.disjoint_sSup_right.mpr fun z hz ↦ hc hz, fun _ ↦ le_sSup⟩)
    ⊥ disjoint_bot_right
  refine ⟨C, hC.prop, fun x hx ↦ ?_⟩
  have hlt : ¬ Disjoint A (C ⊔ R ∙ x) := fun h ↦ hx <|
    hC.le_of_ge h le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  rw [Submodule.disjoint_def] at hlt
  push Not at hlt
  obtain ⟨a, ha, hax, ha0⟩ := hlt
  obtain ⟨c, hc, y, hy, rfl⟩ := Submodule.mem_sup.mp hax
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨r, ?_, fun h ↦ ha0 (Submodule.disjoint_def.mp hC.prop _ ha (C.add_mem hc h))⟩
  exact Submodule.mem_sup.mpr ⟨_, ha, -c, C.neg_mem hc, by abel⟩

/-- A monomorphism of modules becomes essential after a suitable quotient of its target. -/
private theorem exists_isEssentialMono_comp {A B : ModuleCat.{v} R} (i : A ⟶ B) [Mono i] :
    ∃ (P : ModuleCat.{v} R) (q : B ⟶ P) (_ : Mono (i ≫ q)), IsEssentialMono (i ≫ q) := by
  obtain ⟨C, hdisj, hC⟩ := exists_essential_quotient (LinearMap.range i.hom)
  let q : B ⟶ .of R (B ⧸ C) := ModuleCat.ofHom C.mkQ
  have hq : Mono (i ≫ q) := (ModuleCat.mono_iff_injective _).mpr <|
    (injective_iff_map_eq_zero _).mpr fun x hx ↦
      (injective_iff_map_eq_zero _).mp ((ModuleCat.mono_iff_injective i).mp inferInstance) x
        (Submodule.disjoint_def.mp hdisj _ ⟨x, rfl⟩ ((Submodule.Quotient.mk_eq_zero C).mp hx))
  refine ⟨_, q, hq, (isEssentialMono_iff_exists_smul_mem_range _).mpr fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := C.mkQ_surjective y
  obtain ⟨r, hr, hr0⟩ := hC x fun h ↦ hy ((Submodule.Quotient.mk_eq_zero C).mpr h)
  refine ⟨r, ?_, fun h ↦ hr0 ((Submodule.Quotient.mk_eq_zero C).mp h)⟩
  obtain ⟨_, ⟨a, rfl⟩, c, hc, hac⟩ := Submodule.mem_sup.mp hr
  exact ⟨a, (Submodule.Quotient.eq C).mpr (by
    change i.hom a - r • x ∈ C
    rw [← hac]
    simpa using hc)⟩

/-- An essential monomorphism with a retraction is an isomorphism. -/
private theorem isIso_of_isEssentialMono_of_retraction {A B : ModuleCat.{v} R} (i : A ⟶ B) [Mono i]
    (r : B ⟶ A) (hir : i ≫ r = 𝟙 A) (hi : IsEssentialMono i) : IsIso i := by
  have : Mono (i ≫ r) := hir ▸ inferInstance
  have : Mono r := mono_of_isEssentialMono_of_comp_mono i r hi
  have : IsSplitEpi r := .mk' ⟨i, hir⟩
  have : IsIso r := isIso_of_mono_of_isSplitEpi r
  exact isIso_of_comp_hom_eq_id r hir

/-- A submodule of an injective module has an essential extension in it that is injective. -/
lemma exists_injective_essential_extension {I : Type v} [AddCommGroup I] [Module R I]
    [Module.Injective R I] (E₀ : Submodule R I) :
    ∃ (E : Submodule R I) (_ : E₀ ≤ E),
      (∀ x : E, x ≠ 0 → ∃ r : R, r • (x : I) ∈ E₀ ∧ r • (x : I) ≠ 0) ∧ Module.Injective R E := by
  let S : Set (Submodule R I) := {E | E₀ ≤ E ∧ ∀ x ∈ E, x ≠ 0 → ∃ r : R, r • x ∈ E₀ ∧ r • x ≠ 0}
  obtain ⟨E, hE₀, hE⟩ := zorn_le_nonempty₀ S (fun c hc hchain y hy ↦ ⟨sSup c,
    ⟨(hc hy).1.trans (le_sSup hy), fun x hx ↦ by
      obtain ⟨F, hF, hxF⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).mp hx
      exact (hc hF).2 x hxF⟩, fun _ ↦ le_sSup⟩) E₀ ⟨le_rfl, fun x hx h0 ↦ ⟨1, by simpa, by simpa⟩⟩
  refine ⟨E, hE₀, fun x hx ↦ hE.prop.2 x x.2 (by simpa using hx), ?_⟩
  let i : ModuleCat.of R E ⟶ ModuleCat.of R I := ModuleCat.ofHom E.subtype
  have : Mono i := (ModuleCat.mono_iff_injective i).mpr E.subtype_injective
  have : CategoryTheory.Injective (ModuleCat.of R I) := injective_object_of_injective_module R I
  obtain ⟨P, q, _, hq⟩ := exists_isEssentialMono_comp i
  let ψ : P ⟶ ModuleCat.of R I := CategoryTheory.Injective.factorThru i (i ≫ q)
  have hψ : (i ≫ q) ≫ ψ = i := CategoryTheory.Injective.comp_factorThru _ _
  have hψ' (x : E) : ψ (q (x : I)) = x := ConcreteCategory.congr_hom hψ x
  have : Mono ((i ≫ q) ≫ ψ) := by rwa [hψ]
  have : Mono ψ := mono_of_isEssentialMono_of_comp_mono (i ≫ q) ψ hq
  have hinj : Function.Injective ψ := (ModuleCat.mono_iff_injective ψ).mp this
  have hEψ : E ≤ LinearMap.range ψ.hom := fun x hx ↦ ⟨q x, hψ' ⟨x, hx⟩⟩
  have hψE : LinearMap.range ψ.hom ≤ E := by
    refine hE.le_of_ge ⟨hE₀.trans hEψ, ?_⟩ hEψ
    rintro _ ⟨y, rfl⟩ hy
    obtain ⟨r, ⟨x, hx⟩, hr⟩ := (isEssentialMono_iff_exists_smul_mem_range _).mp hq y
      fun h ↦ hy (h ▸ map_zero _)
    have hx' : r • ψ.hom y = x := by rw [← map_smul, ← hx]; exact hψ' x
    obtain ⟨s, hs, hs0⟩ := hE.prop.2 _ x.2 (hx' ▸ (map_smul ψ.hom r y ▸
      (map_ne_zero_iff _ hinj).mpr hr))
    exact ⟨s * r, by rwa [mul_smul, hx'], by rwa [mul_smul, hx']⟩
  exact .of_retract E.subtype ((ψ.hom ∘ₗ q.hom).codRestrict E fun x ↦ hψE ⟨q x, rfl⟩)
    fun x ↦ Subtype.ext (hψ' x)

/-- A submodule of an injective module is injective if and only if it has no proper essential
extension in it. -/
@[stacks 08XS "characterization inside an injective module"]
lemma injective_iff_eq_of_essential_extension
    (R : Type u) [Ring R] (I : Type v) [AddCommGroup I] [Module R I]
    [Module.Injective R I] (E : Submodule R I) :
    Module.Injective R E ↔
      ∀ (E' : Submodule R I) (h : E ≤ E'),
        let i := ModuleCat.ofHom (Submodule.inclusion h)
        letI : Mono i := (ModuleCat.mono_iff_injective i).mpr
          (Submodule.inclusion_injective h)
        IsEssentialMono i → E = E' := by
  constructor
  · intro hE E' h i hi
    have : Mono i := (ModuleCat.mono_iff_injective i).mpr (Submodule.inclusion_injective h)
    obtain ⟨r, hr⟩ := Module.Injective.out _ (Submodule.inclusion_injective h) LinearMap.id
    have := isIso_of_isEssentialMono_of_retraction i (ModuleCat.ofHom r)
      (ModuleCat.hom_ext (LinearMap.ext hr)) hi
    refine h.antisymm fun x hx ↦ ?_
    obtain ⟨y, hy⟩ := ((ConcreteCategory.isIso_iff_bijective i).mp this).2 ⟨x, hx⟩
    have hy' : (y : I) = x := congrArg Subtype.val hy
    exact hy' ▸ y.2
  · intro h
    obtain ⟨E', hE, hess, hinj⟩ := exists_injective_essential_extension E
    have : Mono (ModuleCat.ofHom (Submodule.inclusion hE)) :=
      (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective hE)
    obtain rfl := h E' hE <| (isEssentialMono_iff_exists_smul_mem_range _).mpr fun x hx ↦
      have ⟨r, hr, hr0⟩ := hess x hx
      ⟨r, ⟨⟨_, hr⟩, rfl⟩, fun h ↦ hr0 (congrArg Subtype.val h)⟩
    exact hinj

/-- Every module has an injective hull. -/
@[stacks 08Y3]
theorem exists_isInjectiveHull (R : Type u) [Ring R]
    (M : ModuleCat.{max v u} R) :
    ∃ (I : ModuleCat.{max v u} R) (i : M ⟶ I) (h : Mono i),
      let _ : Mono i := h
      IsInjectiveHull i := by
  obtain ⟨⟨I, _, i, _⟩⟩ := EnoughInjectives.presentation M
  have : Module.Injective R I := injective_module_of_injective_object R I
  obtain ⟨E, hE, hess, hinj⟩ := exists_injective_essential_extension (LinearMap.range i.hom)
  let j : M ⟶ .of R E := ModuleCat.ofHom (i.hom.codRestrict E fun x ↦ hE ⟨x, rfl⟩)
  have hj : Mono j := (ModuleCat.mono_iff_injective j).mpr fun x y h ↦
    (ModuleCat.mono_iff_injective i).mp ‹_› (congrArg Subtype.val h)
  refine ⟨.of R E, j, hj, injective_object_of_injective_module R E,
    (isEssentialMono_iff_exists_smul_mem_range j).mpr fun x hx ↦ ?_⟩
  obtain ⟨r, ⟨y, hy⟩, hr⟩ := hess x hx
  exact ⟨r, ⟨y, Subtype.ext hy⟩, fun h ↦ hr (congrArg Subtype.val h)⟩

/-- A module is injective if and only if every essential monomorphism from it is an isomorphism. -/
@[stacks 08XS "intrinsic characterization"]
lemma injective_iff_isIso_essentialMono
    (R : Type u) [Ring R] (Q : Type v) [AddCommGroup Q] [Module R Q] :
    Module.Injective R Q ↔
      ∀ (E' : ModuleCat.{v} R) (i : ModuleCat.of R Q ⟶ E') [Mono i],
        IsEssentialMono i → IsIso i := by
  constructor
  · intro h E' i _ hi
    have := injective_object_of_injective_module R Q
    exact isIso_of_isEssentialMono_of_retraction i _
      (CategoryTheory.Injective.comp_factorThru (𝟙 _) i) hi
  intro h
  obtain ⟨⟨I, _, i, _⟩⟩ := EnoughInjectives.presentation (ModuleCat.of R (ULift.{max u v} Q))
  let e : Q →ₗ[R] I := i.hom ∘ₗ ULift.moduleEquiv.symm.toLinearMap
  have he : Function.Injective e :=
    ((ModuleCat.mono_iff_injective i).mp ‹_›).comp ULift.moduleEquiv.symm.injective
  refine ⟨fun X Y _ _ _ _ f hf g ↦ ?_⟩
  have : Module.Injective R I := injective_module_of_injective_object R I
  obtain ⟨ψ, hψ⟩ := Module.Injective.extension_property R I X Y f hf (e ∘ₗ g)
  let S : Submodule R I := LinearMap.range (e.coprod ψ)
  have : Small.{v} S := small_of_surjective (e.coprod ψ).surjective_rangeRestrict
  let σ : S ≃ₗ[R] Shrink.{v} S := (Shrink.linearEquiv R S).symm
  let i' : ModuleCat.of R Q ⟶ .of R (Shrink.{v} S) := ModuleCat.ofHom
    (σ.toLinearMap ∘ₗ (e.coprod ψ).rangeRestrict ∘ₗ LinearMap.inl R Q Y)
  have : Mono i' := (ModuleCat.mono_iff_injective i').mpr fun x y hxy ↦ he <| by
    simpa using congrArg Subtype.val (σ.injective hxy)
  obtain ⟨P, q, _, hq⟩ := exists_isEssentialMono_comp i'
  have := h P (i' ≫ q) hq
  let r := q ≫ inv (i' ≫ q)
  have hr (x : Q) : r (i' x) = x := by
    exact ConcreteCategory.congr_hom ((Category.assoc ..).symm.trans (IsIso.hom_inv_id (i' ≫ q))) x
  refine ⟨r.hom ∘ₗ σ.toLinearMap ∘ₗ (e.coprod ψ).rangeRestrict ∘ₗ LinearMap.inr R Q Y, fun x ↦ ?_⟩
  refine (congrArg r (congrArg σ (Subtype.ext ?_))).trans (hr (g x))
  simpa using LinearMap.congr_fun hψ x

end Modules

end Module

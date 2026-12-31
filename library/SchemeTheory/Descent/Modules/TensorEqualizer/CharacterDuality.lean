/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/TensorEqualizer/CharacterDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.UniversallyInjective.CharacterModule

/-!
# Character duality for split equalizers and coequalizers

The character module, or dual, of an $R$-module $M$ is $\operatorname{Hom}(M,
\mathbb{Q}/\mathbb{Z})$. A pair of linear maps is exact if and only if the dual pair is, and the
dual of a split equalizer is
a split coequalizer. A split coequalizer of duals stays one after the tensor product with a module.

## Main definitions

* `LinearMap.IsSplitCoequalizer`: split coequalizers of linear maps.
* `ModuleCat.isLimitForkOfInjective`: an injective map whose image is an equalizer is a limit fork.

## Main results

* `ModuleCat.exact_of_characterModule_dual_exact`, `ModuleCat.characterModule_dual_exact`: a pair is
  exact if and only if the dual pair is.
* `LinearMap.IsSplitCoequalizer.dual_lTensor`: split coequalizers of duals and tensor products.

## References

* [Stacks Project, Tag 08WV](https://stacks.math.columbia.edu/tag/08WV)
* [Stacks Project, Tag 08X7](https://stacks.math.columbia.edu/tag/08X7)
-/

@[expose] public section

universe u v w

noncomputable section

/-- Linear maps `f, g : U → V` and `π : V → W` form a split coequalizer if `π ∘ f = π ∘ g` and there
are linear maps `r : W → V` and `t : V → U` with `π ∘ r = id`, `g ∘ t = id` and `f ∘ t = r ∘ π`. For
modules in one universe this is `CategoryTheory.IsSplitCoequalizer`. -/
def LinearMap.IsSplitCoequalizer {S U V W : Type*} [CommRing S] [AddCommGroup U] [Module S U]
    [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W] (f g : U →ₗ[S] V)
    (π : V →ₗ[S] W) : Prop :=
  ∃ (r : W →ₗ[S] V) (t : V →ₗ[S] U),
    π ∘ₗ f = π ∘ₗ g ∧ π ∘ₗ r = LinearMap.id ∧ g ∘ₗ t = LinearMap.id ∧ f ∘ₗ t = r ∘ₗ π

namespace ModuleCat

open CategoryTheory TensorProduct
open scoped ModuleCat.Algebra

/-- A pair of linear maps is exact if the pair of their duals is. -/
theorem exact_of_characterModule_dual_exact
    {S : Type*} [CommRing S]
    {M N P : Type*} [AddCommGroup M] [Module S M]
      [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
    (f : M →ₗ[S] N) (g : N →ₗ[S] P)
    (h : Function.Exact (CharacterModule.dual g) (CharacterModule.dual f)) :
    Function.Exact f g := by
  have hcomp : g.comp f = 0 := LinearMap.ext fun x ↦
    CharacterModule.eq_zero_of_character_apply fun χ ↦ congrArg (fun c : CharacterModule M ↦ c x)
      (congrArg (fun k : CharacterModule P →ₗ[S] CharacterModule M ↦ k χ)
        h.linearMap_comp_eq_zero)
  refine LinearMap.exact_of_comp_of_mem_range hcomp ?_
  intro x hx
  let q : N →ₗ[S] N ⧸ LinearMap.range f := (LinearMap.range f).mkQ
  have hqx : q x = 0 := by
    apply CharacterModule.eq_zero_of_character_apply
    intro χ
    let ψ : CharacterModule N := CharacterModule.dual q χ
    have hψ : CharacterModule.dual f ψ = 0 := by
      have hqf : q.comp f = 0 := by
        ext y
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
      change (CharacterModule.dual f ∘ₗ CharacterModule.dual q) χ = 0
      rw [← CharacterModule.dual_comp f q, hqf, CharacterModule.dual_zero, LinearMap.zero_apply]
    obtain ⟨φ, hφ⟩ : ψ ∈ LinearMap.range (CharacterModule.dual g) := by
      rwa [← h.linearMap_ker_eq, LinearMap.mem_ker]
    have hev := congrArg (fun c : CharacterModule N ↦ c x) hφ
    change χ (q x) = 0
    change φ (g x) = χ (q x) at hev
    rw [hx, map_zero] at hev
    exact hev.symm
  exact (Submodule.Quotient.mk_eq_zero _).mp hqx

/-- The duals of an exact pair of linear maps are exact. -/
theorem characterModule_dual_exact {S : Type*} [CommRing S] {M N P : Type*} [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
    (f : M →ₗ[S] N) (g : N →ₗ[S] P) (h : Function.Exact f g) :
    Function.Exact (CharacterModule.dual g) (CharacterModule.dual f) := by
  intro χ
  constructor
  · intro hχ
    let q := (LinearMap.range f).liftQ g h.linearMap_ker_eq.ge
    have hq : Function.Injective q :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ h.linearMap_ker_eq.le)
    let χ' : CharacterModule (N ⧸ LinearMap.range f) :=
      QuotientAddGroup.lift (LinearMap.range f).toAddSubgroup χ (by
        rintro _ ⟨x, rfl⟩
        exact DFunLike.congr_fun hχ x)
    obtain ⟨ψ, hψ⟩ := CharacterModule.dual_surjective_of_injective q hq χ'
    exact ⟨ψ, CharacterModule.ext _ fun x ↦ DFunLike.congr_fun hψ (Submodule.Quotient.mk x)⟩
  · rintro ⟨ψ, rfl⟩
    exact CharacterModule.ext _ fun x ↦ (congrArg ψ (h.apply_apply_eq_zero x)).trans (map_zero ψ)

/-- Taking duals is additive. -/
theorem characterModule_dual_sub {S : Type*} [CommRing S] {M N : Type*} [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module S N] (f g : M →ₗ[S] N) :
    CharacterModule.dual (f - g) = CharacterModule.dual f - CharacterModule.dual g :=
  LinearMap.ext fun χ ↦ CharacterModule.ext _ fun x ↦ map_sub χ (f x) (g x)

/-- A fork of an injective linear map is a limit if its image is the equalizer. -/
noncomputable def isLimitForkOfInjective {A : Type v} [CommRing A] {K X Y : Type w}
    [AddCommGroup K] [Module A K] [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (i : K →ₗ[A] X) (f g : X →ₗ[A] Y)
    (hcond : ModuleCat.ofHom i ≫ ModuleCat.ofHom f = ModuleCat.ofHom i ≫ ModuleCat.ofHom g)
    (hi : Function.Injective i) (h : ∀ x, f x = g x → x ∈ LinearMap.range i) :
    CategoryTheory.Limits.IsLimit
      (CategoryTheory.Limits.Fork.ofι (ModuleCat.ofHom i) hcond) :=
  CategoryTheory.Limits.Fork.IsLimit.mk' _ fun s ↦ by
    let c : s.pt →ₗ[A] LinearMap.range i := LinearMap.codRestrict (LinearMap.range i) s.ι.hom
      fun x ↦ h _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom s.condition) x)
    let l : s.pt →ₗ[A] K := (LinearEquiv.ofInjective i hi).symm.toLinearMap.comp c
    have hl (x) : i (l x) = s.ι.hom x :=
      congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply (c x))
    refine ⟨ModuleCat.ofHom l, ModuleCat.hom_ext (LinearMap.ext hl), fun {m} hm ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ hi ?_)⟩
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hm) x).trans (hl x).symm

/-- `functorialCharacterModuleSection` is compatible with composition. -/
theorem functorialCharacterModuleSection_comp
    {R : Type u} [CommRing R] {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (g : CharacterModule M →ₗ[R] CharacterModule N)
    (h : CharacterModule N →ₗ[R] CharacterModule P)
    (A : Type*) [AddCommGroup A] [Module R A] :
    _root_.functorialCharacterModuleSection (h.comp g) A =
      (_root_.functorialCharacterModuleSection h A).comp
        (_root_.functorialCharacterModuleSection g A) :=
  rfl

/-- `functorialCharacterModuleSection` maps the identity to the identity. -/
theorem functorialCharacterModuleSection_id
    {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (A : Type*) [AddCommGroup A] [Module R A] :
    _root_.functorialCharacterModuleSection (LinearMap.id : CharacterModule M →ₗ[R]
      CharacterModule M) A = LinearMap.id := by
  ext χ
  simp [_root_.functorialCharacterModuleSection]

/-- `functorialCharacterModuleSection` maps the dual of `f` to the dual of `A ⊗ f`. -/
theorem functorialCharacterModuleSection_dual_lTensor
    {R : Type u} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
    {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : P →ₗ[R] Q) :
    _root_.functorialCharacterModuleSection (CharacterModule.dual f) A =
      CharacterModule.dual (LinearMap.lTensor A f) := by
  refine LinearMap.ext fun χ ↦ ?_
  apply CharacterModule.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
      exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans
        (map_add (CharacterModule.dual (LinearMap.lTensor A f) χ) z z').symm)
  | tmul a x => rfl

end ModuleCat

namespace LinearMap.IsSplitCoequalizer

open TensorProduct ModuleCat

/-- A split coequalizer of `f` and `g` is the cokernel of `g - f`. -/
theorem exact {S U V W : Type*} [CommRing S] [AddCommGroup U] [Module S U] [AddCommGroup V]
    [Module S V] [AddCommGroup W] [Module S W] {f g : U →ₗ[S] V} {π : V →ₗ[S] W}
    (h : IsSplitCoequalizer f g π) : Function.Exact (g - f) π := by
  obtain ⟨r, t, hπ, -, hg, hf⟩ := h
  refine LinearMap.exact_of_comp_of_mem_range ?_ fun x hx ↦ ⟨t x, ?_⟩
  · rw [LinearMap.comp_sub, hπ, sub_self]
  · have h₁ : f (t x) = r (π x) := LinearMap.congr_fun hf x
    rw [LinearMap.sub_apply, h₁, hx, map_zero, sub_zero]
    exact LinearMap.congr_fun hg x

/-- If the duals of `f`, `g` and `i` form a split coequalizer, then so do the duals of their tensor
products with `A`. -/
theorem dual_lTensor {R : Type u} [CommRing R] {P Q I : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup I] [Module R I] {f g : P →ₗ[R] Q} {i : I →ₗ[R] P}
    (h : IsSplitCoequalizer (CharacterModule.dual f) (CharacterModule.dual g)
      (CharacterModule.dual i)) (A : Type*) [AddCommGroup A] [Module R A] :
    IsSplitCoequalizer (CharacterModule.dual (f.lTensor A)) (CharacterModule.dual (g.lTensor A))
      (CharacterModule.dual (i.lTensor A)) := by
  obtain ⟨r, t, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨_root_.functorialCharacterModuleSection r A, _root_.functorialCharacterModuleSection t A,
    ?_⟩
  simp only [← functorialCharacterModuleSection_dual_lTensor,
    ← functorialCharacterModuleSection_comp, h₁, h₂, h₃, h₄, functorialCharacterModuleSection_id,
    and_self]

/-- The dual of a split equalizer is a split coequalizer. -/
theorem dual_of_retractions {R : Type u} [CommRing R] {P Q Y : Type*} [AddCommGroup P]
    [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup Y] [Module R Y] {i : P →ₗ[R] Q}
    {f g : Q →ₗ[R] Y} (r : Q →ₗ[R] P) (t : Y →ₗ[R] Q) (h : f ∘ₗ i = g ∘ₗ i)
    (hr : r ∘ₗ i = LinearMap.id) (hg : t ∘ₗ g = LinearMap.id) (hf : t ∘ₗ f = i ∘ₗ r) :
    IsSplitCoequalizer (CharacterModule.dual f) (CharacterModule.dual g)
      (CharacterModule.dual i) := by
  refine ⟨CharacterModule.dual r, CharacterModule.dual t, ?_⟩
  simp only [← CharacterModule.dual_comp, h, hr, hg, hf, true_and]
  exact ⟨rfl, rfl, trivial⟩

end LinearMap.IsSplitCoequalizer

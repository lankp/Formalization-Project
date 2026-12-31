/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Artinian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Mathlib.RingTheory.HopkinsLevitzki
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence

/-!
# Matlis duality over an Artinian local ring

Let `R` be an Artinian local ring and `E` an injective hull of its residue field. Then
`M ↦ Hom(M, E)` preserves the length of finite modules, every finite module is isomorphic to its
double dual, and `R` is the endomorphism ring of `E`.

## Main results

* `Dualizing.length_linearMap_eq`: the length of `Hom(M, E)` is the length of `M`.
* `Dualizing.finite_of_isInjectiveHull_residueField`: the module `E` is finite.
* `Dualizing.evaluation_bijective_of_isInjectiveHull`: the map `M ⟶ Hom(Hom(M, E), E)` is bijective.
* `Dualizing.algebraMap_end_bijective_of_isInjectiveHull`: the map `R ⟶ End(E)` is bijective.

## References

* [Stacks Project, Tag 08YX](https://stacks.math.columbia.edu/tag/08YX)
* [Stacks Project, Tag 08YY](https://stacks.math.columbia.edu/tag/08YY)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace Dualizing

/-- The submodule given by the subobject of a monomorphism is the range of the monomorphism. -/
lemma subobjectModule_mk_eq_range {R : Type u} [Ring R] {M N : ModuleCat.{v} R}
    (i : M ⟶ N) [Mono i] :
    ModuleCat.subobjectModule N (Subobject.mk i) = LinearMap.range i.hom := by
  change LinearMap.range ((Subobject.mk i).arrow.hom) = LinearMap.range i.hom
  have h := congrArg (fun f ↦ LinearMap.range f.hom)
    (Subobject.underlyingIso_hom_comp_eq_mk i)
  rw [← h]
  change (i.hom ∘ₗ (Subobject.underlyingIso i).hom.hom).range = i.hom.range
  exact (Subobject.underlyingIso i).toLinearEquiv.range_comp i.hom

/-- Let `i : M ⟶ E` be an injective hull. A nonzero submodule of `E` meets the range of `i`. -/
theorem inf_range_ne_bot_of_isInjectiveHull {R : Type u} [Ring R] {M E : ModuleCat.{v} R}
    {i : M ⟶ E} [Mono i] (hi : Module.IsInjectiveHull i) (N : Submodule R E) (hN : N ≠ ⊥) :
    N ⊓ LinearMap.range i.hom ≠ ⊥ := by
  let e := ModuleCat.subobjectModule E
  refine fun h ↦ hi.2 (e.symm N) (fun h' ↦ hN ((e.symm_apply_eq.mp h').trans e.map_bot))
    (e.injective ?_)
  rw [e.map_inf, e.map_bot, e.apply_symm_apply, ← h, ← subobjectModule_mk_eq_range i]

/-- A monomorphism from the residue field is injective. -/
private lemma hom_injective {R : Type u} [CommRing R] [IsLocalRing R] {E : Type u}
    [AddCommGroup E] [Module R E]
    (i : ModuleCat.of R (IsLocalRing.ResidueField R) ⟶ ModuleCat.of R E) [Mono i] :
    Function.Injective i.hom :=
  (ModuleCat.mono_iff_injective i).mp inferInstance

section LengthDuality

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsArtinianRing R]
variable (E : Type u) [AddCommGroup E] [Module R E]
variable (i : ModuleCat.of R (IsLocalRing.ResidueField R) ⟶ ModuleCat.of R E) [Mono i]

omit [IsArtinianRing R] in
private lemma residueField_isSimpleModule :
    IsSimpleModule R (IsLocalRing.ResidueField R) :=
  (isSimpleModule_iff_isCoatom).2
    (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal R))

/-- The residue field is isomorphic to its image in `E`. -/
private noncomputable def residueRangeEquiv :
    IsLocalRing.ResidueField R ≃ₗ[R] LinearMap.range i.hom :=
  LinearEquiv.ofInjective i.hom (hom_injective i)

omit [IsArtinianRing R] in
private lemma range_isSimpleModule : IsSimpleModule R (LinearMap.range i.hom) := by
  have := residueField_isSimpleModule R
  exact IsSimpleModule.congr (residueRangeEquiv R E i).symm

omit [IsLocalRing R] [IsArtinianRing R] in
private lemma range_isSimpleModule_of_ne_zero {M N : Type*}
    [AddCommGroup M] [Module R M] [IsSimpleModule R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : f ≠ 0) :
    IsSimpleModule R (LinearMap.range f) := by
  exact IsSimpleModule.congr (LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)).symm

omit [IsArtinianRing R] in
private lemma range_le_hull (hi : Module.IsInjectiveHull i)
    (f : IsLocalRing.ResidueField R →ₗ[R] E) :
    LinearMap.range f ≤ LinearMap.range i.hom := by
  by_cases hf : f = 0
  · simp [hf]
  have := residueField_isSimpleModule R
  have hfatom : IsAtom (LinearMap.range f) :=
    isSimpleModule_iff_isAtom.mp (range_isSimpleModule_of_ne_zero R f hf)
  have hiatom : IsAtom (LinearMap.range i.hom) :=
    isSimpleModule_iff_isAtom.mp (range_isSimpleModule R E i)
  have hmeet := inf_range_ne_bot_of_isInjectiveHull hi (LinearMap.range f)
    (fun h ↦ hf (LinearMap.range_eq_bot.mp h))
  exact le_of_eq (((hfatom.le_iff_eq hmeet).mp inf_le_left).symm.trans
    ((hiatom.le_iff_eq hmeet).mp inf_le_right))

/-- Evaluation at `1` of endomorphisms of the residue field. -/
private noncomputable def endEvalOne :
    (IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R) →ₗ[R]
      IsLocalRing.ResidueField R where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsArtinianRing R] in
private lemma endEvalOne_bijective : Function.Bijective (endEvalOne R) := by
  constructor
  · intro f g h
    ext x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    have hx : IsLocalRing.residue R r = r • (1 : IsLocalRing.ResidueField R) := by
      simp [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq]
    rw [hx, map_smul, map_smul]
    exact congrArg (fun y : IsLocalRing.ResidueField R ↦ r • y) h
  · intro x
    exact ⟨LinearMap.mulLeft R x, by simp [endEvalOne]⟩

omit [IsArtinianRing R] in
private lemma compRight_hull_bijective (hi : Module.IsInjectiveHull i) :
    Function.Bijective
      (LinearMap.compRight R i.hom :
        (IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R) →ₗ[R]
          (IsLocalRing.ResidueField R →ₗ[R] E)) := by
  constructor
  · intro f g h
    ext x
    exact hom_injective i (congrArg (fun q : IsLocalRing.ResidueField R →ₗ[R] E ↦ q x) h)
  · intro f
    let c : IsLocalRing.ResidueField R →ₗ[R] LinearMap.range i.hom :=
      f.codRestrict (LinearMap.range i.hom)
        (fun x ↦ range_le_hull R E i hi f (LinearMap.mem_range_self f x))
    let g : IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R :=
      (residueRangeEquiv R E i).symm.toLinearMap.comp c
    refine ⟨g, ?_⟩
    ext x
    change i.hom (g x) = f x
    exact congrArg Subtype.val ((residueRangeEquiv R E i).apply_symm_apply (c x))

omit [IsArtinianRing R] in
private lemma length_hom_residueField (hi : Module.IsInjectiveHull i) :
    Module.length R (IsLocalRing.ResidueField R →ₗ[R] E) = 1 := by
  have := residueField_isSimpleModule R
  let e₁ := LinearEquiv.ofBijective
    (LinearMap.compRight R i.hom :
      (IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R) →ₗ[R]
        (IsLocalRing.ResidueField R →ₗ[R] E))
    (compRight_hull_bijective R E i hi)
  let e₂ := LinearEquiv.ofBijective (endEvalOne R) (endEvalOne_bijective R)
  calc
    Module.length R (IsLocalRing.ResidueField R →ₗ[R] E) =
        Module.length R (IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R) :=
      e₁.length_eq.symm
    _ = Module.length R (IsLocalRing.ResidueField R) := e₂.length_eq
    _ = 1 := Module.length_eq_one R (IsLocalRing.ResidueField R)

omit [IsArtinianRing R] in
private lemma simple_equiv_residueField {S : Type v} [AddCommGroup S]
    [Module R S] [IsSimpleModule R S] :
    Nonempty (S ≃ₗ[R] IsLocalRing.ResidueField R) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
    (inferInstance : IsSimpleModule R S)
  rw [IsLocalRing.eq_maximalIdeal hI] at e
  exact ⟨e⟩

omit [IsArtinianRing R] in
private lemma length_hom_simple (hi : Module.IsInjectiveHull i)
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Module.length R (S →ₗ[R] E) = Module.length R S := by
  obtain ⟨e⟩ := simple_equiv_residueField (S := S) R
  calc
    Module.length R (S →ₗ[R] E) =
        Module.length R (IsLocalRing.ResidueField R →ₗ[R] E) :=
      (LinearEquiv.arrowCongr e (LinearEquiv.refl R E)).length_eq
    _ = 1 := length_hom_residueField R E i hi
    _ = Module.length R S := (Module.length_eq_one R S).symm

omit [IsArtinianRing R] in
private lemma length_hom_eq_add (hi : Module.IsInjectiveHull i)
    {M : Type v} [AddCommGroup M] [Module R M] (N : Submodule R M) :
    Module.length R (M →ₗ[R] E) =
      Module.length R ((M ⧸ N) →ₗ[R] E) + Module.length R (N →ₗ[R] E) := by
  have : Module.Injective R E := Module.injective_module_of_injective_object R E (inj := hi.1)
  let f : ((M ⧸ N) →ₗ[R] E) →ₗ[R] (M →ₗ[R] E) :=
    LinearMap.lcomp R E N.mkQ
  let g : (M →ₗ[R] E) →ₗ[R] (N →ₗ[R] E) :=
    LinearMap.lcomp R E N.subtype
  have hf : Function.Injective f :=
    LinearMap.lcomp_injective_of_surjective N.mkQ N.mkQ_surjective
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨b, hb⟩ := Module.Injective.extension_property R E N M
      N.subtype N.subtype_injective a
    exact ⟨b, by simpa [g, LinearMap.lcomp_apply'] using hb⟩
  have hfg : Function.Exact f g := by
    apply LinearMap.exact_of_comp_eq_zero_of_ker_le_range
    · ext a x
      simp [f, g, LinearMap.lcomp_apply,
        (Submodule.Quotient.mk_eq_zero N (x := (x : M))).mpr x.property]
    · intro a ha
      have hzero : a.comp N.subtype = 0 := by
        simpa [g, LinearMap.lcomp_apply'] using ha
      have hker : N ≤ LinearMap.ker a := by
        intro x hx
        have hx' := congrArg (fun q : N →ₗ[R] E ↦ q ⟨x, hx⟩) hzero
        simpa using hx'
      refine ⟨N.liftQ a hker, ?_⟩
      ext x
      rfl
  exact Module.length_eq_add_of_exact f g hf hg hfg

omit [IsArtinianRing R] in
private lemma length_hom_eq_of_finiteLength (hi : Module.IsInjectiveHull i)
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsFiniteLength R M) :
    Module.length R (M →ₗ[R] E) = Module.length R M := by
  induction hM with
  | @of_subsingleton M _ _ _ =>
      have : Subsingleton (M →ₗ[R] E) := ⟨by
        intro f g
        ext x
        have hx : x = 0 := Subsingleton.elim x 0
        simp [hx]⟩
      simp
  | @of_simple_quotient M _ _ N _ hN ih =>
      have h₁ := length_hom_eq_add R E i hi N
      have h₂ := length_hom_simple R E i hi (M ⧸ N)
      have h₃ := Module.length_eq_add_of_exact N.subtype N.mkQ
        N.subtype_injective N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
      rw [h₁, h₂, ih, add_comm, ← h₃]

/-- The length of `Hom(M, E)` is the length of `M` for a finite module `M`. -/
@[stacks 08YX "length equality"]
lemma length_linearMap_eq (hi : Module.IsInjectiveHull i)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.length R (M →ₗ[R] E) = Module.length R M :=
  length_hom_eq_of_finiteLength R E i hi
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)

/-- An injective hull of the residue field of an Artinian local ring is a finite module. -/
@[stacks 08YX "finiteness of the injective hull"]
lemma finite_of_isInjectiveHull_residueField
    (hi : Module.IsInjectiveHull i) : Module.Finite R E := by
  have h : Module.length R E = Module.length R R := by
    rw [← (LinearMap.ringLmapEquivSelf R R E).length_eq]
    exact length_linearMap_eq R E i hi R
  have hfinite : IsFiniteLength R E := Module.length_ne_top_iff.mp (h ▸ Module.length_ne_top)
  have : IsNoetherian R E := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinite).1
  infer_instance

end LengthDuality

section Evaluation

/-- A nonzero element `x` is sent to `1` by a linear map from `R ∙ x` to the residue field. -/
private lemma exists_linearMap_residueField_apply_eq_one (R : Type u) [CommRing R] [IsLocalRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {x : M} (hx : x ≠ 0) :
    ∃ q : LinearMap.range (LinearMap.toSpanSingleton R M x) →ₗ[R] IsLocalRing.ResidueField R,
      ∀ h, q ⟨x, h⟩ = 1 := by
  let f := LinearMap.toSpanSingleton R M x
  let g : R →ₗ[R] IsLocalRing.ResidueField R := Algebra.linearMap R _
  have hproper : LinearMap.ker f ≠ ⊤ := fun h ↦ hx (by
    simpa [f] using LinearMap.mem_ker.mp (h ▸ Submodule.mem_top : (1 : R) ∈ LinearMap.ker f))
  have hker : LinearMap.ker f ≤ LinearMap.ker g := fun r hr ↦
    (IsLocalRing.residue_eq_zero_iff r).mpr (IsLocalRing.le_maximalIdeal hproper hr)
  refine ⟨(LinearMap.ker f).liftQ g hker ∘ₗ f.quotKerEquivRange.symm.toLinearMap, fun h ↦ ?_⟩
  have h' : f.quotKerEquivRange.symm ⟨x, h⟩ = (LinearMap.ker f).mkQ 1 :=
    f.quotKerEquivRange.symm_apply_eq.mpr (Subtype.ext
      ((one_smul R x).symm.trans (f.quotKerEquivRange_apply_mk 1).symm))
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h', Submodule.mkQ_apply, Submodule.liftQ_apply]
  simp [g]

/-- Linear maps to an injective module that contains the residue field separate points. -/
private lemma separates_points (R : Type u) [CommRing R] [IsLocalRing R]
    (E : Type u) [AddCommGroup E] [Module R E]
    (i : ModuleCat.of R (IsLocalRing.ResidueField R) ⟶ ModuleCat.of R E) [Mono i]
    (hinj : Injective (ModuleCat.of R E)) (M : Type v) [AddCommGroup M] [Module R M]
    (x : M) (hx : x ≠ 0) : ∃ f : M →ₗ[R] E, f x ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_linearMap_residueField_apply_eq_one R hx
  have : Module.Injective R E := (Module.injective_iff_injective_object R E).mpr hinj
  obtain ⟨h, hh⟩ := Module.Injective.extension_property R E _ _
    (LinearMap.range (LinearMap.toSpanSingleton R M x)).subtype
    (Submodule.subtype_injective _) (i.hom ∘ₗ q)
  have hxf : x ∈ LinearMap.range (LinearMap.toSpanSingleton R M x) := ⟨1, one_smul R x⟩
  have hx' : h x = i.hom 1 := (LinearMap.congr_fun hh ⟨x, hxf⟩).trans (congrArg i.hom (hq hxf))
  exact ⟨h, fun hz ↦ one_ne_zero (hom_injective i ((hx'.symm.trans hz).trans (map_zero _).symm))⟩

/-- The evaluation map `M ⟶ Hom(Hom(M, E), E)` is bijective for a finite module `M`. -/
@[stacks 08YY "the evaluation map"]
theorem evaluation_bijective_of_isInjectiveHull
    (R : Type u) [CommRing R] [IsArtinianRing R] [IsLocalRing R]
    (E : Type u) [AddCommGroup E] [Module R E]
    (i : ModuleCat.of R (IsLocalRing.ResidueField R) ⟶ ModuleCat.of R E)
    [Mono i] (hi : Module.IsInjectiveHull i)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Function.Bijective
      (LinearMap.flip
        (LinearMap.id : (M →ₗ[R] E) →ₗ[R] (M →ₗ[R] E))) := by
  let e : M →ₗ[R] ((M →ₗ[R] E) →ₗ[R] E) :=
    LinearMap.flip (LinearMap.id : (M →ₗ[R] E) →ₗ[R] (M →ₗ[R] E))
  have he : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    ext x
    constructor
    · intro hx
      by_contra hn
      obtain ⟨f, hf⟩ := separates_points R E i hi.1 M x hn
      have := LinearMap.congr_fun hx f
      exact hf (by simpa [e] using this)
    · intro hx
      simp [show x = 0 by simpa using hx]
  have : Module.Finite R E := finite_of_isInjectiveHull_residueField R E i hi
  have : Module.Finite R (M →ₗ[R] E) := inferInstance
  have : Module.Finite R ((M →ₗ[R] E) →ₗ[R] E) := inferInstance
  have hlen := (length_linearMap_eq R E i hi (M →ₗ[R] E)).trans
    (length_linearMap_eq R E i hi M)
  have hs : Function.Surjective e := by
    rw [← LinearMap.range_eq_top]
    by_contra hn
    have hl := Submodule.length_lt (R := R) hn
    have heq := (LinearEquiv.ofInjective e he).length_eq.symm
    exact (not_lt_of_ge (by rw [heq, ← hlen])) hl
  exact ⟨he, hs⟩

/-- The map `R ⟶ End(E)` given by multiplication is bijective. -/
@[stacks 08YY "the endomorphism ring"]
theorem algebraMap_end_bijective_of_isInjectiveHull
    (R : Type u) [CommRing R] [IsArtinianRing R] [IsLocalRing R]
    (E : Type u) [AddCommGroup E] [Module R E]
    (i : ModuleCat.of R (IsLocalRing.ResidueField R) ⟶ ModuleCat.of R E)
    [Mono i] (hi : Module.IsInjectiveHull i) :
    Function.Bijective (algebraMap R (Module.End R E)) := by
  let e := LinearMap.ringLmapEquivSelf R R E
  have ht := evaluation_bijective_of_isInjectiveHull R E i hi R
  constructor
  · intro a b hab
    apply ht.1
    apply LinearMap.ext
    intro g
    have h := congrArg (fun z : Module.End R E ↦ z (e g)) hab
    have hga : g a = a • e g := by simpa [e] using (g.map_smul a (1 : R))
    have hgb : g b = b • e g := by simpa [e] using (g.map_smul b (1 : R))
    simpa [Module.algebraMap_end_apply, hga, hgb] using h
  · intro f
    let F : (R →ₗ[R] E) →ₗ[R] E := f ∘ₗ e.toLinearMap
    obtain ⟨r, hr⟩ := ht.2 F
    refine ⟨r, ?_⟩
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun hr (e.symm x)
    simpa [F, e, Module.algebraMap_end_apply] using h

end Evaluation

end Dualizing

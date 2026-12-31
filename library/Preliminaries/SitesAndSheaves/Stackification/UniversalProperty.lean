/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Stackification/UniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Extending a map of presheaves along a locally bijective map into a sheaf

Let `φ : P ⟶ Q` be a locally injective and locally surjective map of presheaves of sets on a site.
Then every map `P ⟶ T` to a sheaf factors uniquely through `φ`. The universe of the values is
independent of the site, and no sheafification functor is used.

## Main results

* `CategoryTheory.Presheaf.existsUnique_hom_of_isLocallyBijective`: the unique factorization.
* `CategoryTheory.Presheaf.isLocallyInjective_whiskerRight_typeUliftFunctor`,
  `CategoryTheory.Presheaf.isLocallySurjective_whiskerRight_typeUliftFunctor`: the hypotheses are
  stable under the universe lift of the values.

## References

* [Stacks Project, Tag 02ZN](https://stacks.math.columbia.edu/tag/02ZN)
* [Stacks Project, Tag 0435](https://stacks.math.columbia.edu/tag/0435)
-/

@[expose] public section

namespace CategoryTheory

open Opposite

namespace Presheaf

universe w w' v u

variable {𝒟 : Type u} [Category.{v} 𝒟] {P Q T : 𝒟ᵒᵖ ⥤ Type w}

/-- The universe lift of the values preserves local injectivity. -/
instance isLocallyInjective_whiskerRight_typeUliftFunctor (K : GrothendieckTopology 𝒟) (φ : P ⟶ Q)
    [IsLocallyInjective K φ] :
    IsLocallyInjective K (Functor.whiskerRight φ uliftFunctor.{w'}) where
  equalizerSieve_mem x y h := by
    convert equalizerSieve_mem K φ x.down y.down (congrArg ULift.down h) using 1
    ext Y f
    exact ⟨fun hh ↦ congrArg ULift.down hh, fun hh ↦ congrArg ULift.up hh⟩

/-- The universe lift of the values preserves local surjectivity. -/
instance isLocallySurjective_whiskerRight_typeUliftFunctor (K : GrothendieckTopology 𝒟)
    (φ : P ⟶ Q) [IsLocallySurjective K φ] :
    IsLocallySurjective K (Functor.whiskerRight φ uliftFunctor.{w'}) where
  imageSieve_mem s := by
    convert imageSieve_mem K φ s.down using 1
    ext Y f
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.down, congrArg ULift.down ht⟩,
      fun ⟨t, ht⟩ ↦ ⟨ULift.up t, congrArg ULift.up ht⟩⟩

/-- A map of presheaves of sets is locally surjective if its universe lift is. -/
lemma isLocallySurjective_of_whiskerRight_typeUliftFunctor (K : GrothendieckTopology 𝒟)
    (φ : P ⟶ Q)
    (hφ : IsLocallySurjective K (Functor.whiskerRight φ uliftFunctor.{w'})) :
    IsLocallySurjective K φ := by
  refine ⟨fun {V} s ↦ K.superset_covering ?_
    (imageSieve_mem K (Functor.whiskerRight φ uliftFunctor.{w'})
      (ULift.up s : (Q ⋙ uliftFunctor.{w'}).obj (op V)))⟩
  rintro W g ⟨r, hr⟩
  exact ⟨r.down, congrArg ULift.down hr⟩

/-- Two sections of a sheaf of sets that agree on every member of a covering sieve are equal. -/
theorem eq_of_restrict_eq (K : GrothendieckTopology 𝒟) (hT : IsSheaf K T) {X : 𝒟}
    {t₁ t₂ : T.obj (op X)} {S : Sieve X} (hS : S ∈ K X)
    (h : ∀ ⦃Y : 𝒟⦄ ⦃f : Y ⟶ X⦄, S.arrows f → T.map f.op t₁ = T.map f.op t₂) :
    t₁ = t₂ :=
  ((isSheaf_iff_isSheaf_of_type K T).1 hT S hS).isSeparatedFor.ext h

/-- If two sections have the same image under a locally injective map `φ : P ⟶ Q`, then they have
the same image under every map `ψ : P ⟶ T` to a sheaf. -/
theorem app_eq_of_app_eq (K : GrothendieckTopology 𝒟) (φ : P ⟶ Q) (ψ : P ⟶ T)
    [IsLocallyInjective K φ] (hT : IsSheaf K T) {X : 𝒟} {a b : P.obj (op X)}
    (h : φ.app (op X) a = φ.app (op X) b) :
    ψ.app (op X) a = ψ.app (op X) b := by
  refine eq_of_restrict_eq K hT (equalizerSieve_mem K φ a b h) ?_
  intro Y f hf
  have hab : P.map f.op a = P.map f.op b := hf
  rw [← NatTrans.naturality_apply ψ f.op a, ← NatTrans.naturality_apply ψ f.op b, hab]

/-- Let `φ : P ⟶ Q` be locally injective and locally surjective and let `ψ : P ⟶ T` be a map to a
sheaf. For a section `s` of `Q` over `X` there is a unique section `t` of `T` over `X` such that the
restriction of `t` along `f` is `ψ a` for every lift `a` of the restriction of `s` along `f`. -/
theorem existsUnique_section (K : GrothendieckTopology 𝒟) (φ : P ⟶ Q) (ψ : P ⟶ T)
    [IsLocallyInjective K φ] [IsLocallySurjective K φ] (hT : IsSheaf K T) {X : 𝒟}
    (s : Q.obj (op X)) :
    ∃! t : T.obj (op X), ∀ ⦃Y : 𝒟⦄ (f : Y ⟶ X) (a : P.obj (op Y)),
      φ.app (op Y) a = Q.map f.op s → T.map f.op t = ψ.app (op Y) a := by
  have hcompat : Presieve.FamilyOfElements.Compatible
      (P := T) (R := ((imageSieve φ s : Sieve X) : Presieve X))
      (fun _Y f hf ↦ ψ.app _ (localPreimage φ s f hf)) := by
    refine (Presieve.compatible_iff_sieveCompatible _).2 ?_
    intro Y Z f g hf
    dsimp only
    rw [← NatTrans.naturality_apply ψ g.op]
    refine app_eq_of_app_eq K φ ψ hT ?_
    rw [app_localPreimage, NatTrans.naturality_apply φ g.op, app_localPreimage, op_comp,
      Functor.map_comp_apply]
  obtain ⟨t, hamalg, -⟩ :=
    ((isSheaf_iff_isSheaf_of_type K T).1 hT (imageSieve φ s) (imageSieve_mem K φ s)) _ hcompat
  have key : ∀ t' : T.obj (op X), (∀ ⦃Y : 𝒟⦄ (f : Y ⟶ X) (hf : (imageSieve φ s).arrows f),
      T.map f.op t' = ψ.app _ (localPreimage φ s f hf)) →
      ∀ ⦃Y : 𝒟⦄ (f : Y ⟶ X) (a : P.obj (op Y)),
        φ.app (op Y) a = Q.map f.op s → T.map f.op t' = ψ.app (op Y) a := by
    intro t' ht' Y f a ha
    have hf : (imageSieve φ s).arrows f := ⟨a, ha⟩
    rw [ht' f hf]
    refine app_eq_of_app_eq K φ ψ hT ?_
    rw [app_localPreimage, ha]
  refine ⟨t, key t fun {_Y} f hf ↦ hamalg f hf, ?_⟩
  intro t' ht'
  refine eq_of_restrict_eq K hT (imageSieve_mem K φ s) ?_
  intro Y f hf
  rw [ht' f (localPreimage φ s f hf) (app_localPreimage φ s f hf), hamalg f hf]

section Value

variable (K : GrothendieckTopology 𝒟) (φ : P ⟶ Q) (ψ : P ⟶ T) [IsLocallyInjective K φ]
  [IsLocallySurjective K φ] (hT : IsSheaf K T)

/-- The section of `T` that corresponds to a section of `Q` by `existsUnique_section`. -/
private noncomputable def value {X : 𝒟ᵒᵖ} (s : Q.obj X) : T.obj X :=
  (existsUnique_section K φ ψ hT (X := X.unop) s).choose

/-- The restriction of `value s` along `f` is `ψ a` for every lift `a` of the restriction of `s`. -/
private lemma map_value {X : 𝒟ᵒᵖ} (s : Q.obj X) {Y : 𝒟} (f : Y ⟶ X.unop) (a : P.obj (op Y))
    (ha : φ.app (op Y) a = Q.map f.op s) : T.map f.op (value K φ ψ hT s) = ψ.app (op Y) a :=
  (existsUnique_section K φ ψ hT (X := X.unop) s).choose_spec.1 f a ha

/-- The section `value s` is the only one with these restrictions. -/
private lemma eq_value {X : 𝒟ᵒᵖ} (s : Q.obj X) (t : T.obj X)
    (ht : ∀ ⦃Y : 𝒟⦄ (f : Y ⟶ X.unop) (a : P.obj (op Y)),
      φ.app (op Y) a = Q.map f.op s → T.map f.op t = ψ.app (op Y) a) : t = value K φ ψ hT s :=
  (existsUnique_section K φ ψ hT (X := X.unop) s).choose_spec.2 t ht

/-- The sections `value s` are compatible with restriction. -/
private lemma value_map {X Y : 𝒟ᵒᵖ} (h : X ⟶ Y) (s : Q.obj X) :
    value K φ ψ hT (Q.map h s) = T.map h (value K φ ψ hT s) := by
  refine (eq_value K φ ψ hT (Q.map h s) _ fun Z f a ha ↦ ?_).symm
  have hcomp : h ≫ f.op = (f ≫ h.unop).op := by rw [op_comp, Quiver.Hom.op_unop]
  rw [← Functor.map_comp_apply, hcomp]
  refine map_value K φ ψ hT s (f ≫ h.unop) a ?_
  rw [ha, ← hcomp, Functor.map_comp_apply]

end Value

/-- If `φ : P ⟶ Q` is a locally injective and locally surjective map of presheaves of sets, then
every map `ψ : P ⟶ T` to a sheaf factors uniquely through `φ`. -/
@[ega "0 3.5.6" "Set-valued presheaves"]
theorem existsUnique_hom_of_isLocallyBijective (K : GrothendieckTopology 𝒟) (φ : P ⟶ Q)
    (ψ : P ⟶ T) [IsLocallyInjective K φ] [IsLocallySurjective K φ] (hT : IsSheaf K T) :
    ∃! χ : Q ⟶ T, φ ≫ χ = ψ := by
  refine ⟨{ app := fun X ↦ ↾fun s ↦ value K φ ψ hT s, naturality := fun X Y h ↦ ?_ }, ?_, ?_⟩
  · ext s
    exact value_map K φ ψ hT h s
  · ext X a
    simpa using map_value K φ ψ hT (φ.app X a) (𝟙 X.unop) a (by simp)
  · intro χ hχ
    ext X s
    refine eq_value K φ ψ hT s (χ.app X s) ?_
    intro Y f a ha
    rw [← NatTrans.naturality_apply χ f.op s, ← ha, ← NatTrans.comp_app_apply, hχ]

end Presheaf

end CategoryTheory

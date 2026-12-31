/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Abelian/DeltaFunctor/Effaceable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic

/-!
# Effaceable `δ`-functors are universal

## Main definitions

* `CategoryTheory.DeltaFunctor.Effaceable`: every object `X` has, for every `n > 0`, a
  monomorphism `X ⟶ I` with `Fⁿ(X) ⟶ Fⁿ(I)` zero.
* `CategoryTheory.DeltaFunctor.IsUniversal.isoOfIso`: universal `δ`-functors with isomorphic
  functors in degree `0` are isomorphic.

## Main results

* `CategoryTheory.DeltaFunctor.isUniversal_of_effaceable`: an effaceable `δ`-functor is universal.
* `CategoryTheory.DeltaFunctor.isUniversal_of_isZero_injective`: a `δ`-functor that vanishes on
  injective objects in positive degrees is universal, if there are enough injectives.

## References

* [Stacks Project, Tag 010T](https://stacks.math.columbia.edu/tag/010T)
* [Stacks Project, Tag 010U](https://stacks.math.columbia.edu/tag/010U)
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory.DeltaFunctor

open Limits Category

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B]
  [Preadditive B] (F : DeltaFunctor A B)

/-- An effacement of `X` in degree `n + 1`: a monomorphism `ι : X ⟶ I` with `Fⁿ⁺¹(ι) = 0`. -/
structure Effacement (X : A) (n : ℕ) where
  /-- The target of the effacing monomorphism. -/
  I : A
  /-- The effacing monomorphism. -/
  ι : X ⟶ I
  [mono : Mono ι]
  /-- `Fⁿ⁺¹` kills the effacing monomorphism. -/
  map_ι : (F.functor (n + 1)).map ι = 0

/-- A `δ`-functor is effaceable if every object has an effacement in every positive degree. -/
class Effaceable : Prop where
  /-- Every object has an effacement in every positive degree. -/
  nonempty (X : A) (n : ℕ) : Nonempty (F.Effacement X n)

namespace Effacement

attribute [instance] mono

attribute [simp] map_ι

variable {F} {X : A} {n : ℕ} (e : F.Effacement X n)

/-- The short exact sequence `0 ⟶ X ⟶ I ⟶ I/X ⟶ 0` of an effacement. Reducible, so that its maps
are seen by `rw`. -/
noncomputable abbrev sc : ShortComplex A :=
  ShortComplex.mk e.ι (cokernel.π e.ι) (cokernel.condition e.ι)

/-- The sequence `0 ⟶ X ⟶ I ⟶ I/X ⟶ 0` of an effacement is exact. -/
lemma sc_shortExact : e.sc.ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel e.ι))
    e.mono inferInstance

/-- The connecting morphism `Fⁿ(I/X) ⟶ Fⁿ⁺¹(X)` of an effacement is an epimorphism. -/
lemma epi_δ : Epi (F.δ e.sc_shortExact n) :=
  F.epi_δ_of_map_f_eq_zero e.sc_shortExact n e.map_ι

/-- The connecting morphism `Fⁿ(I/X) ⟶ Fⁿ⁺¹(X)` of an effacement is a cokernel of
`Fⁿ(I) ⟶ Fⁿ(I/X)`. -/
noncomputable def δIsCokernel [Balanced B] :
    IsColimit (CokernelCofork.ofπ (F.δ e.sc_shortExact n) (F.map_g_δ e.sc_shortExact n)) :=
  F.δIsCokernel e.sc_shortExact n e.map_ι

/-- For every `δ`-functor `H`, the composition `Hⁿ(I) ⟶ Hⁿ(I/X) ⟶ Hⁿ⁺¹(X)` is zero. -/
@[reassoc (attr := simp)]
lemma map_π_comp_δ (H : DeltaFunctor A B) :
    (H.functor n).map (cokernel.π e.ι) ≫ H.δ e.sc_shortExact n = 0 :=
  H.map_g_δ e.sc_shortExact n

variable {G : DeltaFunctor A B} (η : F.functor n ⟶ G.functor n)

/-- For `η : Fⁿ ⟶ Gⁿ`, the composition `Fⁿ(I) ⟶ Fⁿ(I/X) ⟶ Gⁿ(I/X) ⟶ Gⁿ⁺¹(X)` is zero. -/
lemma map_g_comp_app_comp_δ :
    (F.functor n).map (cokernel.π e.ι) ≫ η.app (cokernel e.ι) ≫ G.δ e.sc_shortExact n = 0 := by
  rw [η.naturality_assoc, e.map_π_comp_δ G, comp_zero]

variable {Y : A} (e' : F.Effacement Y n)

/-- The morphism between the short exact sequences of two effacements given by `f : X ⟶ Y` and a
compatible `t : I ⟶ I'`. -/
@[simps]
noncomputable def scHom (f : X ⟶ Y) (t : e.I ⟶ e'.I) (w : e.ι ≫ t = f ≫ e'.ι) :
    e.sc ⟶ e'.sc where
  τ₁ := f
  τ₂ := t
  τ₃ := cokernel.map e.ι e'.ι f t w
  comm₁₂ := w.symm
  comm₂₃ := (cokernel.π_desc _ _ _).symm

section Lift

variable [Balanced B]

/-- The morphism `Fⁿ⁺¹(X) ⟶ Gⁿ⁺¹(X)` given by `η : Fⁿ ⟶ Gⁿ` and an effacement of `X`: it is
induced on the cokernel `Fⁿ⁺¹(X)` of `Fⁿ(I) ⟶ Fⁿ(I/X)` by `η` followed by `δ`. -/
noncomputable def lift : (F.functor (n + 1)).obj X ⟶ (G.functor (n + 1)).obj X :=
  (CokernelCofork.IsColimit.desc' e.δIsCokernel (η.app (cokernel e.ι) ≫ G.δ e.sc_shortExact n)
    (e.map_g_comp_app_comp_δ η)).1

/-- The morphism `lift η` satisfies `δ ≫ lift η = η ≫ δ` for the sequence of the effacement. -/
@[reassoc (attr := simp)]
lemma δ_comp_lift :
    F.δ e.sc_shortExact n ≫ e.lift η = η.app (cokernel e.ι) ≫ G.δ e.sc_shortExact n :=
  (CokernelCofork.IsColimit.desc' e.δIsCokernel _ (e.map_g_comp_app_comp_δ η)).2

/-- For a morphism `φ` from a short exact sequence to that of the effacement `e'`,
`δ ≫ Fⁿ⁺¹(φ₁) ≫ e'.lift η = η ≫ δ ≫ Gⁿ⁺¹(φ₁)`. -/
private lemma δ_comp_map_comp_lift {S : ShortComplex A} (hS : S.ShortExact) (φ : S ⟶ e'.sc) :
    F.δ hS n ≫ (F.functor (n + 1)).map φ.τ₁ ≫ e'.lift η =
      η.app S.X₃ ≫ G.δ hS n ≫ (G.functor (n + 1)).map φ.τ₁ := by
  have hF := F.δ_naturality hS e'.sc_shortExact φ n
  have hG := G.δ_naturality hS e'.sc_shortExact φ n
  rw [← hG, ← η.naturality_assoc, ← reassoc_of% hF, δ_comp_lift]

/-- The lifts for effacements of `X` and `Y` commute with a morphism `X ⟶ Y` that extends to
`I ⟶ I'`. -/
lemma lift_comm (f : X ⟶ Y) (t : e.I ⟶ e'.I) (w : e.ι ≫ t = f ≫ e'.ι) :
    e.lift η ≫ (G.functor (n + 1)).map f = (F.functor (n + 1)).map f ≫ e'.lift η := by
  have := e.epi_δ
  rw [← cancel_epi (F.δ e.sc_shortExact n), δ_comp_lift_assoc]
  exact (δ_comp_map_comp_lift η e' e.sc_shortExact (e.scHom e' f t w)).symm

end Lift

section Biprod

variable (f : X ⟶ Y)

/-- The effacement `(ι, f ≫ ι') : X ⟶ I ⊞ I'` of `X`, for `f : X ⟶ Y`. Reducible, so that its
fields are seen by `simp`. -/
noncomputable abbrev ofBiprod : F.Effacement X n where
  I := e.I ⊞ e'.I
  ι := biprod.lift e.ι (f ≫ e'.ι)
  map_ι := by
    rw [biprod.lift_eq, Functor.map_add, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      e.map_ι, e'.map_ι, zero_comp, comp_zero, zero_comp, add_zero]

/-- The monomorphism of `e.ofBiprod e' f` is `(ι, f ≫ ι')`. -/
lemma ofBiprod_ι : (e.ofBiprod e' f).ι = biprod.lift e.ι (f ≫ e'.ι) := rfl

/-- The first component of the monomorphism of `e.ofBiprod e' f` is `ι`. -/
lemma ofBiprod_ι_comp_fst : (e.ofBiprod e' f).ι ≫ biprod.fst = 𝟙 X ≫ e.ι := by
  rw [ofBiprod_ι, biprod.lift_fst, id_comp]

/-- The second component of the monomorphism of `e.ofBiprod e' f` is `f ≫ ι'`. -/
lemma ofBiprod_ι_comp_snd : (e.ofBiprod e' f).ι ≫ biprod.snd = f ≫ e'.ι := by
  rw [ofBiprod_ι, biprod.lift_snd]

variable [Balanced B]

/-- The lift does not depend on the effacement. -/
lemma lift_eq (e₁ e₂ : F.Effacement X n) : e₁.lift η = e₂.lift η := by
  have h₁ := (e₁.ofBiprod e₂ (𝟙 X)).lift_comm η e₁ (𝟙 X) biprod.fst (e₁.ofBiprod_ι_comp_fst e₂ _)
  have h₂ := (e₁.ofBiprod e₂ (𝟙 X)).lift_comm η e₂ (𝟙 X) biprod.snd (e₁.ofBiprod_ι_comp_snd e₂ _)
  simp only [Functor.map_id, comp_id, id_comp] at h₁ h₂
  rw [← h₁, ← h₂]

/-- The lifts for effacements of `X` and `Y` commute with every morphism `X ⟶ Y`. -/
lemma lift_naturality :
    e.lift η ≫ (G.functor (n + 1)).map f = (F.functor (n + 1)).map f ≫ e'.lift η := by
  rw [e.lift_eq η (e.ofBiprod e' f)]
  exact (e.ofBiprod e' f).lift_comm η e' f biprod.snd (e.ofBiprod_ι_comp_snd e' f)

end Biprod

section Pushout

variable {S : ShortComplex A} (hS : S.ShortExact) (e : F.Effacement S.X₁ n)

/-- The effacement of `X₁` in the pushout of `X₁ ⟶ X₂` and an effacement `X₁ ⟶ I`. Reducible, so
that its fields are seen by `simp`. -/
noncomputable abbrev ofPushout : F.Effacement S.X₁ n where
  I := pushout S.f e.ι
  ι := e.ι ≫ pushout.inr S.f e.ι
  mono := by
    have := hS.mono_f
    infer_instance
  map_ι := by rw [Functor.map_comp, e.map_ι, zero_comp]

/-- The monomorphism of `e.ofPushout hS` is `X₁ ⟶ I` followed by the map to the pushout. -/
lemma ofPushout_ι : (e.ofPushout hS).ι = e.ι ≫ pushout.inr S.f e.ι := rfl

/-- The monomorphism of `e.ofPushout hS` is `X₁ ⟶ X₂` followed by the map to the pushout. -/
lemma ofPushout_ι_eq : (e.ofPushout hS).ι = S.f ≫ pushout.inl S.f e.ι := by
  rw [ofPushout_ι, pushout.condition]

/-- The composition of `X₁ ⟶ X₂` with the map from `X₂` to the cokernel of `e.ofPushout hS` is
zero. -/
lemma f_comp_inl_comp_π :
    S.f ≫ pushout.inl S.f e.ι ≫ cokernel.π (e.ofPushout hS).ι = 0 := by
  rw [← assoc, ← e.ofPushout_ι_eq hS, cokernel.condition]

/-- The morphism from a short exact sequence to that of `e.ofPushout hS` that is the identity on
`X₁`. -/
@[simps]
noncomputable def pushoutHom : S ⟶ (e.ofPushout hS).sc where
  τ₁ := 𝟙 _
  τ₂ := pushout.inl S.f e.ι
  τ₃ := (CokernelCofork.IsColimit.desc' hS.gIsCokernel
    (pushout.inl S.f e.ι ≫ cokernel.π (e.ofPushout hS).ι) (e.f_comp_inl_comp_π hS)).1
  comm₁₂ := by
    rw [id_comp]
    exact e.ofPushout_ι_eq hS
  comm₂₃ := (CokernelCofork.IsColimit.desc' hS.gIsCokernel _ (e.f_comp_inl_comp_π hS)).2.symm

variable [Balanced B]

/-- For every short exact sequence, `δ ≫ e.lift η = η ≫ δ`. -/
lemma lift_δ : F.δ hS n ≫ e.lift η = η.app S.X₃ ≫ G.δ hS n := by
  rw [e.lift_eq η (e.ofPushout hS)]
  simpa using δ_comp_map_comp_lift η (e.ofPushout hS) hS (e.pushoutHom hS)

end Pushout

end Effacement

namespace Effaceable

variable [F.Effaceable]

/-- A chosen effacement of `X` in degree `n + 1`. -/
noncomputable def effacement (X : A) (n : ℕ) : F.Effacement X n :=
  (Effaceable.nonempty (F := F) X n).some

variable {F} {G : DeltaFunctor A B}

/-- Two morphisms from an effaceable `δ`-functor are equal if their components in degree `0` are. -/
lemma hom_ext {η γ : F ⟶ G} (h : η.app 0 = γ.app 0) : η = γ := by
  apply DeltaFunctor.hom_ext
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    ext X
    have := (effacement F X n).epi_δ
    rw [← cancel_epi (F.δ (effacement F X n).sc_shortExact n), ← η.comm, ← γ.comm, ih]

variable [Balanced B]

/-- The natural transformation `Fⁿ⁺¹ ⟶ Gⁿ⁺¹` given by `η : Fⁿ ⟶ Gⁿ`. -/
noncomputable def liftNatTrans {n : ℕ} (η : F.functor n ⟶ G.functor n) :
    F.functor (n + 1) ⟶ G.functor (n + 1) where
  app X := (effacement F X n).lift η
  naturality _ _ f := (Effacement.lift_naturality _ η _ f).symm

/-- The component of `liftNatTrans η` at `X` is the lift for any effacement of `X`. -/
lemma liftNatTrans_app {n : ℕ} (η : F.functor n ⟶ G.functor n) {X : A} (e : F.Effacement X n) :
    (liftNatTrans η).app X = e.lift η :=
  Effacement.lift_eq η _ e

/-- The transformations `η` and `liftNatTrans η` commute with the connecting morphisms. -/
lemma δ_comp_liftNatTrans {n : ℕ} (η : F.functor n ⟶ G.functor n) {S : ShortComplex A}
    (hS : S.ShortExact) :
    F.δ hS n ≫ (liftNatTrans η).app S.X₁ = η.app S.X₃ ≫ G.δ hS n := by
  rw [liftNatTrans_app η (effacement F S.X₁ n), Effacement.lift_δ]

/-- The transformations `Fⁿ ⟶ Gⁿ` given by `t : F⁰ ⟶ G⁰`. -/
noncomputable def liftFamily (t : F.functor 0 ⟶ G.functor 0) : ∀ n, F.functor n ⟶ G.functor n
  | 0 => t
  | n + 1 => liftNatTrans (liftFamily t n)

/-- The transformation `liftFamily t (n + 1)` is the lift of `liftFamily t n`. -/
lemma liftFamily_succ (t : F.functor 0 ⟶ G.functor 0) (n : ℕ) :
    liftFamily t (n + 1) = liftNatTrans (liftFamily t n) := rfl

/-- The morphism of `δ`-functors `F ⟶ G` given by `t : F⁰ ⟶ G⁰`. -/
noncomputable def liftHom (t : F.functor 0 ⟶ G.functor 0) : F ⟶ G where
  app := liftFamily t
  comm hS n := by rw [liftFamily_succ, δ_comp_liftNatTrans]

/-- The component of `liftHom t` in degree `0` is `t`. -/
@[simp]
lemma liftHom_app_zero (t : F.functor 0 ⟶ G.functor 0) : (liftHom t).app 0 = t := rfl

end Effaceable

section Universal

variable [Balanced B]

/-- An effaceable `δ`-functor is universal. -/
@[stacks 010T "an effaceable δ-functor is universal (Grothendieck's Tohoku argument)"]
theorem isUniversal_of_effaceable [F.Effaceable] : F.IsUniversal where
  existsUnique _ t :=
    ⟨Effaceable.liftHom t, Effaceable.liftHom_app_zero t,
      fun _ hη ↦ Effaceable.hom_ext (hη.trans (Effaceable.liftHom_app_zero t).symm)⟩

end Universal

/-- If `A` has enough injectives and `Fⁿ(I) = 0` for `I` injective and `n > 0`, then `F` is
effaceable. -/
theorem Effaceable.of_isZero_injective [EnoughInjectives A]
    (h : ∀ (n : ℕ) (I : A) [Injective I], IsZero ((F.functor (n + 1)).obj I)) : F.Effaceable where
  nonempty X n := ⟨{ I := Injective.under X, ι := Injective.ι X, map_ι := (h n _).eq_of_tgt _ _ }⟩

/-- If `A` has enough injectives and `Fⁿ(I) = 0` for `I` injective and `n > 0`, then `F` is
universal. -/
@[stacks 010T "enough injectives and `Fⁿ(I) = 0` for `I` injective, `n > 0`: universal"]
theorem isUniversal_of_isZero_injective [Balanced B] [EnoughInjectives A]
    (h : ∀ (n : ℕ) (I : A) [Injective I], IsZero ((F.functor (n + 1)).obj I)) : F.IsUniversal :=
  have := Effaceable.of_isZero_injective F h
  isUniversal_of_effaceable F

namespace IsUniversal

variable {F} {G : DeltaFunctor A B} [F.IsUniversal]

variable [G.IsUniversal]

/-- Two universal `δ`-functors with `F⁰ ≅ G⁰` are isomorphic, by an isomorphism that extends the
given one. -/
@[stacks 010U "universal δ-functors with the same `F⁰` are isomorphic, extending `F⁰ ≅ G⁰`"]
noncomputable def isoOfIso (e : F.functor 0 ≅ G.functor 0) : F ≅ G where
  hom := lift F e.hom
  inv := lift G e.inv
  hom_inv_id := hom_ext_zero F (by simp)
  inv_hom_id := hom_ext_zero G (by simp)

end IsUniversal

end CategoryTheory.DeltaFunctor

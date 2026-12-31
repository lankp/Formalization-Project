/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineHomDescentCocycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AffineHomEtaleDatum
public import SchemeTheory.Descent.BigSiteColimits.AffineFppfFaithfullyFlat
public import SchemeTheory.Descent.Modules.AlgebraDescentFromPushout
public import SchemeTheory.MorphismsOfSchemes.Descent.QuasiAffineFlatBaseChange

/-!
# Descent of global sections along a chart

Let `f : X ⟶ Y` be a morphism of presheaves on the big fppf site of `S`, let `a` be a scheme with a
morphism to `Y`, and let `q : c ⟶ a` be a flat surjection of affine schemes. If the base change of
`f` to `c` is represented by a scheme `v`, then the groupoid `c ×[a] c` acts on `v`.

## Main results

* `AlgebraicGeometry.Space.exists_descentAction`, `AlgebraicGeometry.Space.descentAction_unique`,
  `AlgebraicGeometry.Space.descentAction_assoc`: the action exists, is unique and is associative.
* `AlgebraicGeometry.exists_transition_unitCoassoc_of_isPushout`: an associative action gives an
  isomorphism of algebras with the cocycle condition.
* `AlgebraicGeometry.exists_descentPushout_of_isPullback`: the ring of global sections of a
  quasi-compact and quasi-separated scheme with descent datum descends along a flat surjection of
  affine schemes.
* `AlgebraicGeometry.Space.exists_descentPushout_appTop_of_isPullback`: the same for the base change
  of a morphism of presheaves.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 0247](https://stacks.math.columbia.edu/tag/0247)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct CommRingCat

namespace AlgebraicGeometry

/-! ### The transition isomorphism together with its cocycle condition -/

/-- Let `R → A → T` be ring maps, and let `Q₁`, `Q₂` and `Q₃` be the pushouts `T ⊗[R] A`, `A ⊗[R] T`
and `A ⊗[R] Q₂`. Let `χ : Q₁ ≅ Q₂` be an isomorphism over `A ⊗[R] A` whose coaction `i₁ ≫ χ.hom`
satisfies the cocycle condition in `Q₃`. Then there is an isomorphism `τ : T ⊗[R] A ≃ₐ[R] A ⊗[R] T`
over `A ⊗[R] A` such that `b ↦ τ (b ⊗ 1)` is coassociative. -/
theorem exists_transition_unitCoassoc_of_isPushout
    {R A T : Type u} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    {Q₁ Q₂ Q₃ : CommRingCat.{u}}
    {i₁ : CommRingCat.of T ⟶ Q₁} {j₁ : CommRingCat.of A ⟶ Q₁}
    (po₁ : IsPushout (ofHom (algebraMap R T)) (ofHom (algebraMap R A)) i₁ j₁)
    {i₂ : CommRingCat.of A ⟶ Q₂} {j₂ : CommRingCat.of T ⟶ Q₂}
    (po₂ : IsPushout (ofHom (algebraMap R A)) (ofHom (algebraMap R T)) i₂ j₂)
    {i₃ : CommRingCat.of A ⟶ Q₃} {j₃ : Q₂ ⟶ Q₃}
    (po₃ : IsPushout (ofHom (algebraMap R A)) (ofHom (algebraMap R A) ≫ i₂) i₃ j₃)
    (χ : Q₁ ≅ Q₂)
    (h1 : ofHom (algebraMap A T) ≫ i₁ ≫ χ.hom = i₂)
    (h2 : j₁ ≫ χ.hom = ofHom (algebraMap A T) ≫ j₂)
    {Λ Λ' : Q₂ ⟶ Q₃}
    (hΛ₁ : i₂ ≫ Λ = i₃) (hΛ₂ : j₂ ≫ Λ = (i₁ ≫ χ.hom) ≫ j₃)
    (hΛ₁' : i₂ ≫ Λ' = i₃) (hΛ₂' : j₂ ≫ Λ' = j₂ ≫ j₃)
    (hcoc : (i₁ ≫ χ.hom) ≫ Λ = (i₁ ≫ χ.hom) ≫ Λ') :
    ∃ τ : (T ⊗[R] A) ≃ₐ[R] (A ⊗[R] T),
      (∀ a b : A, τ (algebraMap A T a ⊗ₜ[R] b) = a ⊗ₜ[R] algebraMap A T b) ∧
      (∀ b : T, τ (b ⊗ₜ[R] (1 : A)) = (1 : A) ⊗ₜ[R] b →
        (i₁ ≫ χ.hom).hom b = j₂.hom b) ∧
      ∀ b : T,
        LinearMap.lTensor A (ModuleCat.algebraUnitTransition R A T τ)
            (ModuleCat.algebraUnitTransition R A T τ b)
          = LinearMap.lTensor A (TensorProduct.mk R A T 1)
              (ModuleCat.algebraUnitTransition R A T τ b) := by
  refine ⟨ModuleCat.algebraTransitionOfPushout po₁ po₂ χ h1 h2,
    ModuleCat.algebraTransitionOfPushout_algebraMap_tmul po₁ po₂ χ h1 h2, fun b hb ↦ ?_,
    ModuleCat.unitCoassoc_algebraTransitionOfPushout po₁ po₂ χ h1 h2 po₃ hΛ₁ hΛ₂ hΛ₁' hΛ₂' hcoc⟩
  rw [← ModuleCat.algebraUnitTransition_apply,
    ModuleCat.algebraUnitTransition_algebraTransitionOfPushout] at hb
  refine (ConcreteCategory.bijective_of_isIso
    (CommRingCat.tensorProductIsoOfIsPushout po₂).inv).1 ?_
  exact hb.trans (CommRingCat.tensorProductIsoOfIsPushout_inv_right po₂ b).symm

/-! ### Effective descent for a datum of affine schemes -/

/-- If `A ⊗[R] C → T` is bijective for a subalgebra `C` of `T`, then `T` is the pushout of `A`
and `C`. -/
private theorem isPushout_of_bijective_productMap {R A T : Type u} [CommRing R] [CommRing A]
    [CommRing T] [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    (C : Subalgebra R T)
    (h : Function.Bijective
      (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A T) C.val)) :
    IsPushout (ofHom (algebraMap R A)) (ofHom (algebraMap R C)) (ofHom (algebraMap A T))
      (ofHom C.val.toRingHom) := by
  refine (CommRingCat.isPushout_tensorProduct R A C).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((AlgEquiv.ofBijective _ h).toRingEquiv.toCommRingCatIso) (by simp) (by simp) ?_ ?_
  · refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ x 1).trans (by simp)
  · refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ 1 x).trans (by simp)

/-- Let `R → A` be faithfully flat and `A → T` a ring map, with a descent datum on `T` given on
pushouts as in `exists_transition_unitCoassoc_of_isPushout`. Then `T` is the pushout of `A` and the
subring of invariants, on which the coaction agrees with `j₂`. -/
private theorem exists_descentPushout_of_isPushout
    {R A T : Type u} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    [Module.FaithfullyFlat R A]
    {Q₁ Q₂ Q₃ : CommRingCat.{u}}
    {i₁ : CommRingCat.of T ⟶ Q₁} {j₁ : CommRingCat.of A ⟶ Q₁}
    (po₁ : IsPushout (ofHom (algebraMap R T)) (ofHom (algebraMap R A)) i₁ j₁)
    {i₂ : CommRingCat.of A ⟶ Q₂} {j₂ : CommRingCat.of T ⟶ Q₂}
    (po₂ : IsPushout (ofHom (algebraMap R A)) (ofHom (algebraMap R T)) i₂ j₂)
    {i₃ : CommRingCat.of A ⟶ Q₃} {j₃ : Q₂ ⟶ Q₃}
    (po₃ : IsPushout (ofHom (algebraMap R A)) (ofHom (algebraMap R A) ≫ i₂) i₃ j₃)
    (χ : Q₁ ≅ Q₂)
    (h1 : ofHom (algebraMap A T) ≫ i₁ ≫ χ.hom = i₂)
    (h2 : j₁ ≫ χ.hom = ofHom (algebraMap A T) ≫ j₂)
    {Λ Λ' : Q₂ ⟶ Q₃}
    (hΛ₁ : i₂ ≫ Λ = i₃) (hΛ₂ : j₂ ≫ Λ = (i₁ ≫ χ.hom) ≫ j₃)
    (hΛ₁' : i₂ ≫ Λ' = i₃) (hΛ₂' : j₂ ≫ Λ' = j₂ ≫ j₃)
    (hcoc : (i₁ ≫ χ.hom) ≫ Λ = (i₁ ≫ χ.hom) ≫ Λ') :
    ∃ (C : CommRingCat.{u}) (k : CommRingCat.of R ⟶ C) (p : C ⟶ CommRingCat.of T),
      Function.Injective p.hom ∧ p ≫ i₁ ≫ χ.hom = p ≫ j₂ ∧
        IsPushout (ofHom (algebraMap R A)) k (ofHom (algebraMap A T)) p := by
  obtain ⟨τ, hτ, hinv, hkey⟩ :=
    exists_transition_unitCoassoc_of_isPushout po₁ po₂ po₃ χ h1 h2 hΛ₁ hΛ₂ hΛ₁' hΛ₂' hcoc
  exact ⟨CommRingCat.of ↥(ModuleCat.descentInvariants R A T τ), _, _, Subtype.val_injective,
    CommRingCat.hom_ext (RingHom.ext fun x ↦ hinv x.1 x.2), isPushout_of_bijective_productMap _
      (ModuleCat.bijective_productMap_descentInvariants_of_unitCoassoc R A T τ hτ hkey)⟩

/-- Let `Q : Sc ⟶ Sa` be a flat surjection of affine schemes and `w : Sv ⟶ Sc` a morphism with `Sv`
quasi-compact and quasi-separated, with a descent datum relative to `Q` given by an action
`s : Sc ×[Sa] Sv ⟶ Sv`. Then there are a ring `C`, a ring map `Γ(Sa) → C` and an injective ring map
`p : C → Γ(Sv)` with `Γ(Sv) = Γ(Sc) ⊗ C` over `Γ(Sa)`, and `p` is invariant under `s`. -/
theorem exists_descentPushout_of_isPullback
    {Sa Sc Sv P₁ P₂ W : Scheme.{u}} [IsAffine Sa] [IsAffine Sc]
    [CompactSpace Sv] [QuasiSeparatedSpace Sv]
    {Q : Sc ⟶ Sa} {w : Sv ⟶ Sc} (hQs : Surjective Q) (hQf : Flat Q)
    {π₁ : P₁ ⟶ Sv} {π₂ : P₁ ⟶ Sc} (sq₁ : IsPullback π₁ π₂ (w ≫ Q) Q)
    {ρ₁ : P₂ ⟶ Sc} {ρ₂ : P₂ ⟶ Sv} (sq₂ : IsPullback ρ₁ ρ₂ Q (w ≫ Q))
    {ω₁ : W ⟶ Sc} {ω₂ : W ⟶ P₂} (sq₃ : IsPullback ω₁ ω₂ Q (ρ₁ ≫ Q))
    {s : P₂ ⟶ Sv} {φ : P₁ ≅ P₂}
    (hs₁ : s ≫ w = ρ₁) (hφ₁ : φ.inv ≫ π₁ = s) (hφ₂ : φ.inv ≫ π₂ = ρ₂ ≫ w)
    {l l' : W ⟶ P₂}
    (hl₁ : l ≫ ρ₁ = ω₁) (hl₂ : l ≫ ρ₂ = ω₂ ≫ s)
    (hl₁' : l' ≫ ρ₁ = ω₁) (hl₂' : l' ≫ ρ₂ = ω₂ ≫ ρ₂)
    (hcoc : l ≫ s = l' ≫ s) :
    ∃ (C : CommRingCat.{u}) (k : Γ(Sa, ⊤) ⟶ C) (p : C ⟶ Γ(Sv, ⊤)),
      Function.Injective p.hom ∧ p ≫ s.appTop = p ≫ ρ₂.appTop ∧
        IsPushout Q.appTop k w.appTop p := by
  have _ : _root_.AlgebraicGeometry.IsAffineHom ρ₂ :=
    MorphismProperty.of_isPullback sq₂ (_root_.AlgebraicGeometry.isAffineHom_of_isAffine Q)
  have _ : CompactSpace P₂ := QuasiCompact.compactSpace_of_compactSpace ρ₂
  have _ : QuasiSeparatedSpace P₂ := quasiSeparatedSpace_of_quasiSeparated ρ₂
  let _ : Algebra ↥Γ(Sa, ⊤) ↥Γ(Sc, ⊤) := Q.appTop.hom.toAlgebra
  let _ : Algebra ↥Γ(Sc, ⊤) ↥Γ(Sv, ⊤) := w.appTop.hom.toAlgebra
  let _ : Algebra ↥Γ(Sa, ⊤) ↥Γ(Sv, ⊤) := (w ≫ Q).appTop.hom.toAlgebra
  have : IsScalarTower ↥Γ(Sa, ⊤) ↥Γ(Sc, ⊤) ↥Γ(Sv, ⊤) := .of_algebraMap_eq fun _ ↦ rfl
  have hQ : ofHom (algebraMap ↥Γ(Sa, ⊤) ↥Γ(Sc, ⊤)) = Q.appTop := rfl
  have hw : ofHom (algebraMap ↥Γ(Sc, ⊤) ↥Γ(Sv, ⊤)) = w.appTop := rfl
  have hwQ : ofHom (algebraMap ↥Γ(Sa, ⊤) ↥Γ(Sv, ⊤)) = (w ≫ Q).appTop := rfl
  have po₁ := isPushout_appTop_of_flat sq₁
  have po₂ := (isPushout_appTop_of_flat sq₂.flip).flip
  have po₃ := (isPushout_appTop_of_flat sq₃.flip).flip
  rw [← hwQ, ← hQ] at po₁ po₂
  rw [Scheme.Hom.comp_appTop, ← hQ] at po₃
  have hφ : (Scheme.appTopIso φ).hom = φ.inv.appTop := rfl
  have hφs : π₁.appTop ≫ (Scheme.appTopIso φ).hom = s.appTop := congrArg (·.appTop) hφ₁
  have hff : Module.FaithfullyFlat ↥Γ(Sa, ⊤) ↥Γ(Sc, ⊤) :=
    RingHom.faithfullyFlat_algebraMap_iff.1 (faithfullyFlat_appTop_of_flat_of_surjective Q)
  obtain ⟨C, k, p, hp, hinv, hC⟩ := exists_descentPushout_of_isPushout (R := ↥Γ(Sa, ⊤))
    (A := ↥Γ(Sc, ⊤)) (T := ↥Γ(Sv, ⊤)) (Λ := l.appTop) (Λ' := l'.appTop)
    po₁ po₂ po₃ (Scheme.appTopIso φ) (by rw [hw, hφs, ← Scheme.Hom.comp_appTop, hs₁])
    (by rw [hw, hφ, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hφ₂])
    (by rw [← Scheme.Hom.comp_appTop, hl₁])
    (by rw [hφs, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hl₂])
    (by rw [← Scheme.Hom.comp_appTop, hl₁'])
    (by rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hl₂'])
    (by rw [hφs, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hcoc])
  exact ⟨C, k, p, hp, hφs ▸ hinv, hC⟩

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c v : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a} {w : v ⟶ c}
    {Fst : yoneda.obj v ⟶ X}

/-! ### The action of the groupoid of a chart on the object of a descent datum -/

/-- Let `v` represent the base change of `f` to `c`. For morphisms `g : d ⟶ c` and `t : d ⟶ v` with
the same composite to `a` there is a morphism `u : d ⟶ v` over `g` with the same composite to `X` as
`t`. -/
theorem exists_descentAction (vsq : IsPullback Fst (yoneda.map w) f (yoneda.map q ≫ h))
    {d : BigFppfOver B S hS} (g : d ⟶ c) (t : d ⟶ v) (hgt : g ≫ q = t ≫ w ≫ q) :
    ∃ u : d ⟶ v, u ≫ w = g ∧ yoneda.map u ≫ Fst = yoneda.map t ≫ Fst := by
  have hcomm : (yoneda.map t ≫ Fst) ≫ f = yoneda.map g ≫ yoneda.map q ≫ h := by
    rw [Category.assoc, vsq.w, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, hgt, Category.assoc]
  refine ⟨yoneda.preimage (vsq.lift (yoneda.map t ≫ Fst) (yoneda.map g) hcomm), ?_, ?_⟩
  · refine yoneda.map_injective ?_
    rw [Functor.map_comp, Functor.map_preimage]
    exact vsq.lift_snd _ _ hcomm
  · rw [Functor.map_preimage]
    exact vsq.lift_fst _ _ hcomm

/-- Two morphisms to `v` with the same composites to `c` and to `X` are equal. -/
theorem descentAction_unique (vsq : IsPullback Fst (yoneda.map w) f (yoneda.map q ≫ h))
    {d : BigFppfOver B S hS} {u u' : d ⟶ v} (h1 : u ≫ w = u' ≫ w)
    (h2 : yoneda.map u ≫ Fst = yoneda.map u' ≫ Fst) : u = u' := by
  refine yoneda.map_injective (vsq.hom_ext h2 ?_)
  rw [← Functor.map_comp, ← Functor.map_comp, h1]

/-- The action of `c ×[a] c` on `v` is associative. -/
theorem descentAction_assoc (vsq : IsPullback Fst (yoneda.map w) f (yoneda.map q ≫ h))
    {P : BigFppfOver B S hS} {ρ₁ : P ⟶ c} {ρ₂ s : P ⟶ v}
    (hs₁ : s ≫ w = ρ₁) (hs₂ : yoneda.map s ≫ Fst = yoneda.map ρ₂ ≫ Fst)
    {W : BigFppfOver B S hS} {ω₁ : W ⟶ c} {ω₂ : W ⟶ P} {l l' : W ⟶ P}
    (hl₁ : l ≫ ρ₁ = ω₁) (hl₂ : l ≫ ρ₂ = ω₂ ≫ s)
    (hl₁' : l' ≫ ρ₁ = ω₁) (hl₂' : l' ≫ ρ₂ = ω₂ ≫ ρ₂) :
    l ≫ s = l' ≫ s := by
  have key : ∀ k : W ⟶ P, yoneda.map (k ≫ s) ≫ Fst = yoneda.map (k ≫ ρ₂) ≫ Fst := by
    intro k
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hs₂]
  refine descentAction_unique vsq ?_ ?_
  · rw [Category.assoc, Category.assoc, hs₁, hl₁, hl₁']
  · rw [key l, key l', hl₂, hl₂', key ω₂]

variable {A₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A₀ ⟶ X} {r : A₀ ⟶ yoneda.obj c}

/-! ### The descent datum of a representable morphism, with its action -/

/-- A cartesian square stays cartesian if its first object is replaced by an isomorphic one. -/
theorem isPullback_inv_comp_of_iso (sq : IsPullback m r f (yoneda.map q ≫ h))
    (e : A₀ ≅ yoneda.obj v) (hew : e.hom ≫ yoneda.map w = r) :
    IsPullback (e.inv ≫ m) (yoneda.map w) f (yoneda.map q ≫ h) := by
  refine sq.of_iso e (Iso.refl X) (Iso.refl (yoneda.obj c)) (Iso.refl Y) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, hew]
  · simp
  · simp

/-- Let the base change `r` of `f` to `c` be representable by morphisms with `P`. Then it is
represented by a morphism `w : v ⟶ c` with `P`, with an action `s : c ×[a] v ⟶ v` over `X` and the
induced isomorphism of `v ×[a] c` and `c ×[a] v`. -/
theorem exists_descentAction_of_isPullback {P : MorphismProperty Scheme.{u}}
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf r) :
    ∃ (v : BigFppfOver B S hS) (w : v ⟶ c) (e : A₀ ≅ yoneda.obj v),
      P ((BigFppfOver.toScheme B S hS).map w) ∧
      e.hom ≫ yoneda.map w = r ∧
      ∃ (P₁ P₂ : BigFppfOver B S hS) (π₁ : P₁ ⟶ v) (π₂ : P₁ ⟶ c)
        (ρ₁ : P₂ ⟶ c) (ρ₂ s : P₂ ⟶ v) (φ : P₁ ≅ P₂),
        IsPullback π₁ π₂ (w ≫ q) q ∧ IsPullback ρ₁ ρ₂ q (w ≫ q) ∧
        s ≫ w = ρ₁ ∧
        yoneda.map s ≫ e.inv ≫ m = yoneda.map ρ₂ ≫ e.inv ≫ m ∧
        φ.inv ≫ π₁ = s ∧ φ.inv ≫ π₂ = ρ₂ ≫ w := by
  obtain ⟨v, w, e, hwaff, hew, P₁, P₂, π₁, π₂, ρ₁, ρ₂, -, sq₁, sq₂, -, -⟩ :=
    exists_descentDatum_of_isPullback sq hr
  have vsq := isPullback_inv_comp_of_iso sq e hew
  obtain ⟨s, hs₁, hs₂⟩ := exists_descentAction vsq ρ₁ ρ₂ sq₂.w
  obtain ⟨s', hs₁', hs₂'⟩ := exists_descentAction vsq π₂ π₁ sq₁.w.symm
  have hcondh : (π₁ ≫ w) ≫ q = s' ≫ w ≫ q := by
    rw [← Category.assoc, hs₁', Category.assoc]; exact sq₁.w
  have hcondi : s ≫ w ≫ q = (ρ₂ ≫ w) ≫ q := by
    rw [← Category.assoc, hs₁, Category.assoc]; exact sq₂.w
  have hΦ₁ : sq₂.lift (π₁ ≫ w) s' hcondh ≫ ρ₁ = π₁ ≫ w := sq₂.lift_fst _ _ hcondh
  have hΦ₂ : sq₂.lift (π₁ ≫ w) s' hcondh ≫ ρ₂ = s' := sq₂.lift_snd _ _ hcondh
  have hΦ₃ : sq₁.lift s (ρ₂ ≫ w) hcondi ≫ π₁ = s := sq₁.lift_fst _ _ hcondi
  have hΦ₄ : sq₁.lift s (ρ₂ ≫ w) hcondi ≫ π₂ = ρ₂ ≫ w := sq₁.lift_snd _ _ hcondi
  have hA : sq₂.lift (π₁ ≫ w) s' hcondh ≫ s = π₁ := by
    refine descentAction_unique vsq ?_ ?_
    · rw [Category.assoc, hs₁, hΦ₁]
    · rw [Functor.map_comp, Category.assoc, hs₂, ← Category.assoc, ← Functor.map_comp, hΦ₂, hs₂']
  have hBb : sq₁.lift s (ρ₂ ≫ w) hcondi ≫ s' = ρ₂ := by
    refine descentAction_unique vsq ?_ ?_
    · rw [Category.assoc, hs₁', hΦ₄]
    · rw [Functor.map_comp, Category.assoc, hs₂', ← Category.assoc, ← Functor.map_comp, hΦ₃, hs₂]
  refine ⟨v, w, e, hwaff, hew, P₁, P₂, π₁, π₂, ρ₁, ρ₂, s,
    ⟨sq₂.lift (π₁ ≫ w) s' hcondh, sq₁.lift s (ρ₂ ≫ w) hcondi, ?_, ?_⟩, sq₁, sq₂,
    hs₁, hs₂, hΦ₃, hΦ₄⟩
  · refine sq₁.hom_ext ?_ ?_
    · rw [Category.assoc, hΦ₃, hA, Category.id_comp]
    · rw [Category.assoc, hΦ₄, ← Category.assoc, hΦ₂, hs₁', Category.id_comp]
  · refine sq₂.hom_ext ?_ ?_
    · rw [Category.assoc, hΦ₁, ← Category.assoc, hΦ₃, hs₁, Category.id_comp]
    · rw [Category.assoc, hΦ₂, hBb, Category.id_comp]

/-- Let `q : c ⟶ a` be a flat surjection of affine schemes, and let the base change of `f` to `c` be
representable by morphisms with `P`, where `P` implies quasi-compact and quasi-separated. Then it is
represented by a morphism `v ⟶ c` with `P` and an action `s` of `c ×[a] c`, and there is a ring `C`
over `Γ(a)` in `Γ(v)`, invariant under `s`, with `Γ(v) = Γ(c) ⊗ C` over `Γ(a)`. -/
theorem exists_descentPushout_appTop_of_isPullback {P : MorphismProperty Scheme.{u}}
    (hPqc : P ≤ (@QuasiCompact.{u} : MorphismProperty Scheme.{u}))
    (hPqs : P ≤ (@QuasiSeparated.{u} : MorphismProperty Scheme.{u}))
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf r)
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q)) :
    ∃ (v : BigFppfOver B S hS) (w : v ⟶ c) (e : A₀ ≅ yoneda.obj v),
      P ((BigFppfOver.toScheme B S hS).map w) ∧
      e.hom ≫ yoneda.map w = r ∧
      ∃ (P₂ : BigFppfOver B S hS) (ρ₁ : P₂ ⟶ c) (ρ₂ s : P₂ ⟶ v),
        IsPullback ρ₁ ρ₂ q (w ≫ q) ∧ s ≫ w = ρ₁ ∧
        yoneda.map s ≫ e.inv ≫ m = yoneda.map ρ₂ ≫ e.inv ≫ m ∧
      ∃ (C : CommRingCat.{u}) (k : Γ((BigFppfOver.toScheme B S hS).obj a, ⊤) ⟶ C)
        (p : C ⟶ Γ((BigFppfOver.toScheme B S hS).obj v, ⊤)),
        Function.Injective p.hom ∧
        p ≫ ((BigFppfOver.toScheme B S hS).map s).appTop =
          p ≫ ((BigFppfOver.toScheme B S hS).map ρ₂).appTop ∧
        IsPushout ((BigFppfOver.toScheme B S hS).map q).appTop k
          ((BigFppfOver.toScheme B S hS).map w).appTop p := by
  obtain ⟨v, w, e, hwaff, hew, P₁, P₂, π₁, π₂, ρ₁, ρ₂, s, φ, sq₁, sq₂,
    hs₁, hs₂, hφ₁, hφ₂⟩ := exists_descentAction_of_isPullback sq hr
  refine ⟨v, w, e, hwaff, hew, P₂, ρ₁, ρ₂, s, sq₂, hs₁, hs₂, ?_⟩
  have vsq := isPullback_inv_comp_of_iso sq e hew
  -- the triple fibre product, and the two morphisms to `P₂` whose images under `s` agree
  let ω₂ := pullback.snd q (ρ₁ ≫ q)
  have sq₃ : IsPullback _ ω₂ q (ρ₁ ≫ q) := IsPullback.of_hasPullback q (ρ₁ ≫ q)
  have cond : pullback.fst q (ρ₁ ≫ q) ≫ q = (ω₂ ≫ s) ≫ w ≫ q := by
    rw [Category.assoc, reassoc_of% hs₁]; exact sq₃.w
  have cond' : pullback.fst q (ρ₁ ≫ q) ≫ q = (ω₂ ≫ ρ₂) ≫ w ≫ q := by
    rw [Category.assoc, ← sq₂.w]; exact sq₃.w
  have hcoc := descentAction_assoc vsq hs₁ hs₂ (sq₂.lift_fst _ _ cond) (sq₂.lift_snd _ _ cond)
    (sq₂.lift_fst _ _ cond') (sq₂.lift_snd _ _ cond')
  -- pass to schemes
  let F := BigFppfOver.toScheme B S hS
  have _ : QuasiCompact (F.map w) := hPqc _ hwaff
  have _ : QuasiSeparated (F.map w) := hPqs _ hwaff
  have _ : CompactSpace (F.obj v) := QuasiCompact.compactSpace_of_compactSpace (F.map w)
  have _ : QuasiSeparatedSpace (F.obj v) := quasiSeparatedSpace_of_quasiSeparated (F.map w)
  exact exists_descentPushout_of_isPullback hqs hqf (φ := F.mapIso φ) (s := F.map s)
    (by rw [← F.map_comp]; exact sq₁.map F) (by rw [← F.map_comp]; exact sq₂.map F)
    (by rw [← F.map_comp]; exact sq₃.map F)
    (by rw [← F.map_comp, hs₁]) (by rw [Functor.mapIso_inv, ← F.map_comp, hφ₁])
    (by rw [Functor.mapIso_inv, ← F.map_comp, ← F.map_comp, hφ₂])
    (by rw [← F.map_comp, sq₂.lift_fst _ _ cond])
    (by rw [← F.map_comp, ← F.map_comp, sq₂.lift_snd _ _ cond])
    (by rw [← F.map_comp, sq₂.lift_fst _ _ cond'])
    (by rw [← F.map_comp, ← F.map_comp, sq₂.lift_snd _ _ cond'])
    (by rw [← F.map_comp, hcoc, F.map_comp])

end Space

end AlgebraicGeometry

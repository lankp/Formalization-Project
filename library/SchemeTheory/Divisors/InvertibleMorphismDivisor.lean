/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ProjectiveBundleCohomology.IsoDerived
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.Divisors.ZeroSchemeExactSequenceTwist
public import SchemeTheory.Divisors.ZeroSchemeFactorization
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.PullbackUnitComparisonSection

/-!
# The divisor of a morphism of invertible modules

Let $\tau \colon N \to L$ be a morphism of invertible modules on a scheme $X$.  It is a section of
$N^{-1} \otimes L$ with the same scheme of zeros.  On an integral scheme a nonzero $\tau$ is
injective, and its cokernel is supported on this scheme.

## Main definitions

* `AlgebraicGeometry.homSection`: the section of $N^{-1} \otimes L$ of a morphism $N \to L$.

## Main results

* `AlgebraicGeometry.isInvertible_iff_nonempty_hasInverse`: a module is invertible if and only if it
  has a tensor inverse.
* `AlgebraicGeometry.pullbackGlobalSections_homSection_eq_zero_iff`: the section and the morphism
  pull back to zero along the same morphisms.
* `AlgebraicGeometry.exists_shortExact_of_factors_iff`: the exact sequence of the divisor.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

/-- The third term of a short exact sequence can be replaced along an isomorphism. -/
private theorem _root_.CategoryTheory.ShortComplex.ShortExact.exists_of_iso_right {C : Type*}
    [Category* C] [HasZeroMorphisms C] {A B D D' : C} {f : A ⟶ B} {g : B ⟶ D} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) (θ : D ≅ D') :
    ∃ (g' : B ⟶ D') (w' : f ≫ g' = 0), (ShortComplex.mk f g' w').ShortExact :=
  ⟨g ≫ θ.hom, by rw [reassoc_of% w, zero_comp], ShortComplex.shortExact_of_iso
    (S₁ := ShortComplex.mk f g w)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) θ (by simp) (by simp)) h⟩

variable {X : Scheme.{u}}

/-- A module over a scheme is invertible if and only if it has a tensor inverse. -/
theorem isInvertible_iff_nonempty_hasInverse (M : X.Modules) :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M ↔
      Nonempty (HasInverse M) := by
  constructor
  · intro _
    have := isEquivalence_tensorLeft X M
    exact ⟨hasInverse_of_tensorLeft_isEquivalence⟩
  · rintro ⟨h⟩
    exact (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
      ((DCAG.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence _ _ _).mpr
        h.tensorLeftEquivalence.isEquivalence_functor)

variable {N L : X.Modules} (h : HasInverse N) (τ : N ⟶ L)

/-- The tensor inverse of a module is invertible. -/
theorem isInvertible_hasInverse_inv (h : HasInverse N) :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property h.inv :=
  (isInvertible_iff_nonempty_hasInverse _).mpr ⟨⟨N, h.isoRight, h.isoLeft⟩⟩

/-- The tensor product of two invertible modules is invertible. -/
theorem isInvertible_tensor (M L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (M ⊗ L : X.Modules) := by
  refine (isInvertible_iff_nonempty_hasInverse _).mpr
    (((invertible_tfae (M ⊗ L : X.Modules)).out 1 3).mp ?_)
  have := isEquivalence_tensorLeft X M
  have := isEquivalence_tensorLeft X L
  exact Functor.isEquivalence_of_iso (tensorLeftTensor M L).symm

/-- The section of $N^{-1} \otimes L$ of a morphism `N ⟶ L`. -/
def homSection : (h.inv ⊗ L : X.Modules).sections :=
  (h.inv ⊗ L : X.Modules).unitHomEquiv (h.isoRight.inv ≫ h.inv ◁ τ)

/-- The morphism $\mathcal{O} \to N^{-1} \otimes L$ of the section `homSection`. -/
private theorem unitHomEquiv_symm_homSection :
    (h.inv ⊗ L : X.Modules).unitHomEquiv.symm (homSection h τ) = h.isoRight.inv ≫ h.inv ◁ τ :=
  Equiv.symm_apply_apply _ _

/-- A global section is zero if and only if its value on the whole scheme is. -/
private theorem unitHomEquiv_eval_top_eq_zero_iff {M : X.Modules} (φ : 𝟙_ X.Modules ⟶ M) :
    (M.unitHomEquiv φ).eval (op ⊤) = 0 ↔ φ = 0 := by
  constructor
  · intro H
    refine M.unitHomEquiv.injective (Scheme.Modules.sections_ext_of_eval_top ?_)
    rw [H]
    rfl
  · rintro rfl
    rfl

/-- A morphism `τ` out of an invertible module is recovered from $N^{-1} \otimes \tau$. -/
private theorem eq_whiskerLeft_inv (h : HasInverse N) (τ : N ⟶ L) :
    τ = (λ_ N).inv ≫ h.isoLeft.inv ▷ N ≫ (α_ _ _ _).hom ≫ N ◁ h.inv ◁ τ ≫
      (α_ _ _ _).inv ≫ h.isoLeft.hom ▷ L ≫ (λ_ L).hom := by
  rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    inv_hom_whiskerRight_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The morphisms $N^{-1} \otimes \tau$ and `τ` pull back to zero along the same morphisms. -/
private theorem pullback_map_whiskerLeft_eq_zero_iff {T : Scheme.{u}} (f : T ⟶ X) :
    (Scheme.Modules.pullback f).map (h.inv ◁ τ) = 0 ↔ (Scheme.Modules.pullback f).map τ = 0 := by
  have := isInvertible_hasInverse_inv h
  have := (isInvertible_iff_nonempty_hasInverse N).mpr ⟨h⟩
  refine ⟨fun H ↦ ?_, pullback_whiskerLeft_eq_zero f h.inv τ⟩
  have H' := pullback_whiskerLeft_eq_zero f N _ H
  rw [eq_whiskerLeft_inv h τ]
  simp only [Functor.map_comp, H', zero_comp, comp_zero]

/-- The section of $N^{-1} \otimes L$ of `τ` pulls back to zero if and only if `τ` does. -/
theorem pullbackGlobalSections_homSection_eq_zero_iff {T : Scheme.{u}} (f : T ⟶ X) :
    pullbackGlobalSections f _ ((homSection h τ).eval (op ⊤)) = 0 ↔
      (Scheme.Modules.pullback f).map τ = 0 := by
  rw [DCAG.PullbackUnitComparisonSection.pullbackGlobalSections_unitHomEquiv,
    unitHomEquiv_symm_homSection, ← pullback_map_whiskerLeft_eq_zero_iff h τ f]
  refine (unitHomEquiv_eval_top_eq_zero_iff _).trans ?_
  refine (Preadditive.IsIso.comp_left_eq_zero
    (DCAG.PullbackAlgebra.pullbackUnitIso f.toLRSHom.toShHom).inv _).trans ?_
  refine (Eq.congr_left ((Scheme.Modules.pullback f).map_comp h.isoRight.inv
    (h.inv ◁ τ))).trans ?_
  exact Preadditive.IsIso.comp_left_eq_zero ((Scheme.Modules.pullback f).map h.isoRight.inv) _

/-- The section of $N^{-1} \otimes L$ of a nonzero morphism is not zero. -/
private theorem eval_top_homSection_ne_zero (hτ : τ ≠ 0) : (homSection h τ).eval (op ⊤) ≠ 0 := by
  have := (isInvertible_iff_nonempty_hasInverse N).mpr ⟨h⟩
  have := isEquivalence_tensorLeft X N
  refine fun H ↦ hτ ?_
  have H' := (Preadditive.IsIso.comp_left_eq_zero h.isoRight.inv _).mp
    ((unitHomEquiv_eval_top_eq_zero_iff _).mp H)
  have h0 : N ◁ h.inv ◁ τ = 0 := by
    rw [H']
    exact (tensorLeft N).map_zero _ _
  rw [eq_whiskerLeft_inv h τ, h0]
  simp only [zero_comp, comp_zero]

/-- Let `i` and `j` be monomorphisms to `X` that factor through each other.  Then the restrictions
of a module along `i` and `j` have isomorphic direct images on `X`. -/
theorem nonempty_pushforward_pullback_iso_of_factors {V Z : Scheme.{u}} (i : V ⟶ X) [Mono i]
    (j : Z ⟶ X) [Mono j] {a : Z ⟶ V} (ha : a ≫ i = j) {b : V ⟶ Z} (hb : b ≫ j = i) (B : X.Modules) :
    Nonempty ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj B) ≅
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj B)) := by
  have : IsIso a := ⟨b, by rw [← cancel_mono j, Category.assoc, hb, ha, Category.id_comp],
    by rw [← cancel_mono i, Category.assoc, ha, hb, Category.id_comp]⟩
  have : IsIso (Scheme.Modules.pullbackPushforwardAdjunction a).unit :=
    DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.isIso_pullbackPushforwardAdjunction_unit a
  exact ⟨(Scheme.Modules.pushforward j).mapIso
      (((Scheme.Modules.pullbackCongr ha.symm).app B) ≪≫
        ((Scheme.Modules.pullbackComp a i).symm.app B)) ≪≫
      (Scheme.Modules.pushforwardCongr ha.symm).app _ ≪≫
      (Scheme.Modules.pushforwardComp a i).symm.app _ ≪≫
      (Scheme.Modules.pushforward i).mapIso
        ((asIso (Scheme.Modules.pullbackPushforwardAdjunction a).unit).symm.app _)⟩

/-- **The divisor of a morphism of invertible modules.**  Let `τ : N ⟶ L` be a nonzero morphism of
invertible modules on an integral scheme, and let `i : V ⟶ X` be a monomorphism through which
exactly the morphisms $f$ with $f^*\tau = 0$ factor.  Then for each invertible $A$ there is an exact
sequence $0 \to A \to A \otimes N^{-1} \otimes L \to i_*i^*(A \otimes N^{-1} \otimes L) \to 0$. -/
theorem exists_shortExact_of_factors_iff [IsIntegral X]
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (hτ : τ ≠ 0)
    {V : Scheme.{u}} (i : V ⟶ X) [Mono i]
    (H : ∀ {T : Scheme.{u}} (f : T ⟶ X),
      (Scheme.Modules.pullback f).map τ = 0 ↔ ∃ g : T ⟶ V, g ≫ i = f)
    (A : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property A] :
    ∃ (f : A ⟶ A ⊗ (h.inv ⊗ L)) (g : A ⊗ (h.inv ⊗ L) ⟶ (Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj (A ⊗ (h.inv ⊗ L)))) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact := by
  have := isInvertible_hasInverse_inv h
  have := isInvertible_tensor h.inv L
  obtain ⟨w, hw⟩ := shortExact_zeroScheme_twist_of_isRegularSection X (h.inv ⊗ L) (homSection h τ)
    (isRegularSection_of_eval_top_ne_zero _ _ (eval_top_homSection_ne_zero h τ hτ)) A
  obtain ⟨a, ha⟩ := (H _).mp ((pullbackGlobalSections_homSection_eq_zero_iff h τ _).mp
    ((pullbackSection_eq_zero_iff_factorsThrough_zeroScheme _ _ _ _).mpr ⟨𝟙 _, Category.id_comp _⟩))
  obtain ⟨b, hb⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme _ _ _ i).mp
    ((pullbackGlobalSections_homSection_eq_zero_iff h τ _).mpr
      ((H i).mpr ⟨𝟙 _, Category.id_comp _⟩))
  obtain ⟨θ⟩ := nonempty_pushforward_pullback_iso_of_factors i _ ha hb (A ⊗ (h.inv ⊗ L))
  exact ⟨_, hw.exists_of_iso_right θ⟩

end AlgebraicGeometry

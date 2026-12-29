/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InvertibleDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal
public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctorHom
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.NonVacuity

/-!
# Relative Serre functors and the relative dualizing complex

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces.  Then `Perf(Y)` has an
`f`-Serre functor if and only if `f^× 𝒪_X` is an invertible object of `D(Y)`; the Serre functor is
then `P ↦ P ⊗^L f^× 𝒪_X`.

## Main definitions

* `DCAG.Duality.SerreFunctor.ofIsInvertible`: the `f`-Serre functor
  `P ↦ P ⊗^L f^× 𝒪_X` when `f^× 𝒪_X` is invertible.

## Main results

* `DCAG.Duality.isIso_of_forall_perf_bijective_comp`: a morphism of `D_qc(Y)` that induces
  bijections on morphisms out of perfect objects is an isomorphism.
* `DCAG.Duality.SerreFunctor.nonempty_iso`: `𝕊(P) ≅ P ⊗^L f^× 𝒪_X` for every
  `f`-Serre functor `𝕊`.
* `DCAG.Duality.nonempty_serreFunctor_iff_isInvertible`: `Perf(Y)` has an `f`-Serre
  functor if and only if `f^× 𝒪_X` is invertible.

## References

* [GL26b, Lemma 4.4]
* [Stacks Project, Tag 001P](https://stacks.math.columbia.edu/tag/001P)
* [Stacks Project, Tag 0149](https://stacks.math.columbia.edu/tag/0149)
* [Stacks Project, Tag 09IY](https://stacks.math.columbia.edu/tag/09IY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG.Duality

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- Let `Y` be a quasi-compact and quasi-separated algebraic space and `φ : M ⟶ N` a morphism of
`D_qc(Y)`.  If composition with `φ` is a bijection `Hom(Q, M) ⟶ Hom(Q, N)` for every perfect `Q`,
then `φ` is an isomorphism: the cone of `φ` receives no nonzero morphism from the shifts of a
compact generator ([Stacks, Tags 0149 and 09IY]). -/
theorem isIso_of_forall_perf_bijective_comp (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) {M N : D B S hS Y} (hM : Dqc Y M)
    (hN : Dqc Y N) (φ : M ⟶ N)
    (h : ∀ Q : D B S hS Y, Perf Y Q → Function.Bijective fun g : Q ⟶ M ↦ g ≫ φ) : IsIso φ := by
  have : (Dqc Y).IsClosedUnderIsomorphisms := ⟨fun e h ↦ IntegralTransform.Dqc_of_iso e h⟩
  obtain ⟨G, hG⟩ := RelativelyQuasiPerfect.exists_isCompactGeneratorQc Y hYqc hYqs
  have hGp : Perf Y G.obj := hG.perf hYqc hYqs
  obtain ⟨C, ψ, δ, hT⟩ := distinguished_cocone_triangle φ
  have hC : Dqc Y C := (Dqc Y).ext_of_isTriangulatedClosed₃ _ hT hM hN
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((isCompactGeneratorQc_iff.1 hG).2 C hC fun n g ↦ ?_)
  have hQ : ∀ (k : ℤ) (Q : D B S hS Y), Perf Y Q → Perf Y (Q⟦k⟧) := fun k _ hQ ↦
    RingedSite.isPerfect_shift_general (smallEtaleRingedSite B S hS Y.1 Y.2) hQ k
  have h₁ : g ≫ δ = 0 := by
    apply (InternalHomTrace.bijective_comp_shift φ hQ h 1 _ (hQ n _ hGp)).1
    have h31 := comp_distTriang_mor_zero₃₁ _ hT
    simp only [Triangle.mk_mor₃, Triangle.mk_mor₁] at h31
    simp [h31]
  obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₃ _ hT g h₁
  obtain ⟨a, ha⟩ := (h _ (hQ n _ hGp)).2 b
  have h12 := comp_distTriang_mor_zero₁₂ _ hT
  simp only [Triangle.mk_mor₁, Triangle.mk_mor₂] at h12 hb
  rw [hb, ← show a ≫ φ = b from ha, Category.assoc, h12, comp_zero]

section Duality

variable {f : Y ⟶ X} (hf : IsQcqsHom f)

/-- **`𝕊(P) ≅ P ⊗^L f^× 𝒪_X`** for an `f`-Serre functor `𝕊` and `P ∈ Perf(Y)`.  The bijections
`Hom(Q, 𝕊(P)) ≃ Hom(Q, P ⊗^L f^× 𝒪_X)` are natural in `Q ∈ Perf(Y)`, so they are composition with
one morphism `𝕊(P) ⟶ P ⊗^L f^× 𝒪_X` ([Stacks, Tag 001P]), which is an isomorphism by
`isIso_of_forall_perf_bijective_comp`. -/
theorem SerreFunctor.nonempty_iso (𝕊 : SerreFunctor f) (P : (Perf Y).FullSubcategory) :
    Nonempty ((𝕊.equivalence.functor.obj P).obj ≅
      AlgebraicSpace.tensorObj P.obj (upperTimesStructure f hf)) := by
  let φ := 𝕊.homEquiv hf P (𝕊.equivalence.functor.obj P) (𝟙 _)
  have hφ : ∀ Q : D B S hS Y, Perf Y Q →
      Function.Bijective fun g : Q ⟶ (𝕊.equivalence.functor.obj P).obj ↦ g ≫ φ := fun Q hQ ↦ by
    have h : (fun g : Q ⟶ (𝕊.equivalence.functor.obj P).obj ↦ g ≫ φ) =
        𝕊.homEquiv hf P ⟨Q, hQ⟩ := by
      funext g
      have := 𝕊.homEquiv_precomp hf P (Q' := ⟨Q, hQ⟩) (ObjectProperty.homMk g) (𝟙 _)
      rw [Category.comp_id] at this
      exact this.symm
    rw [h]
    exact Equiv.bijective _
  have := isIso_of_forall_perf_bijective_comp hf.srcQc hf.srcQs
    (qcohDerived_of_isPerfect_derivedCategoryB Y _ (𝕊.equivalence.functor.obj P).property)
    (AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y _ _
      (qcohDerived_of_isPerfect_derivedCategoryB Y _ P.property)
      (dqc_upperTimesStructure f hf)) φ hφ
  exact ⟨asIso φ⟩

section

attribute [local instance] Mates.monoidalD

/-- If `Perf(Y)` has an `f`-Serre functor `𝕊`, then `f^× 𝒪_X` is invertible: its inverse is a
perfect `P₀` with `𝕊(P₀) ≅ 𝒪_Y`. -/
theorem SerreFunctor.isInvertible (𝕊 : SerreFunctor f) :
    IsInvertible (upperTimesStructure f hf) := by
  let O : (Perf Y).FullSubcategory :=
    ⟨IntegralTransform.structureObj Y, isPerfect_of_isInvertible Y _ <|
    CategoryTheory.MonoidalCategory.isInvertible_unit (C := D B S hS Y)⟩
  let P₀ := 𝕊.equivalence.functor.objPreimage O
  obtain ⟨e⟩ := 𝕊.nonempty_iso hf P₀
  let i : AlgebraicSpace.tensorObj P₀.obj (upperTimesStructure f hf) ≅
      IntegralTransform.structureObj Y :=
    e.symm ≪≫ (Perf Y).ι.mapIso (𝕊.equivalence.functor.objObjPreimageIso O)
  exact ⟨⟨P₀.obj, ((tensorBraiding Y).app _).app _ ≪≫ i, i⟩⟩

/-- `P ↦ P ⊗^L L` on `Perf(Y)`, for `L` perfect. -/
def tensorPerf (L : D B S hS Y) (hL : Perf Y L) :
    (Perf Y).FullSubcategory ⥤ (Perf Y).FullSubcategory :=
  (Perf Y).lift ((Perf Y).ι ⋙ (AlgebraicSpace.tensor Y).flip.obj L) fun P ↦
    RelativelyQuasiPerfect.perf_tensorObj P.property hL

/-- For `L` invertible, `P ↦ P ⊗^L L` is an autoequivalence of `Perf(Y)`. -/
theorem isEquivalence_tensorPerf {L : D B S hS Y} (hL : IsInvertible L) :
    (tensorPerf L (isPerfect_of_isInvertible Y L hL)).IsEquivalence := by
  obtain ⟨h⟩ := hL
  have hN : Perf Y h.inv := isPerfect_of_isInvertible Y h.inv ⟨h.hasInverseInv⟩
  have : ((AlgebraicSpace.tensor Y).flip.obj L).IsEquivalence :=
    h.tensorRightEquivalence.isEquivalence_functor
  exact
    { faithful := inferInstanceAs ((Perf Y).lift ((Perf Y).ι ⋙ (AlgebraicSpace.tensor Y).flip.obj L)
      _).Faithful
      full := inferInstanceAs ((Perf Y).lift ((Perf Y).ι ⋙ (AlgebraicSpace.tensor Y).flip.obj L)
        _).Full
      essSurj :=
        ⟨fun P ↦ ⟨⟨AlgebraicSpace.tensorObj P.obj h.inv,
          RelativelyQuasiPerfect.perf_tensorObj P.property hN⟩,
        ⟨ObjectProperty.isoMk _ (h.tensorRightEquivalence.counitIso.app P.obj)⟩⟩⟩ }

variable (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X) (hfp : IsProperHom f)

/-- **The `f`-Serre functor `P ↦ P ⊗^L f^× 𝒪_X`** of a proper morphism `f : Y ⟶ X` of Noetherian
algebraic spaces with `f^× 𝒪_X` invertible. -/
def SerreFunctor.ofIsInvertible (h : IsInvertible (upperTimesStructure f hf)) :
    SerreFunctor f where
  equivalence :=
    have := isEquivalence_tensorPerf h
    (tensorPerf _ (isPerfect_of_isInvertible Y _ h)).asEquivalence
  iso := dualPushSheafHomIsoTensor f hf hY hX hfp

include hY hX hfp in
/-- For a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces, `Perf(Y)` has an `f`-Serre
functor if and only if `f^× 𝒪_X` is invertible. -/
theorem nonempty_serreFunctor_iff_isInvertible :
    Nonempty (SerreFunctor f) ↔ IsInvertible (upperTimesStructure f hf) :=
  ⟨fun ⟨𝕊⟩ ↦ 𝕊.isInvertible hf, fun h ↦ ⟨.ofIsInvertible hf hY hX hfp h⟩⟩

end

end Duality

end DCAG.Duality

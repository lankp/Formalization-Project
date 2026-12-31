/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Fiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Fibres of étale morphisms

## Main definitions

* `AlgebraicGeometry.fiberMap`: the morphism of fibres of a commutative square of schemes.

## Main results

* `AlgebraicGeometry.LocallyQuasiFinite.of_etale`: étale morphisms are locally quasi-finite.
* `AlgebraicGeometry.finite_residueField_of_etale_fibers`,
  `AlgebraicGeometry.isSeparable_residueField_of_etale_fibers`: if all fibres are étale, then the
  extensions of residue fields are finite and separable.
* `AlgebraicGeometry.etale_fiberMap`: the morphism of fibres is étale if the vertical morphisms of
  the square are.

## References

* [Stacks Project, Tag 04NI](https://stacks.math.columbia.edu/tag/04NI)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

/-- An étale morphism of schemes is locally quasi-finite. -/
@[ega "IV 17.4.3" "étale morphisms"]
instance LocallyQuasiFinite.of_etale {X S : Scheme.{u}} (f : X ⟶ S)
    [Etale f] : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  have h := f.etale_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  constructor
  intro p hp
  exact Algebra.FormallyUnramified.finite_of_free _ _

private lemma residueFieldMap_finiteType_formallyUnramified
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hfib : ∀ s : S, Etale (f.fiberToSpecResidueField s)) (x : X) :
    (f.residueFieldMap x).hom.FiniteType ∧
      (f.residueFieldMap x).hom.FormallyUnramified := by
  have := hfib (f x)
  have : LocallyQuasiFinite (f.fiberToSpecResidueField (f x)) :=
    LocallyQuasiFinite.of_etale _
  have : IsLocallyArtinian (f.fiber (f x)) :=
    IsLocallyArtinian.of_locallyQuasiFinite (f.fiberToSpecResidueField (f x))
  have : IsClosedImmersion (f.asFiberHom x) :=
    IsClosedImmersion.of_isPreimmersion _ (isClosed_discrete _)
  have hft : LocallyOfFiniteType (Spec.map (f.residueFieldMap x)) := by
    rw [← f.asFiberHom_fiberToSpecResidueField x]
    infer_instance
  have hfu : FormallyUnramified (Spec.map (f.residueFieldMap x)) := by
    rw [← f.asFiberHom_fiberToSpecResidueField x]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  exact ⟨(HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft,
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp hfu⟩

private lemma residueField_finite_separable_of_etale_fibers
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hfib : ∀ s : S, Etale (f.fiberToSpecResidueField s)) (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Module.Finite (S.residueField (f x)) (X.residueField x) ∧
      Algebra.IsSeparable (S.residueField (f x)) (X.residueField x) := by
  obtain ⟨hft, hfu⟩ := residueFieldMap_finiteType_formallyUnramified f hfib x
  algebraize [(f.residueFieldMap x).hom]
  exact ⟨Algebra.FormallyUnramified.finite_of_free _ _,
    Algebra.FormallyUnramified.isSeparable _ _⟩

/-- If the fibres of `f` are étale, then the residue field of `x` is finite over that of `f x`. -/
lemma finite_residueField_of_etale_fibers
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hfib : ∀ s : S, Etale (f.fiberToSpecResidueField s)) (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Module.Finite (S.residueField (f x)) (X.residueField x) :=
  (residueField_finite_separable_of_etale_fibers f hfib x).1

/-- If the fibres of `f` are étale, then the residue field of `x` is separable over that of
`f x`. -/
lemma isSeparable_residueField_of_etale_fibers
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hfib : ∀ s : S, Etale (f.fiberToSpecResidueField s)) (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Algebra.IsSeparable (S.residueField (f x)) (X.residueField x) :=
  (residueField_finite_separable_of_etale_fibers f hfib x).2

section FiberMap

variable {U' U V' V : Scheme.{u}}

/-- An étale morphism is étale on the spectra of the residue fields. -/
lemma etale_residueFieldMap {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    (x : X) : Etale (Spec.map (f.residueFieldMap x)) := by
  have hfib : ∀ y : Y, Etale (f.fiberToSpecResidueField y) := fun _ ↦ inferInstance
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
    finite_residueField_of_etale_fibers f hfib x
  have : Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x) :=
    isSeparable_residueField_of_etale_fibers f hfib x
  have : Module.FinitePresentation (Y.residueField (f x)) (X.residueField x) :=
    Module.finitePresentation_of_finite _ _
  have h : Algebra.Etale (Y.residueField (f x)) (X.residueField x) :=
    ⟨Algebra.FormallyEtale.of_isSeparable _ _, inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h

private lemma etale_asFiberHom {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    (x : X) : Etale (f.asFiberHom x) := by
  have : Etale (f.fiberToSpecResidueField (f x)) := inferInstance
  have hcomp : Etale (f.asFiberHom x ≫ f.fiberToSpecResidueField (f x)) := by
    rw [f.asFiberHom_fiberToSpecResidueField]
    exact etale_residueFieldMap f x
  exact Etale.of_comp (f := f.asFiberHom x) (g := f.fiberToSpecResidueField (f x))

/-- The morphism from the fibre of `f'` over `v'` to the fibre of `f` over `g v'`, for a commutative
square. -/
noncomputable def fiberMap (f' : U' ⟶ V') (g' : U' ⟶ U)
    (g : V' ⟶ V) (f : U ⟶ V) (h : g' ≫ f = f' ≫ g) (v' : V') :
    f'.fiber v' ⟶ f.fiber (g v') :=
  pullback.map _ _ _ _ g' (Spec.map (g.residueFieldMap v')) g h.symm (by simp)

/-- In a commutative square of schemes with étale vertical morphisms, the morphism of fibres is
étale. -/
@[stacks 04NI]
lemma etale_fiberMap (f' : U' ⟶ V') (g' : U' ⟶ U)
    (g : V' ⟶ V) (f : U ⟶ V) (h : g' ≫ f = f' ≫ g) (v' : V')
    [Etale g'] [Etale g] : Etale (fiberMap f' g' g f h v') := by
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun _ _ _ _ ↦ inferInstance⟩
  have hm₁ := MorphismProperty.pullbackMap (P := @Etale)
    (g' := pullback.fst g (V.fromSpecResidueField (g v'))) (inferInstance : Etale (𝟙 U'))
    (etale_asFiberHom g v') (Category.id_comp f').symm (g.asFiberHom_fiberι v').symm
  have hm₂ := MorphismProperty.pullbackMap (P := @Etale) (inferInstance : Etale g')
    (inferInstance : Etale (𝟙 (Spec (V.residueField (g v'))))) h.symm
    (Category.id_comp (V.fromSpecResidueField (g v'))).symm
  have key : ∀ {S' S : Scheme.{u}} (s' : S' ⟶ V') (s : S ⟶ V) (k : S' ⟶ S)
      (h₂ : s' ≫ g = k ≫ s), pullback.map f' s' f s g' k g h.symm h₂ =
        pullback.map f' s' f' (pullback.fst g s) (𝟙 _) (pullback.lift s' k h₂) (𝟙 _)
          (by simp) (by simp) ≫ (pullbackRightPullbackFstIso g s f').hom ≫
        pullback.map (f' ≫ g) s f s g' (𝟙 _) (𝟙 _) (by simp [h]) (by simp) := by
    intro S' S s' s k h₂
    apply pullback.hom_ext <;>
      simp [pullback.map]
  rw [fiberMap, key]
  exact MorphismProperty.comp_mem _ _ _ hm₁ (MorphismProperty.comp_mem _ _ _ inferInstance hm₂)

end FiberMap

end AlgebraicGeometry

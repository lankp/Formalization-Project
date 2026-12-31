/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UnramifiedMonomorphism.lean,
UnramifiedFormallyUnramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Unramified monomorphisms of algebraic spaces

## Main results

* `isUnramified_of_isLocallyOfFiniteType_of_mono`: a monomorphism of algebraic spaces that is
  locally of finite type is unramified.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 05W6
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The morphism of schemes that a monomorphism of algebraic spaces induces on étale charts is
formally unramified. -/
private theorem holdsOnEveryEtaleChart_formallyUnramified_of_mono (f : X ⟶ Y) [Mono f] :
    HoldsOnEveryEtaleChart B S hS (@FormallyUnramified.{u}) f := by
  intro U V a b h ha hb comm
  let T := BigFppfOver.toScheme B S hS
  -- `U ×_V U ⟶ U ×_X U`, where `U ×_X U` is étale over `U`
  have hk : yoneda.map (pullback.fst h h) ≫ a = yoneda.map (pullback.snd h h) ≫ a := by
    rw [← cancel_mono f, Category.assoc, Category.assoc, ← comm, ← Category.assoc,
      ← Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition]
  let m := ha.rep.lift' (pullback.fst h h) (pullback.snd h h) hk
  let d : U ⟶ pullback h h := pullback.lift (𝟙 U) (𝟙 U) rfl
  have hm₁ : m ≫ ha.rep.fst' a = pullback.fst h h := by simp [m]
  have hm₂ : m ≫ ha.rep.snd a = pullback.snd h h := by simp [m]
  have : Etale (T.map (ha.rep.snd a)) := ha.property_snd a
  have hdm : d ≫ m ≫ ha.rep.snd a = 𝟙 U := by rw [hm₂]; simp [d]
  have : Etale (T.map (d ≫ m) ≫ T.map (ha.rep.snd a)) := by
    rw [← T.map_comp, Category.assoc, hdm, T.map_id]; infer_instance
  have : Etale (T.map (d ≫ m)) := Etale.of_comp _ (T.map (ha.rep.snd a))
  have : IsSplitMono (T.map (d ≫ m)) :=
    .mk' ⟨T.map (ha.rep.snd a), by rw [← T.map_comp, Category.assoc, hdm, T.map_id]⟩
  have : _root_.AlgebraicGeometry.IsOpenImmersion (T.map d ≫ T.map m) := by
    rw [← T.map_comp]; exact _root_.AlgebraicGeometry.IsOpenImmersion.of_flat_of_mono _
  have sq := (IsPullback.of_hasPullback h h).map T
  have : Mono (T.map m) := ⟨fun u v huv ↦ sq.hom_ext
    (by rw [← hm₁, T.map_comp, reassoc_of% huv]) (by rw [← hm₂, T.map_comp, reassoc_of% huv])⟩
  have : _root_.AlgebraicGeometry.IsOpenImmersion (T.map d) :=
    MorphismProperty.of_postcomp (W' := .monomorphisms _)
      (W := @_root_.AlgebraicGeometry.IsOpenImmersion) _ (T.map m) this inferInstance
  have hd : T.map d ≫ sq.isoPullback.hom = pullback.diagonal (T.map h) := by
    refine pullback.hom_ext ?_ ?_ <;> simp [← T.map_comp, d]
  have : _root_.AlgebraicGeometry.IsOpenImmersion (pullback.diagonal (T.map h)) :=
    hd ▸ inferInstance
  infer_instance

/-- A monomorphism of algebraic spaces that is locally of finite type is unramified. -/
theorem isUnramified_of_isLocallyOfFiniteType_of_mono (f : X ⟶ Y)
    (hft : IsLocallyOfFiniteType B S hS f) (hf : Mono f) : IsUnramified B S hS f :=
  fun U V a b h ha hb comm ↦ (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
    ⟨hft U V a b h ha hb comm,
      holdsOnEveryEtaleChart_formallyUnramified_of_mono B S hS f U V a b h ha hb comm⟩

end AlgebraicGeometry.Space

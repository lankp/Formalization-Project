/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite

/-!
# Modules on the slice of the small étale site at a chart, along an étale morphism

Let `f : Y ⟶ X` be an étale morphism of algebraic spaces and `V` an étale chart of `Y`. The slice of
the small étale site of `Y` at `V` is that of `X` at the composite chart `f ∘ V` (Stacks 04M0), so
the modules on the two slices are the same.

## Main definitions

* `AlgebraicGeometry.Space.overPostcompModuleEquivalence`: the equivalence of the categories of
  modules on the two slices, given by restriction of sections.
* `AlgebraicGeometry.Space.overPostcompModuleEquivalenceObjIso`: it carries `M|_{f ∘ V}` to
  `(f^*M)|_V` for an `𝒪_X`-module `M`.

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory SheafOfModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
  (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C)

/-- For an étale morphism `f : Y ⟶ X` of algebraic spaces and an étale chart `V` of `Y`, the
equivalence of the modules on the slice of the small étale site of `X` at the composite chart with
those on the slice of the small étale site of `Y` at `V`, by restriction of sections
(Stacks 04M0). -/
def overPostcompModuleEquivalence :
    SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).over ((ringedSitePostcomp B S hS f hf).obj V)) ≌
      SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O).over V) :=
  let E : Over V ≌ Over ((ringedSitePostcomp B S hS f hf).obj V) :=
    SmallEtale.postcompOverEquivalence B S hS f hf V
  have : E.functor.IsContinuous ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V)
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over ((ringedSitePostcomp B S hS f hf).obj V)) :=
    SmallEtale.isContinuous_overPostcomp B S hS f hf V
  have : E.inverse.IsContinuous
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over ((ringedSitePostcomp B S hS f hf).obj V))
      ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V) :=
    SmallEtale.isContinuous_postcompOverInverse B S hS f hf V
  pushforwardPushforwardEquivalence.{u} E (𝟙 _) (𝟙 _) (by ext : 2; exact rfl)
    (by ext : 2; exact rfl)

/-- The equivalence `AlgebraicGeometry.Space.overPostcompModuleEquivalence` carries the restriction
of an `𝒪_X`-module `M` to the composite chart to the restriction of `f^*M` to `V`. -/
def overPostcompModuleEquivalenceObjIso (M : Modules.{u, u} B S hS X.1 X.2) :
    (overPostcompModuleEquivalence B S hS f hf V).functor.obj
        (M.over ((ringedSitePostcomp B S hS f hf).obj V)) ≅
      ((etaleModulePullback B S hS f hf).obj M).over V :=
  (fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext x; rfl))

/-- The inverse of `AlgebraicGeometry.Space.overPostcompModuleEquivalence` carries the structure
sheaf to the structure sheaf. -/
def overPostcompModuleEquivalenceInverseUnitIso :
    SheafOfModules.unit _ ≅
      (overPostcompModuleEquivalence B S hS f hf V).inverse.obj (SheafOfModules.unit _) :=
  (fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext; rfl))

end AlgebraicGeometry.Space

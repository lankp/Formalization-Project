/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Iterated base change of a scheme over a field

Base change of a scheme first along `k → k'` and then along `k' → K` is base change along the
composite `k → K`. Two base changes of one scheme are compared through a common refinement.

## Main definitions

* `AlgebraicGeometry.iteratedBaseChangeIso`: a twice iterated fibre product is the fibre product
  along the composite.
* `AlgebraicGeometry.iteratedBaseChangeComparison`: the morphism from the iterated base change along
  one factorization of a morphism to the base change along the second leg of another.

## Main results

* `AlgebraicGeometry.iteratedBaseChangeIso_fst` and
  `AlgebraicGeometry.iteratedBaseChangeComparison_fst`: both morphisms are compatible with the
  projections to the original scheme.
* `AlgebraicGeometry.exists_iteratedBaseChangeComparison_eq`: points of two base changes over the
  same point come from one point of the refinement if one of the legs is universally injective.
* `AlgebraicGeometry.universallyInjective_specMap_of_isPurelyInseparable`: the morphism of spectra
  of a purely inseparable field extension is universally injective.
* `AlgebraicGeometry.IsAffineOpen.SpecMap_ΓSpecIso_inv_appLE`: the structure morphism of the
  spectrum of the sections over an affine open of a scheme over `Spec R`.
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- For `χ ≫ φ = μ`, the base change of `f` along `φ` and then along `χ` is isomorphic to the base
change of `f` along `μ`. -/
noncomputable def iteratedBaseChangeIso {X Y Z W : Scheme.{u}}
    (f : X ⟶ Y) (φ : Z ⟶ Y) (χ : W ⟶ Z) (μ : W ⟶ Y)
    (h : χ ≫ φ = μ) :
    pullback (pullback.snd f φ) χ ≅ pullback f μ :=
  pullbackLeftPullbackSndIso f φ χ ≪≫ pullback.congrHom rfl h

/-- The isomorphism of iterated base change is compatible with the projections to the original
scheme. -/
@[reassoc]
lemma iteratedBaseChangeIso_fst {X Y Z W : Scheme.{u}}
    (f : X ⟶ Y) (φ : Z ⟶ Y) (χ : W ⟶ Z) (μ : W ⟶ Y)
    (h : χ ≫ φ = μ) :
    (iteratedBaseChangeIso f φ χ μ h).hom ≫ pullback.fst f μ =
      pullback.fst (pullback.snd f φ) χ ≫ pullback.fst f φ := by
  simp [iteratedBaseChangeIso]

/-- The isomorphism of iterated base change is compatible with the projections to the new base. -/
@[reassoc]
lemma iteratedBaseChangeIso_snd {X Y Z W : Scheme.{u}}
    (f : X ⟶ Y) (φ : Z ⟶ Y) (χ : W ⟶ Z) (μ : W ⟶ Y)
    (h : χ ≫ φ = μ) :
    (iteratedBaseChangeIso f φ χ μ h).hom ≫ pullback.snd f μ =
      pullback.snd (pullback.snd f φ) χ := by
  simp [iteratedBaseChangeIso]

/-- For two factorizations `χU ≫ φ = μ = χV ≫ ψ`, the morphism from the base change of `f` along
`φ` and then `χU` to the base change of `f` along `ψ`. -/
noncomputable def iteratedBaseChangeComparison {S T U V W : Scheme.{u}}
    (f : S ⟶ T) (φ : U ⟶ T) (ψ : V ⟶ T)
    (χU : W ⟶ U) (χV : W ⟶ V) (μ : W ⟶ T)
    (hU : χU ≫ φ = μ) (hV : χV ≫ ψ = μ) :
    pullback (pullback.snd f φ) χU ⟶ pullback f ψ :=
  (iteratedBaseChangeIso f φ χU μ hU).hom ≫
    (iteratedBaseChangeIso f ψ χV μ hV).inv ≫
      pullback.fst (pullback.snd f ψ) χV

section Comparison

variable {S T U V W : Scheme.{u}} (f : S ⟶ T) (φ : U ⟶ T) (ψ : V ⟶ T)
  (χU : W ⟶ U) (χV : W ⟶ V) (μ : W ⟶ T) (hU : χU ≫ φ = μ) (hV : χV ≫ ψ = μ)

/-- The comparison morphism is compatible with the projections to the original scheme. -/
lemma iteratedBaseChangeComparison_fst :
    iteratedBaseChangeComparison f φ ψ χU χV μ hU hV ≫ pullback.fst f ψ =
      pullback.fst (pullback.snd f φ) χU ≫ pullback.fst f φ := by
  rw [iteratedBaseChangeComparison, Category.assoc, Category.assoc,
    ← iteratedBaseChangeIso_fst f ψ χV μ hV, Iso.inv_hom_id_assoc, iteratedBaseChangeIso_fst]

/-- The comparison morphism is flat if `χV` is flat. -/
lemma flat_iteratedBaseChangeComparison [Flat χV] :
    Flat (iteratedBaseChangeComparison f φ ψ χU χV μ hU hV) := by
  dsimp only [iteratedBaseChangeComparison]
  infer_instance

/-- The comparison morphism is surjective if `χV` is surjective. -/
lemma surjective_iteratedBaseChangeComparison [Surjective χV] :
    Surjective (iteratedBaseChangeComparison f φ ψ χU χV μ hU hV) := by
  dsimp only [iteratedBaseChangeComparison]
  infer_instance

/-- Let `ψ` be universally injective and `χU` surjective. If points `y` and `y'` of the base changes
of `f` along `φ` and `ψ` lie over the same point, then some point of the iterated base change is
sent to `y` by the projection and to `y'` by the comparison morphism. -/
lemma exists_iteratedBaseChangeComparison_eq [UniversallyInjective ψ] [Surjective χU]
    (y : (pullback f φ : Scheme.{u})) (y' : (pullback f ψ : Scheme.{u}))
    (h : pullback.fst f φ y = pullback.fst f ψ y') :
    ∃ z, pullback.fst (pullback.snd f φ) χU z = y ∧
      iteratedBaseChangeComparison f φ ψ χU χV μ hU hV z = y' := by
  have : UniversallyInjective (pullback.fst f ψ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f ψ).flip ‹_›
  obtain ⟨z, rfl⟩ := (pullback.fst (pullback.snd f φ) χU).surjective y
  refine ⟨z, rfl, (pullback.fst f ψ).injective ?_⟩
  rw [← h, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, iteratedBaseChangeComparison_fst]

end Comparison

/-- For a tower of fields `k → K → L`, the morphism `Spec L ⟶ Spec k` is the composite of
`Spec L ⟶ Spec K` and `Spec K ⟶ Spec k`. -/
lemma specMap_algebraMap_comp (k K L : Type u) [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom) (IsScalarTower.algebraMap_eq k K L).symm

/-- The morphism of spectra induced by a purely inseparable field extension is universally
injective. -/
lemma universallyInjective_specMap_of_isPurelyInseparable
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K] :
    UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  apply ((tfae_universallyInjective
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))).out 2 1).mp
  intro L _ a b hab
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply IsPurelyInseparable.injective_comp_algebraMap k K L
  exact congrArg CommRingCat.Hom.hom
    (Spec.map_injective (by simpa only [← Spec.map_comp] using hab))

/-- Let `f : X ⟶ Spec R` be a morphism and `U` an affine open of `X`. The morphism
`Spec Γ(X, U) ⟶ Spec R` given by `R → Γ(X, U)` is the composite of `Spec Γ(X, U) ⟶ X` and `f`. -/
lemma IsAffineOpen.SpecMap_ΓSpecIso_inv_appLE {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) {U : X.Opens} (hU : IsAffineOpen U) :
    Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U (by simp)) = hU.fromSpec ≫ f := by
  rw [← SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU (by simp), Spec.map_comp,
    fromSpec_top, Scheme.isoSpec_Spec_inv]

end AlgebraicGeometry

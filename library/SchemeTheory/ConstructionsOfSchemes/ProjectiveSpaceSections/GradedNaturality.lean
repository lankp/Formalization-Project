/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/GradedNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.FromGlobalSections

/-!
# Naturality in the graded ring of the morphism to `Proj` defined by global sections

Let `φ : 𝒜 →+*ᵍ ℬ` be a homomorphism of graded rings and `f : B →+* Γ(X, ⊤)` a ring homomorphism
such that the image of the irrelevant ideal generates the unit ideal. The morphism `X ⟶ Proj ℬ`
defined by `f`, followed by `Proj ℬ ⟶ Proj 𝒜`, is the morphism defined by `f ∘ φ`.

## Main results

* `awayMap_comp_localizationMap`: the two homomorphisms from `Away 𝒜 t` to `Γ(X, ⊤)[1/f (φ t)]`,
  through `Away ℬ (φ t)` and through `A[1/t]`, are equal.
* `toBasicOpenOfGlobalSections_ι_comp_map`: the morphism `X_{f (φ t)} ⟶ D₊(φ t)` defined by `f`,
  followed by the morphism `Proj ℬ ⟶ Proj 𝒜`, is the morphism to `D₊(t)` defined by `f ∘ φ`.
* `fromOfGlobalSections_comp_map`: the morphism `X ⟶ Proj ℬ` defined by `f`, followed by `Proj.map
  φ`, is the morphism `X ⟶ Proj 𝒜` defined by `f ∘ φ`.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
-/

@[expose] public section

universe u

open CategoryTheory Graded Limits HomogeneousLocalization

namespace AlgebraicGeometry.Proj

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] {X : Scheme.{u}}

/-- Equal ring homomorphisms define equal morphisms to `Proj`. -/
theorem fromOfGlobalSections_congr {f f' : A →+* Γ(X, ⊤)} (h : f = f')
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (hf' : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f' = ⊤) :
    fromOfGlobalSections 𝒜 f hf = fromOfGlobalSections 𝒜 f' hf' := by
  subst h; rfl

/-- The two homomorphisms from `Away 𝒜 t` to `Γ(X, ⊤)[1/f (φ t)]`, through `Away ℬ (φ t)` and
through `A[1/t]`, are equal. -/
theorem awayMap_comp_localizationMap (φ : 𝒜 →+*ᵍ ℬ) (f : B →+* Γ(X, ⊤)) {t : A} {d : ℕ}
    (hd : t ∈ 𝒜 d) :
    ((IsLocalization.map (M := .powers (φ t)) (T := .powers (f (φ t)))
            (Localization.Away (f (φ t))) f
            (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
          (algebraMap (Away ℬ (φ t)) (Localization.Away (φ t)))).comp
        (HomogeneousLocalization.Away.map φ t) =
      (IsLocalization.map (M := .powers t) (T := .powers (f (φ t)))
            (Localization.Away (f (φ t))) (f.comp φ.toRingHom)
            (Submonoid.powers_le.mpr (Submonoid.mem_powers _))).comp
        (algebraMap (Away 𝒜 t) (Localization.Away t)) := by
  ext z
  obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hd z
  simp only [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk', map_pow,
    RingHom.comp_apply, GradedRingHom.coe_toRingHom]

/-- The inclusion of `D₊(t)` is the isomorphism with the spectrum of `Away 𝒜 t` followed by
`Proj.awayι`. -/
theorem basicOpenIsoSpec_hom_awayι {t : A} {d : ℕ} (hd : t ∈ 𝒜 d) (h0d : 0 < d) :
    (basicOpenIsoSpec 𝒜 t hd h0d).hom ≫ awayι 𝒜 t hd h0d = (basicOpen 𝒜 t).ι := by
  rw [← basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]

/-- The morphism `X_{f (φ t)} ⟶ Spec (Away ℬ (φ t))` defined by `f`, followed by the morphism to
`Spec (Away 𝒜 t)`, is the one defined by `f ∘ φ`. -/
theorem toBasicOpenOfGlobalSections_comp_basicOpenIsoSpec_hom (φ : 𝒜 →+*ᵍ ℬ)
    (f : B →+* Γ(X, ⊤)) {t : A} {d : ℕ} (h0d : 0 < d) (hd : t ∈ 𝒜 d) :
    (toBasicOpenOfGlobalSections ℬ f rfl h0d (map_mem φ hd) ≫
          (basicOpenIsoSpec ℬ (φ t) (map_mem φ hd) h0d).hom) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ t)) =
      toBasicOpenOfGlobalSections 𝒜 (f.comp φ.toRingHom) rfl h0d hd ≫
        (basicOpenIsoSpec 𝒜 t hd h0d).hom := by
  simp only [toBasicOpenOfGlobalSections, Scheme.isoOfEq_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [awayMap_comp_localizationMap φ f hd]
  simp

/-- The morphism `X_{f (φ t)} ⟶ D₊(φ t)` defined by `f`, followed by the morphism `Proj ℬ ⟶ Proj 𝒜`,
is the morphism to `D₊(t)` defined by `f ∘ φ`. -/
theorem toBasicOpenOfGlobalSections_ι_comp_map (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (f : B →+* Γ(X, ⊤)) {t : A} {d : ℕ} (h0d : 0 < d) (hd : t ∈ 𝒜 d) :
    toBasicOpenOfGlobalSections ℬ f rfl h0d (map_mem φ hd) ≫
        (basicOpen ℬ (φ t)).ι ≫ map φ hφ =
      toBasicOpenOfGlobalSections 𝒜 (f.comp φ.toRingHom) rfl h0d hd ≫ (basicOpen 𝒜 t).ι := by
  have e1 : (basicOpen ℬ (φ t)).ι ≫ map φ hφ =
      (basicOpenIsoSpec ℬ (φ t) (map_mem φ hd) h0d).hom ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ t)) ≫
          awayι 𝒜 t hd h0d := by
    rw [← awayι_comp_map φ hφ h0d t hd, ← basicOpenIsoSpec_inv_ι, Category.assoc,
      Iso.hom_inv_id_assoc]
  rw [e1, ← basicOpenIsoSpec_hom_awayι hd h0d]
  simp only [← Category.assoc]
  rw [toBasicOpenOfGlobalSections_comp_basicOpenIsoSpec_hom φ f h0d hd]

/-- The morphism `X ⟶ Proj ℬ` defined by `f`, followed by `Proj.map φ`, is the morphism `X ⟶ Proj 𝒜`
defined by `f ∘ φ`. -/
theorem fromOfGlobalSections_comp_map (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (f : B →+* Γ(X, ⊤))
    (hf : (HomogeneousIdeal.irrelevant ℬ).toIdeal.map f = ⊤)
    (hfφ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (f.comp φ.toRingHom) = ⊤) :
    fromOfGlobalSections ℬ f hf ≫ map φ hφ =
      fromOfGlobalSections 𝒜 (f.comp φ.toRingHom) hfφ := by
  refine (openCoverOfMapIrrelevantEqTop 𝒜 (f.comp φ.toRingHom) hfφ).hom_ext _ _ fun i ↦ ?_
  obtain ⟨d, t, h0d, hd⟩ := i
  have h1 : (X.basicOpen ((f.comp φ.toRingHom) t)).ι ≫ fromOfGlobalSections ℬ f hf =
      toBasicOpenOfGlobalSections ℬ f rfl h0d (map_mem φ hd) ≫ (basicOpen ℬ (φ t)).ι :=
    basicOpen_ι_comp_fromOfGlobalSections ℬ f hf h0d (map_mem φ hd)
  change (X.basicOpen ((f.comp φ.toRingHom) t)).ι ≫ fromOfGlobalSections ℬ f hf ≫ map φ hφ =
    (X.basicOpen ((f.comp φ.toRingHom) t)).ι ≫
      fromOfGlobalSections 𝒜 (f.comp φ.toRingHom) hfφ
  rw [basicOpen_ι_comp_fromOfGlobalSections 𝒜 (f.comp φ.toRingHom) hfφ h0d hd,
    ← Category.assoc, h1, Category.assoc,
    toBasicOpenOfGlobalSections_ι_comp_map φ hφ f h0d hd]

end AlgebraicGeometry.Proj

end

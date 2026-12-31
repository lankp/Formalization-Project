/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/Nested.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjMapComposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.MapDomain
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Open
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise

/-!
# The morphisms `U(ψ_U) ⟶ Proj Γ(U, A)` for nested affine opens

Let `ψ : A ⟶ B` be a homomorphism of graded algebras on `S` and `U ⊆ V` affine opens.  The
square

```
U(ψ_U) ───────────→ U(ψ_V)
  │                   │
  ↓                   ↓
Proj Γ(U, A) ─────→ Proj Γ(V, A)
```

commutes, since both composites are induced by the graded ring map `Γ(V, A) ⟶ Γ(U, B)`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjMap.chartDomainTrans`: the morphism `U(ψ_U) ⟶ U(ψ_V)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjMap.mapHom_comp_of_ι`: the morphism of `Proj` induced by a
  composite of graded ring maps.
* `DCAG.AlgebraicGeometry.RelativeProjMap.chartDomainTrans_comp_mapHom`: the square.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjMapDomain

namespace DCAG.AlgebraicGeometry.RelativeProjMap

universe u w w' w''

section Composition

variable {A B C : Type u} {σ : Type w} {τ : Type w'} {υ : Type w''}
  [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike υ C] [AddSubgroupClass υ C]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒞 : ℕ → υ) [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The isomorphism of `U(ψ ∘ φ)` with the inverse image of `U(φ)` in `U(ψ)` is compatible with the
inclusions. -/
theorem mapDomainCompIso_inv_ι (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒞) :
    ((mapDomain ℬ 𝒞 ψ).ι.isoImage (mapHom ℬ 𝒞 ψ ⁻¹ᵁ mapDomain 𝒜 ℬ φ) ≪≫
          (AlgebraicGeometry.Proj 𝒞).isoOfEq (mapDomain_comp 𝒜 ℬ 𝒞 φ ψ).symm).inv ≫
        (mapHom ℬ 𝒞 ψ ⁻¹ᵁ mapDomain 𝒜 ℬ φ).ι =
      (AlgebraicGeometry.Proj 𝒞).homOfLE (mapDomain_comp_le 𝒜 ℬ 𝒞 φ ψ) := by
  rw [← cancel_mono (mapDomain ℬ 𝒞 ψ).ι]
  simp only [Iso.trans_inv, Category.assoc, Scheme.Opens.isoImage_ι_inv_ι,
    Scheme.isoOfEq_inv_ι, Scheme.homOfLE_ι]

/-- Let `q : U(ψ ∘ φ) ⟶ U(φ)` be the restriction of `r_ψ`.  Then `r_{ψ ∘ φ}` is `q` followed by
`r_φ`. -/
theorem mapHom_comp_of_ι (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒞)
    (q : (mapDomain 𝒜 𝒞 (ψ.comp φ)).toScheme ⟶ (mapDomain 𝒜 ℬ φ).toScheme)
    (hq : q ≫ (mapDomain 𝒜 ℬ φ).ι =
      (AlgebraicGeometry.Proj 𝒞).homOfLE (mapDomain_comp_le 𝒜 ℬ 𝒞 φ ψ) ≫ mapHom ℬ 𝒞 ψ) :
    mapHom 𝒜 𝒞 (ψ.comp φ) = q ≫ mapHom 𝒜 ℬ φ := by
  have key := mapHom_comp 𝒜 ℬ 𝒞 φ ψ
  have hqe : q = ((mapDomain ℬ 𝒞 ψ).ι.isoImage (mapHom ℬ 𝒞 ψ ⁻¹ᵁ mapDomain 𝒜 ℬ φ) ≪≫
        (AlgebraicGeometry.Proj 𝒞).isoOfEq (mapDomain_comp 𝒜 ℬ 𝒞 φ ψ).symm).inv ≫
      (mapHom ℬ 𝒞 ψ ∣_ mapDomain 𝒜 ℬ φ) := by
    rw [← cancel_mono (mapDomain 𝒜 ℬ φ).ι, hq, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, mapDomainCompIso_inv_ι 𝒜 ℬ 𝒞 φ ψ]
  rw [hqe, Category.assoc, ← key, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- If `p : D ⟶ Proj 𝒜` is the morphism induced by `f`, for an open `D = U(f)`, it is also the one
induced by every `g = f`. -/
private theorem isoOfEq_comp_eq_mapHom_congr {f g : 𝒜 →+*ᵍ ℬ} (hfg : f = g)
    {D : (AlgebraicGeometry.Proj ℬ).Opens}
    (hf : mapDomain 𝒜 ℬ f = D) (hg : mapDomain 𝒜 ℬ g = D)
    (p : D.toScheme ⟶ AlgebraicGeometry.Proj 𝒜)
    (H : ((AlgebraicGeometry.Proj ℬ).isoOfEq hf).hom ≫ p = mapHom 𝒜 ℬ f) :
    ((AlgebraicGeometry.Proj ℬ).isoOfEq hg).hom ≫ p = mapHom 𝒜 ℬ g := by
  subst hfg
  exact H

end Composition

section Nested

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S} (ψ : SheafGradedAlgebraHom A B)
  (U V : S.Opens) (h : U ≤ V)

/-- The inverse image of `U(ψ_V)` under `Proj Γ(U, B) ⟶ Proj Γ(V, B)` is `U(ψ_U)`. -/
theorem projInclusionMap_preimage_mapDomain (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    projInclusionMap B U V h hU hV ⁻¹ᵁ
        mapDomain (A.grading V) (B.grading V) (ψ.sectionHom V) =
      mapDomain (A.grading U) (B.grading U) (ψ.sectionHom U) :=
  ψ.projInclusionMap_preimage_chartDomain U V h hU hV

/-- The graded ring map `Γ(V, A) ⟶ Γ(U, A) ⟶ Γ(U, B)` induces a morphism on `U(ψ_U)`. -/
theorem mapDomain_sectionHom_comp_res (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    mapDomain (A.grading V) (B.grading U) ((ψ.sectionHom U).comp (A.res h)) =
      mapDomain (A.grading U) (B.grading U) (ψ.sectionHom U) := by
  rw [mapDomain_comp (A.grading V) (A.grading U) (B.grading U) (A.res h) (ψ.sectionHom U),
    projInclusionDomain_eq_top A U V h hU hV, Scheme.Hom.preimage_top,
    Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]

/-- The graded ring map `Γ(V, A) ⟶ Γ(V, B) ⟶ Γ(U, B)` induces a morphism on `U(ψ_U)`. -/
theorem mapDomain_res_comp_sectionHom (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    mapDomain (A.grading V) (B.grading U) ((B.res h).comp (ψ.sectionHom V)) =
      mapDomain (A.grading U) (B.grading U) (ψ.sectionHom U) := by
  rw [ψ.res_comp_sectionHom h]
  exact mapDomain_sectionHom_comp_res ψ U V h hU hV

/-- The restriction `U(ψ_U) ⟶ U(ψ_V)` of the morphism `Proj Γ(U, B) ⟶ Proj Γ(V, B)`. -/
def chartDomainTrans (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    (mapDomain (A.grading U) (B.grading U) (ψ.sectionHom U)).toScheme ⟶
      (mapDomain (A.grading V) (B.grading V) (ψ.sectionHom V)).toScheme :=
  ((AlgebraicGeometry.Proj (B.grading U)).isoOfEq
      (projInclusionMap_preimage_mapDomain ψ U V h hU hV).symm).hom ≫
    (projInclusionMap B U V h hU hV ∣_
      mapDomain (A.grading V) (B.grading V) (ψ.sectionHom V))

/-- The morphism `U(ψ_U) ⟶ U(ψ_V)` is compatible with the inclusions into `Proj Γ(U, B)` and
`Proj Γ(V, B)`. -/
@[reassoc]
theorem chartDomainTrans_ι (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    chartDomainTrans ψ U V h hU hV ≫
        (mapDomain (A.grading V) (B.grading V) (ψ.sectionHom V)).ι =
      (mapDomain (A.grading U) (B.grading U) (ψ.sectionHom U)).ι ≫
        projInclusionMap B U V h hU hV := by
  rw [chartDomainTrans, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    Scheme.isoOfEq_hom_ι]

/-- The morphism induced by `Γ(V, A) ⟶ Γ(U, A) ⟶ Γ(U, B)` is `U(ψ_U) ⟶ Proj Γ(U, A) ⟶ Proj Γ(V, A)`.
-/
private theorem isoOfEq_comp_mapHom_comp_projInclusionMap
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ((AlgebraicGeometry.Proj (B.grading U)).isoOfEq
        (mapDomain_sectionHom_comp_res ψ U V h hU hV)).hom ≫
      (mapHom (A.grading U) (B.grading U) (ψ.sectionHom U) ≫
        projInclusionMap A U V h hU hV) =
      mapHom (A.grading V) (B.grading U) ((ψ.sectionHom U).comp (A.res h)) := by
  have hq : (((AlgebraicGeometry.Proj (B.grading U)).isoOfEq
          (mapDomain_sectionHom_comp_res ψ U V h hU hV)).hom ≫
        mapHom (A.grading U) (B.grading U) (ψ.sectionHom U) ≫
          projInclusionTopSection A U V h hU hV) ≫
        (mapDomain (A.grading V) (A.grading U) (A.res h)).ι =
      (AlgebraicGeometry.Proj (B.grading U)).homOfLE
          (mapDomain_comp_le (A.grading V) (A.grading U) (B.grading U)
            (A.res h) (ψ.sectionHom U)) ≫
        mapHom (A.grading U) (B.grading U) (ψ.sectionHom U) := by
    rw [Category.assoc, Category.assoc, projInclusionTopSection_ι, Category.comp_id]
    congr 1
  rw [mapHom_comp_of_ι (A.grading V) (A.grading U) (B.grading U) (A.res h) (ψ.sectionHom U) _ hq,
    Category.assoc, Category.assoc, ← projInclusionMap_eq_comp A U V h hU hV, projMapData_hom]

/-- The morphism induced by `Γ(V, A) ⟶ Γ(V, B) ⟶ Γ(U, B)` is `U(ψ_U) ⟶ U(ψ_V) ⟶ Proj Γ(V, A)`. -/
private theorem isoOfEq_comp_chartDomainTrans_comp_mapHom
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ((AlgebraicGeometry.Proj (B.grading U)).isoOfEq
        (mapDomain_res_comp_sectionHom ψ U V h hU hV)).hom ≫
      (chartDomainTrans ψ U V h hU hV ≫
        mapHom (A.grading V) (B.grading V) (ψ.sectionHom V)) =
      mapHom (A.grading V) (B.grading U) ((B.res h).comp (ψ.sectionHom V)) := by
  have hq : (((AlgebraicGeometry.Proj (B.grading U)).isoOfEq
          (mapDomain_res_comp_sectionHom ψ U V h hU hV)).hom ≫
        chartDomainTrans ψ U V h hU hV) ≫
        (mapDomain (A.grading V) (B.grading V) (ψ.sectionHom V)).ι =
      (AlgebraicGeometry.Proj (B.grading U)).homOfLE
          (mapDomain_comp_le (A.grading V) (B.grading V) (B.grading U)
            (ψ.sectionHom V) (B.res h)) ≫
        mapHom (B.grading V) (B.grading U) (B.res h) := by
    rw [Category.assoc, chartDomainTrans_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι,
      ← projInclusionMap_eq_comp B U V h hU hV, projMapData_hom, ← Category.assoc]
    congr 1
    rw [← cancel_mono (mapDomain (B.grading V) (B.grading U) (B.res h)).ι, Category.assoc,
      projInclusionTopSection_ι, Category.comp_id, Scheme.homOfLE_ι]
  rw [mapHom_comp_of_ι (A.grading V) (B.grading V) (B.grading U) (ψ.sectionHom V) (B.res h) _ hq,
    Category.assoc]

/-- For affine opens `U ⊆ V`, the composites `U(ψ_U) ⟶ U(ψ_V) ⟶ Proj Γ(V, A)` and
`U(ψ_U) ⟶ Proj Γ(U, A) ⟶ Proj Γ(V, A)` are equal. -/
@[reassoc]
theorem chartDomainTrans_comp_mapHom (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    chartDomainTrans ψ U V h hU hV ≫
        mapHom (A.grading V) (B.grading V) (ψ.sectionHom V) =
      mapHom (A.grading U) (B.grading U) (ψ.sectionHom U) ≫
        projInclusionMap A U V h hU hV := by
  have key := isoOfEq_comp_eq_mapHom_congr (A.grading V) (B.grading U)
    (ψ.res_comp_sectionHom h) (mapDomain_res_comp_sectionHom ψ U V h hU hV)
    (mapDomain_sectionHom_comp_res ψ U V h hU hV) _
    (isoOfEq_comp_chartDomainTrans_comp_mapHom ψ U V h hU hV)
  rw [← isoOfEq_comp_mapHom_comp_projInclusionMap ψ U V h hU hV] at key
  exact (cancel_epi _).mp key

end Nested

end DCAG.AlgebraicGeometry.RelativeProjMap

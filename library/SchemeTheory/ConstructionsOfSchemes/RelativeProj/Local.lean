/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ConstructionsOfSchemes.ProjMapData.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Basic

/-!
# The charts of the relative `Proj`

Let `𝒜` be a quasi-coherent graded algebra on `S`.  For an affine open `U` the chart of
`Proj_S(𝒜)` is `Proj Γ(U, 𝒜)`, with its morphism to `U`.  For `U ⊆ V` the restriction map induces a
morphism of charts over `S`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProj.zeroHom`: the map in degree zero of a graded ring map.
* `DCAG.AlgebraicGeometry.RelativeProj.mapHomOfTop`: the morphism `Proj ℬ ⟶ Proj 𝒜` induced by a
  graded ring map, if it is defined everywhere.
* `DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra.projOver`: the chart over `U`.
* `DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra.toOpen` and
  `DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra.toBase`: its morphisms to `U` and to `S`.
* `DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra.transition`: the morphism between the charts
  over `U ⊆ V`.
* `DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra.resMap`: the same for a basic open.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProj.mapHom_toSpecZero`: the morphism of `Proj` induced by a
  graded ring map is compatible with the morphisms to the spectra of the degree-zero parts.
* `DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra.transition_toBase` and
  `DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra.transition_toOpen`: the morphisms between
  charts are compatible with those to the base.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NP](https://stacks.math.columbia.edu/tag/01NP)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

namespace DCAG.AlgebraicGeometry.RelativeProj

universe u w w'

section GradeZero

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The projection to degree zero is the identity on elements of degree zero. -/
theorem projZeroRingHom'_coe_of_mem {a : A} (ha : a ∈ 𝒜 0) :
    (GradedRing.projZeroRingHom' 𝒜 a : A) = a := by
  rw [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply]
  exact DirectSum.decompose_of_mem_same 𝒜 ha

end GradeZero

section Zero

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- The map in degree zero of a graded ring map. -/
def zeroHom (ψ : 𝒜 →+*ᵍ ℬ) : 𝒜 0 →+* ℬ 0 :=
  (GradedRing.projZeroRingHom' ℬ).comp (ψ.toRingHom.comp (algebraMap (𝒜 0) A))

/-- The map `zeroHom 𝒜 ℬ ψ` is `ψ` on elements of degree zero. -/
@[simp]
theorem coe_zeroHom_apply (ψ : 𝒜 →+*ᵍ ℬ) (a : 𝒜 0) : (zeroHom 𝒜 ℬ ψ a : B) = ψ a :=
  projZeroRingHom'_coe_of_mem ℬ (ψ.map_mem a.2)

/-- The maps `𝒜 0 → 𝒜_{(f)} → ℬ_{(ψ f)}` and `𝒜 0 → ℬ 0 → ℬ_{(ψ f)}` are equal. -/
theorem awayMap_comp_fromZeroRingHom (ψ : 𝒜 →+*ᵍ ℬ) (f : A) :
    (Away.map ψ f).comp (fromZeroRingHom 𝒜 (Submonoid.powers f)) =
      (fromZeroRingHom ℬ (Submonoid.powers (ψ f))).comp (zeroHom 𝒜 ℬ ψ) := by
  ext a
  change (Away.map ψ f (HomogeneousLocalization.mk ⟨0, a, 1, Submonoid.one_mem _⟩)).val =
    (HomogeneousLocalization.mk
      (⟨0, zeroHom 𝒜 ℬ ψ a, 1, Submonoid.one_mem _⟩ :
        HomogeneousLocalization.NumDenSameDeg ℬ (Submonoid.powers (ψ f)))).val
  rw [Away.map, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk]
  congr 1
  · exact (coe_zeroHom_apply 𝒜 ℬ ψ a).symm
  · exact Subtype.ext (map_one ψ)

/-- The morphism `D₊(ψ f) ⟶ Proj 𝒜` is compatible with the morphisms to the spectra of the
degree-zero parts. -/
theorem mapAwayHom_toSpecZero (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) {f : A}
    (hf : f ∈ 𝒜 d) :
    mapAwayHom 𝒜 ℬ ψ hd hf ≫ Proj.toSpecZero 𝒜 =
      (Proj.basicOpen ℬ (ψ f)).ι ≫ Proj.toSpecZero ℬ ≫
        Spec.map (CommRingCat.ofHom (zeroHom 𝒜 ℬ ψ)) := by
  rw [mapAwayHom, ← ProjTwistChain.basicOpenToSpec_comp_awayι ℬ hd (mem_of_mem 𝒜 ℬ ψ hf)]
  simp only [Category.assoc, Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, awayMap_comp_fromZeroRingHom]

/-- The morphism of `Proj` induced by a graded ring map is compatible with the morphisms to the
spectra of the degree-zero parts. -/
@[ega "II 2.8.5" "Case A' = S'_0"]
theorem mapHom_toSpecZero (ψ : 𝒜 →+*ᵍ ℬ) :
    mapHom 𝒜 ℬ ψ ≫ Proj.toSpecZero 𝒜 =
      (mapDomain 𝒜 ℬ ψ).ι ≫ Proj.toSpecZero ℬ ≫
        Spec.map (CommRingCat.ofHom (zeroHom 𝒜 ℬ ψ)) := by
  refine mapDomain_hom_ext 𝒜 ℬ ψ _ _ fun d hd f hf ↦ ?_
  rw [← Category.assoc, homOfLE_mapHom 𝒜 ℬ ψ hd hf, ← Category.assoc, Scheme.homOfLE_ι,
    mapAwayHom_toSpecZero 𝒜 ℬ ψ hd hf]

/-- The morphism `Proj ℬ ⟶ Proj 𝒜` induced by a graded ring map that defines it everywhere. -/
def mapHomOfTop (ψ : 𝒜 →+*ᵍ ℬ) (hdom : mapDomain 𝒜 ℬ ψ = ⊤) :
    AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜 :=
  (Scheme.topIso _).inv ≫ ((AlgebraicGeometry.Proj ℬ).isoOfEq hdom.symm).hom ≫ mapHom 𝒜 ℬ ψ

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The isomorphism `Proj ℬ ≅ U(ψ)` followed by the inclusion of `U(ψ)` is the identity. -/
theorem topIso_inv_isoOfEq_hom_ι (ψ : 𝒜 →+*ᵍ ℬ) (hdom : mapDomain 𝒜 ℬ ψ = ⊤) :
    (Scheme.topIso _).inv ≫ ((AlgebraicGeometry.Proj ℬ).isoOfEq hdom.symm).hom ≫
      (mapDomain 𝒜 ℬ ψ).ι = 𝟙 (AlgebraicGeometry.Proj ℬ) := by
  rw [Scheme.isoOfEq_hom_ι]
  simp

/-- On `D₊(ψ f)`, the morphism `mapHomOfTop` is the morphism given by `𝒜_{(f)} → ℬ_{(ψ f)}`. -/
@[reassoc]
theorem ι_mapHomOfTop (ψ : 𝒜 →+*ᵍ ℬ) (hdom : mapDomain 𝒜 ℬ ψ = ⊤) {d : ℕ} (hd : 0 < d)
    {f : A} (hf : f ∈ 𝒜 d) :
    (Proj.basicOpen ℬ (ψ f)).ι ≫ mapHomOfTop 𝒜 ℬ ψ hdom = mapAwayHom 𝒜 ℬ ψ hd hf := by
  have h1 : (Proj.basicOpen ℬ (ψ f)).ι ≫ (Scheme.topIso _).inv ≫
      ((AlgebraicGeometry.Proj ℬ).isoOfEq hdom.symm).hom =
      (AlgebraicGeometry.Proj ℬ).homOfLE (basicOpen_le_mapDomain 𝒜 ℬ ψ hd hf) := by
    rw [← cancel_mono (Scheme.Opens.ι _), Scheme.homOfLE_ι, Category.assoc, Category.assoc,
      topIso_inv_isoOfEq_hom_ι 𝒜 ℬ ψ hdom, Category.comp_id]
  rw [mapHomOfTop, reassoc_of% h1, homOfLE_mapHom 𝒜 ℬ ψ hd hf]

/-- The morphism `mapHomOfTop` is compatible with the morphisms to the spectra of the degree-zero
parts. -/
@[reassoc]
theorem mapHomOfTop_toSpecZero (ψ : 𝒜 →+*ᵍ ℬ) (hdom : mapDomain 𝒜 ℬ ψ = ⊤) :
    mapHomOfTop 𝒜 ℬ ψ hdom ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (zeroHom 𝒜 ℬ ψ)) := by
  rw [mapHomOfTop, Category.assoc, Category.assoc, mapHom_toSpecZero 𝒜 ℬ ψ,
    ← Category.assoc _ _ (Proj.toSpecZero ℬ ≫ _), ← Category.assoc, ← Category.assoc,
    topIso_inv_isoOfEq_hom_ι 𝒜 ℬ ψ hdom, Category.id_comp]

end Zero

section Id

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The morphism on `D₊(f)` given by the identity of `𝒜` is the inclusion. -/
theorem mapAwayHom_id {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) :
    mapAwayHom 𝒜 𝒜 (GradedRingHom.id 𝒜) hd hf = (Proj.basicOpen 𝒜 f).ι := by
  rw [mapAwayHom]
  simp only [Away.map_id]
  change Proj.basicOpenToSpec 𝒜 f ≫ Spec.map (CommRingCat.ofHom (RingHom.id (Away 𝒜 f))) ≫
    Proj.awayι 𝒜 f hf hd = (Proj.basicOpen 𝒜 f).ι
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  exact ProjTwistChain.basicOpenToSpec_comp_awayι 𝒜 hd hf

end Id

namespace GradedAlgebra

variable {S : Scheme.{u}} (𝒜 : GradedAlgebra S)

/-- The chart `Proj Γ(U, 𝒜)` of the relative `Proj` over an affine open `U`.  It is an `abbrev`, so
that the results on `Proj` apply. -/
@[ega "II 3.1.1" "partial"]
abbrev projOver (U : S.AffineZariskiSite) : Scheme.{u} :=
  AlgebraicGeometry.Proj (𝒜.grading U)

/-- The map from `Γ(S, U)` to the degree-zero part of `Γ(U, 𝒜)`. -/
def strZero (U : S.AffineZariskiSite) :
    Γ(S, U.toOpens) ⟶ CommRingCat.of (𝒜.grading U 0) :=
  CommRingCat.ofHom ((GradedRing.projZeroRingHom' (𝒜.grading U)).comp (𝒜.str U).hom)

/-- The map `strZero U` is `𝒜.str U`. -/
@[simp]
theorem coe_strZero_apply (U : S.AffineZariskiSite) (r : Γ(S, U.toOpens)) :
    (𝒜.strZero U r : 𝒜.ring U) = 𝒜.str U r :=
  projZeroRingHom'_coe_of_mem (𝒜.grading U) (𝒜.str_mem U r)

/-- The morphism `Proj Γ(U, 𝒜) ⟶ U`. -/
def toOpen (U : S.AffineZariskiSite) : 𝒜.projOver U ⟶ U.toOpens.toScheme :=
  Proj.toSpecZero (𝒜.grading U) ≫ Spec.map (𝒜.strZero U) ≫ U.2.isoSpec.inv

/-- The morphism `Proj Γ(U, 𝒜) ⟶ S`. -/
def toBase (U : S.AffineZariskiSite) : 𝒜.projOver U ⟶ S :=
  Proj.toSpecZero (𝒜.grading U) ≫ Spec.map (𝒜.strZero U) ≫ U.2.fromSpec

/-- The morphism `Proj Γ(U, 𝒜) ⟶ U` followed by the inclusion of `U` is the morphism to `S`. -/
@[reassoc (attr := simp)]
theorem toOpen_ι (U : S.AffineZariskiSite) :
    𝒜.toOpen U ≫ U.toOpens.ι = 𝒜.toBase U := by
  rw [toOpen, toBase]
  simp only [Category.assoc, IsAffineOpen.isoSpec_inv_ι]

/-- The morphism `Proj Γ(U, 𝒜) ⟶ Proj Γ(V, 𝒜)` for affine opens `U ⊆ V`, if the restriction map
defines it everywhere. -/
def transition {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens)
    (hdom : mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤) :
    𝒜.projOver U ⟶ 𝒜.projOver V :=
  mapHomOfTop (𝒜.grading V) (𝒜.grading U) (𝒜.res h) hdom

/-- The morphism `Proj Γ(D(f), 𝒜) ⟶ Proj Γ(U, 𝒜)` for a basic open `D(f) ⊆ U`. -/
@[ega "II 3.1.1" "special case"]
def resMap (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens)) :
    𝒜.projOver (U.basicOpen f) ⟶ 𝒜.projOver U :=
  𝒜.transition (U := U.basicOpen f) (V := U) (S.basicOpen_le f) (𝒜.mapDomain_res_eq_top U f)

/-- The morphism of charts for `U ⊆ U` is the identity. -/
theorem transition_id (U : S.AffineZariskiSite)
    (hdom : mapDomain (𝒜.grading U) (𝒜.grading U) (𝒜.res (le_refl U.toOpens)) = ⊤) :
    𝒜.transition (le_refl U.toOpens) hdom = 𝟙 (𝒜.projOver U) := by
  have hmap : mapHom (𝒜.grading U) (𝒜.grading U) (𝒜.res (le_refl U.toOpens)) =
      (mapDomain (𝒜.grading U) (𝒜.grading U) (𝒜.res (le_refl U.toOpens))).ι := by
    refine mapDomain_hom_ext _ _ _ _ _ fun d hd f hf ↦ ?_
    rw [homOfLE_mapHom _ _ _ hd hf, Scheme.homOfLE_ι, 𝒜.res_id U]
    exact mapAwayHom_id (𝒜.grading U) hd hf
  rw [transition, mapHomOfTop, hmap, topIso_inv_isoOfEq_hom_ι _ _ _ hdom]

/-- The maps `strZero` are compatible with restriction. -/
theorem presheaf_map_comp_strZero {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens) :
    S.presheaf.map (homOfLE h).op ≫ 𝒜.strZero U =
      𝒜.strZero V ≫ CommRingCat.ofHom
        (zeroHom (𝒜.grading V) (𝒜.grading U) (𝒜.res h)) := by
  ext r
  calc ((𝒜.strZero U ((S.presheaf.map (homOfLE h).op) r) : 𝒜.grading U 0) : 𝒜.ring U)
      = 𝒜.str U ((S.presheaf.map (homOfLE h).op) r) := 𝒜.coe_strZero_apply U _
    _ = 𝒜.res h (𝒜.str V r) := (𝒜.res_str h r).symm
    _ = ((zeroHom (𝒜.grading V) (𝒜.grading U) (𝒜.res h) (𝒜.strZero V r) :
          𝒜.grading U 0) : 𝒜.ring U) := by
        rw [coe_zeroHom_apply, 𝒜.coe_strZero_apply V r]

/-- The morphisms of charts are compatible with the morphisms to `S`. -/
@[reassoc (attr := simp)]
theorem transition_toBase {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens)
    (hdom : mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤) :
    𝒜.transition h hdom ≫ 𝒜.toBase V = 𝒜.toBase U := by
  rw [transition, toBase, toBase, mapHomOfTop_toSpecZero_assoc]
  simp only [← Spec.map_comp_assoc]
  rw [← presheaf_map_comp_strZero 𝒜 h, Spec.map_comp_assoc,
    V.2.map_fromSpec U.2 (homOfLE h).op]

/-- The morphism of charts for `U ⊆ V` is compatible with the inclusion of `U` in `V`. -/
theorem transition_toOpen {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens)
    (hdom : mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤) :
    𝒜.transition h hdom ≫ 𝒜.toOpen V = 𝒜.toOpen U ≫ S.homOfLE h := by
  rw [← cancel_mono V.toOpens.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
    toOpen_ι, toOpen_ι, transition_toBase]

/-- The morphism of charts for a basic open is compatible with the morphisms to `S`. -/
@[reassoc (attr := simp)]
theorem resMap_toBase (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens)) :
    𝒜.resMap U f ≫ 𝒜.toBase U = 𝒜.toBase (U.basicOpen f) :=
  𝒜.transition_toBase (U := U.basicOpen f) (V := U) (S.basicOpen_le f) _

end GradedAlgebra

end DCAG.AlgebraicGeometry.RelativeProj

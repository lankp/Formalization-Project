/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjMapTwistDegreeSection/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal
public import SchemeTheory.ConstructionsOfSchemes.Limits.ProjGradedSurjection01N0
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionDegreeSection.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Local
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective

/-!
# The pullback of the twisting sheaves along a morphism of `Proj`

Let `ψ : 𝒮 → ℬ` be a homomorphism of graded rings that induces a morphism
`Proj ψ : Proj ℬ ⟶ Proj 𝒮`. If the maps of the twists over its domain are isomorphisms, for instance
if `ψ` is surjective and `𝒮` is generated in degree one, then `(Proj ψ)^* 𝒪(n) ≅ 𝒪(n)`. This file
constructs the isomorphism and computes it on the global section of `𝒪(n)` given by an element `a`
of degree `n`: the pullback of this section goes to the section given by `ψ a`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjMapTwistDegreeSection.baseChange`: the isomorphism of `Proj ℬ` with
  the domain of `ψ`, if this is all of `Proj ℬ`.
* `DCAG.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistCompositeIso`: the isomorphism
  `(Proj ψ)^* 𝒪(n) ≅ 𝒪(n)`.
* `DCAG.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso`: the same for `ψ` surjective
  and `𝒮` generated in degree one.

## Main results

* `DCAG.AlgebraicGeometry.ProjMapTwistDegreeSection.composite_degreeSection`: the value on the
  section given by a homogeneous element.

## References

* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.ProjTwistTheta
open DCAG.AlgebraicGeometry.PullbackUnit

namespace DCAG.AlgebraicGeometry.ProjMapTwistDegreeSection

universe u

variable {S B σ τ : Type u}
  [CommRing S] [CommRing B] [SetLike σ S] [AddSubgroupClass σ S]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒮 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒮] [GradedRing ℬ]

/-- The isomorphism of `Proj ℬ` with the domain of the morphism induced by `ψ`, if this domain is
all of `Proj ℬ`. -/
@[irreducible] def baseChange (ψ : 𝒮 →+*ᵍ ℬ) (hdom : mapDomain 𝒮 ℬ ψ = ⊤) :
    AlgebraicGeometry.Proj ℬ ⟶ (mapDomain 𝒮 ℬ ψ).toScheme :=
  (Scheme.topIso _).inv ≫ ((AlgebraicGeometry.Proj ℬ).isoOfEq hdom.symm).hom

/-- The morphism `baseChange` followed by the morphism induced by `ψ` on its domain is `Proj ψ`. -/
theorem baseChange_comp_mapHom (ψ : 𝒮 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒮).map ψ)
    (hdom : mapDomain 𝒮 ℬ ψ = ⊤) :
    baseChange 𝒮 ℬ ψ hdom ≫ mapHom 𝒮 ℬ ψ = AlgebraicGeometry.Proj.map ψ hψ := by
  rw [← DCAG.AlgebraicGeometry.RelativeProj.mapHomOfTop_eq_map 𝒮 ℬ ψ hψ hdom,
    DCAG.AlgebraicGeometry.RelativeProj.mapHomOfTop, baseChange, Category.assoc]

omit [AddSubgroupClass σ S] [GradedRing 𝒮] in
/-- The morphism `baseChange` is a section of the inclusion of the domain of `ψ`. -/
theorem baseChange_comp_ι (ψ : 𝒮 →+*ᵍ ℬ) (hdom : mapDomain 𝒮 ℬ ψ = ⊤) :
    baseChange 𝒮 ℬ ψ hdom ≫ (mapDomain 𝒮 ℬ ψ).ι = 𝟙 (AlgebraicGeometry.Proj ℬ) := by
  rw [baseChange, Category.assoc]
  exact DCAG.AlgebraicGeometry.RelativeProj.topIso_inv_isoOfEq_hom_ι 𝒮 ℬ ψ hdom

variable {𝒮 ℬ}

/-- The isomorphism `(Proj ψ)^* 𝒪(n) ≅ 𝒪(n)`, for `ψ` defined everywhere such that `twistMap` is an
isomorphism in degree `n`. -/
def pullbackTwistCompositeIso (ψ : 𝒮 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒮).map ψ)
    (hdom : mapDomain 𝒮 ℬ ψ = ⊤) (n : ℤ) (htw : IsIso (twistMap 𝒮 ℬ ψ n)) :
    (Scheme.Modules.pullback (AlgebraicGeometry.Proj.map ψ hψ)).obj (twistingSheaf 𝒮 n) ≅
      twistingSheaf ℬ n :=
  have := htw
  ((Scheme.Modules.pullbackCongr (baseChange_comp_mapHom 𝒮 ℬ ψ hψ hdom)).symm.app
        (twistingSheaf 𝒮 n) ≪≫
      ((Scheme.Modules.pullbackComp (baseChange 𝒮 ℬ ψ hdom) (mapHom 𝒮 ℬ ψ)).app
          (twistingSheaf 𝒮 n)).symm ≪≫
      (Scheme.Modules.pullback (baseChange 𝒮 ℬ ψ hdom)).mapIso (asIso (twistMap 𝒮 ℬ ψ n))) ≪≫
    ((Scheme.Modules.pullbackComp (baseChange 𝒮 ℬ ψ hdom) (mapDomain 𝒮 ℬ ψ).ι).app
          (twistingSheaf ℬ n) ≪≫
      (Scheme.Modules.pullbackCongr (baseChange_comp_ι 𝒮 ℬ ψ hdom)).app (twistingSheaf ℬ n) ≪≫
      (Scheme.Modules.pullbackId (AlgebraicGeometry.Proj ℬ)).app (twistingSheaf ℬ n))

/-- The value of a composite of three morphisms of modules on a section, computed step by step. -/
private theorem comp_comp_app_of {W : Scheme.{u}} {M₀ M₁ M₂ M₃ : W.Modules} (a : M₀ ⟶ M₁)
    (b : M₁ ⟶ M₂) (c : M₂ ⟶ M₃) (V : W.Opens) {x : M₀.val.obj (op V)} {y : M₁.val.obj (op V)}
    {z : M₂.val.obj (op V)} {w : M₃.val.obj (op V)} (ha : a.val.app (op V) x = y)
    (hb : b.val.app (op V) y = z) (hc : c.val.app (op V) z = w) :
    (a ≫ b ≫ c).val.app (op V) x = w :=
  (DCAG.AlgebraicGeometry.PullbackUnit.comp_app_of _ _ V ha).trans
    ((DCAG.AlgebraicGeometry.PullbackUnit.comp_app_of _ _ V hb).trans hc)

/-- The first three factors of `pullbackTwistCompositeIso` on the pullback of the section given by
an element `a` of degree `n`: the value is the pullback of the section given by `ψ a`. -/
theorem head_degreeSection (ψ : 𝒮 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒮).map ψ)
    (hdom : mapDomain 𝒮 ℬ ψ = ⊤) (n : ℕ) (a : 𝒮 n) :
    (((Scheme.Modules.pullbackCongr (baseChange_comp_mapHom 𝒮 ℬ ψ hψ hdom)).inv.app
          (twistingSheaf 𝒮 (n : ℤ)) ≫
        (Scheme.Modules.pullbackComp (baseChange 𝒮 ℬ ψ hdom) (mapHom 𝒮 ℬ ψ)).inv.app
          (twistingSheaf 𝒮 (n : ℤ)) ≫
        (Scheme.Modules.pullback (baseChange 𝒮 ℬ ψ hdom)).map
          (twistMap 𝒮 ℬ ψ (n : ℤ))).val.app (op ⊤))
        (pullbackSection (AlgebraicGeometry.Proj.map ψ hψ)
          (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n a)) =
      pullbackSection (baseChange 𝒮 ℬ ψ hdom)
        ((Scheme.Modules.pullback (mapDomain 𝒮 ℬ ψ).ι).obj (twistingSheaf ℬ (n : ℤ)))
        (pullbackSection (mapDomain 𝒮 ℬ ψ).ι (twistingSheaf ℬ (n : ℤ))
          (degreeSection ℬ n ⟨ψ a, ψ.map_mem a.2⟩)) :=
  comp_comp_app_of _ _ _ ⊤
    (pullbackCongr_inv_pullbackSection (baseChange_comp_mapHom 𝒮 ℬ ψ hψ hdom)
      (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n a))
    (pullbackComp_inv_pullbackSection (baseChange 𝒮 ℬ ψ hdom) (mapHom 𝒮 ℬ ψ)
      (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n a))
    ((pullback_map_pullbackSection (baseChange 𝒮 ℬ ψ hdom) (twistMap 𝒮 ℬ ψ (n : ℤ)) _).trans
      (congrArg (pullbackSection (baseChange 𝒮 ℬ ψ hdom) _)
        (twistMap_degreeSection 𝒮 ℬ ψ n a)))

omit [AddSubgroupClass σ S] [GradedRing 𝒮] in
/-- The last three factors of `pullbackTwistCompositeIso` carry the iterated pullback of the section
given by an element `b` of degree `n` to this section. -/
theorem tail_degreeSection (ψ : 𝒮 →+*ᵍ ℬ) (hdom : mapDomain 𝒮 ℬ ψ = ⊤) (n : ℕ) (b : ℬ n) :
    (((Scheme.Modules.pullbackComp (baseChange 𝒮 ℬ ψ hdom) (mapDomain 𝒮 ℬ ψ).ι).hom.app
          (twistingSheaf ℬ (n : ℤ)) ≫
        (Scheme.Modules.pullbackCongr (baseChange_comp_ι 𝒮 ℬ ψ hdom)).hom.app
          (twistingSheaf ℬ (n : ℤ)) ≫
        (Scheme.Modules.pullbackId (AlgebraicGeometry.Proj ℬ)).hom.app
          (twistingSheaf ℬ (n : ℤ))).val.app (op ⊤))
        (pullbackSection (baseChange 𝒮 ℬ ψ hdom)
          ((Scheme.Modules.pullback (mapDomain 𝒮 ℬ ψ).ι).obj (twistingSheaf ℬ (n : ℤ)))
          (pullbackSection (mapDomain 𝒮 ℬ ψ).ι (twistingSheaf ℬ (n : ℤ)) (degreeSection ℬ n b))) =
      degreeSection ℬ n b :=
  comp_comp_app_of _ _ _ ⊤
    (pullbackComp_hom_pullbackSection (baseChange 𝒮 ℬ ψ hdom) (mapDomain 𝒮 ℬ ψ).ι
      (twistingSheaf ℬ (n : ℤ)) (degreeSection ℬ n b))
    (pullbackCongr_hom_pullbackSection (baseChange_comp_ι 𝒮 ℬ ψ hdom)
      (twistingSheaf ℬ (n : ℤ)) (degreeSection ℬ n b))
    (pullbackId_hom_pullbackSection (AlgebraicGeometry.Proj ℬ) (twistingSheaf ℬ (n : ℤ))
      (degreeSection ℬ n b))

/-- The composite of the six factors of `pullbackTwistCompositeIso` carries the pullback of the
section given by an element `a` of degree `n` to the section given by `ψ a`. -/
theorem composite_degreeSection (ψ : 𝒮 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒮).map ψ)
    (hdom : mapDomain 𝒮 ℬ ψ = ⊤) (n : ℕ) (a : 𝒮 n) :
    ((((Scheme.Modules.pullbackCongr (baseChange_comp_mapHom 𝒮 ℬ ψ hψ hdom)).inv.app
            (twistingSheaf 𝒮 (n : ℤ)) ≫
          (Scheme.Modules.pullbackComp (baseChange 𝒮 ℬ ψ hdom) (mapHom 𝒮 ℬ ψ)).inv.app
            (twistingSheaf 𝒮 (n : ℤ)) ≫
          (Scheme.Modules.pullback (baseChange 𝒮 ℬ ψ hdom)).map
            (twistMap 𝒮 ℬ ψ (n : ℤ))) ≫
        ((Scheme.Modules.pullbackComp (baseChange 𝒮 ℬ ψ hdom) (mapDomain 𝒮 ℬ ψ).ι).hom.app
              (twistingSheaf ℬ (n : ℤ)) ≫
          (Scheme.Modules.pullbackCongr (baseChange_comp_ι 𝒮 ℬ ψ hdom)).hom.app
            (twistingSheaf ℬ (n : ℤ)) ≫
          (Scheme.Modules.pullbackId (AlgebraicGeometry.Proj ℬ)).hom.app
            (twistingSheaf ℬ (n : ℤ)))).val.app (op ⊤))
        (pullbackSection (AlgebraicGeometry.Proj.map ψ hψ)
          (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n a)) =
      degreeSection ℬ n ⟨ψ a, ψ.map_mem a.2⟩ :=
  (DCAG.AlgebraicGeometry.PullbackUnit.comp_app_of _ _ ⊤
    (head_degreeSection ψ hψ hdom n a)).trans
    (tail_degreeSection ψ hdom n ⟨ψ a, ψ.map_mem a.2⟩)

/-- The isomorphism `(Proj ψ)^* 𝒪(n) ≅ 𝒪(n)` for a surjective homomorphism `ψ : 𝒮 → ℬ` of graded
rings, with `𝒮` generated in degree one. -/
def pullbackTwistIso (ψ : 𝒮 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒮).map ψ)
    (hsurj : Function.Surjective (ψ : S → B))
    (hgen : Algebra.adjoin (𝒮 0) (𝒮 1 : Set S) = ⊤) (n : ℤ) :
    (Scheme.Modules.pullback (AlgebraicGeometry.Proj.map ψ hψ)).obj (twistingSheaf 𝒮 n) ≅
      twistingSheaf ℬ n :=
  have hev : ∀ᶠ d : ℕ in atTop, Function.Surjective (GradedRingHom.gradedAddHom ψ d) :=
    Eventually.of_forall fun d ↦ Proj.gradedAddHom_surjective_of_surjective ψ hsurj d
  have hdom : mapDomain 𝒮 ℬ ψ = ⊤ :=
    DCAG.AlgebraicGeometry.RelativeProjChain.mapDomain_eq_top_of_eventually_surjective 𝒮 ℬ ψ hev
  have htw : IsIso (twistMap 𝒮 ℬ ψ n) :=
    DCAG.AlgebraicGeometry.ProjTwistMono.isIso_projMapData_twistMap 𝒮 ℬ ψ hev hgen n
  pullbackTwistCompositeIso ψ hψ hdom n htw

end DCAG.AlgebraicGeometry.ProjMapTwistDegreeSection

end

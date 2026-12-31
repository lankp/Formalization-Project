/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierDivisorSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.GroupoidSchemes.Basic
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisor
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
import SchemeTheory.GroupoidSchemes.InvariantSubobject
import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# The sum of two closed subspaces of an algebraic space

The *sum* of two closed subspaces `D₁`, `D₂` of an algebraic space `X` is the closed subspace given
by the product `𝓘_{D₁} 𝓘_{D₂}` of their defining ideals. On a surjective étale scheme chart `U ⟶ X`
the product of the ideal sheaves of `Dᵢ ×_X U` gives a closed subscheme that is invariant under
`U ×_X U`, so it descends to `X`.

## Main definitions

* `AlgebraicGeometry.Space.chartKer`: the ideal sheaf of `D ×_X U` for a scheme chart `U`.
* `AlgebraicGeometry.Space.sumClosedSubspaces`: the sum `D₁ + D₂`.
* `AlgebraicGeometry.Space.definingIdealTensorMul`: the multiplication
  `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ⟶ 𝒪_X`.

## Main results

* `AlgebraicGeometry.Space.comap_chartKer`: the ideal sheaves on charts are compatible with change
  of chart.
* `AlgebraicGeometry.Space.definingIdealAt_sumClosedSubspaces_of_isAffine`: on an affine étale chart
  the defining ideal of the sum is the product of the defining ideals.

## References

* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- The closed subscheme given by the kernel of a closed immersion `f` is the subobject given by
`f`. -/
theorem Scheme.subobject_mk_ker_subschemeι {Z Y : Scheme.{u}} (f : Z ⟶ Y)
    [IsClosedImmersion f] :
    Subobject.mk f.ker.subschemeι = Subobject.mk f := by
  exact (Subobject.mk_eq_mk_of_comm f f.ker.subschemeι (asIso f.toImage) (by simp)).symm

/-- The ideal sheaf of a product of ideals of global functions is the product of their ideal
sheaves. -/
theorem Scheme.IdealSheafData.ofIdealTop_mul {X : Scheme.{u}} (I J : Ideal Γ(X, ⊤)) :
    ofIdealTop I * ofIdealTop J = ofIdealTop (I * J) := by
  ext U : 2
  simp [Ideal.map_mul]

/-- On an affine scheme, the functions that vanish on the closed subscheme given by an ideal of
global functions are the elements of that ideal. -/
theorem Scheme.IdealSheafData.ker_appTop_subschemeι_ofIdealTop {X : Scheme.{u}} [IsAffine X]
    (I : Ideal Γ(X, ⊤)) :
    RingHom.ker ((ofIdealTop I).subschemeι.appTop).hom = I :=
  (ker_subschemeι_app _ ⟨⊤, isAffineOpen_top X⟩).trans (by simp)

/-- On an affine scheme, an ideal of global functions is determined by its ideal sheaf. -/
theorem Scheme.IdealSheafData.ofIdealTop_injective {X : Scheme.{u}} [IsAffine X] :
    Function.Injective (ofIdealTop (X := X)) := fun I J h ↦ by
  rw [← ker_appTop_subschemeι_ofIdealTop I, h, ker_appTop_subschemeι_ofIdealTop]

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)

/-! ### The ideal sheaf of a closed subspace on a scheme chart -/

/-- The ideal sheaf of `D ×_X U` on a scheme chart `U` of `X`. -/
noncomputable def chartKer {U : BigFppfOver B S hS} (D : ClosedSubspaces B S hS X.1)
    (φ : yoneda.obj U ⟶ X.1) :
    ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData :=
  ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd φ)).ker

/-- The ideal sheaf `chartKer` is the kernel of `𝒪_U ⟶ 𝒪_{D ×_X U}`. -/
theorem chartKer_eq {U : BigFppfOver B S hS} (D : ClosedSubspaces B S hS X.1)
    (φ : yoneda.obj U ⟶ X.1) :
    chartKer B S hS X D φ = ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd φ)).ker :=
  rfl

/-- The base change of a closed subspace to a scheme chart is a closed immersion of schemes. -/
instance isClosedImmersion_rep_snd {U : BigFppfOver B S hS}
    (D : ClosedSubspaces B S hS X.1) (φ : yoneda.obj U ⟶ X.1) :
    _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd φ)) :=
  D.2.2.property_snd φ

/-- The closed subscheme given by `chartKer` is the base change of the closed subspace. -/
theorem subobject_mk_chartKer {U : BigFppfOver B S hS} (D : ClosedSubspaces B S hS X.1)
    (φ : yoneda.obj U ⟶ X.1) :
    Subobject.mk (chartKer B S hS X D φ).subschemeι =
      Subobject.mk ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd φ)) :=
  Scheme.subobject_mk_ker_subschemeι _

/-- The inverse image of `chartKer` along a morphism of charts is `chartKer`. -/
theorem comap_chartKer {U V : BigFppfOver B S hS} (D : ClosedSubspaces B S hS X.1)
    (φ : yoneda.obj U ⟶ X.1) (r : V ⟶ U) (ψ : yoneda.obj V ⟶ X.1)
    (hψ : yoneda.map r ≫ φ = ψ) :
    (chartKer B S hS X D φ).comap ((BigFppfOver.toScheme B S hS).map r) =
      chartKer B S hS X D ψ := by
  rw [← Scheme.IdealSheafData.subobject_mk_subschemeι_inj,
    ← Scheme.IdealSheafData.subobject_pullback_mk_subschemeι, subobject_mk_chartKer,
    subobject_mk_chartKer]
  exact pullback_obj_mk_snd B S hS φ D.2.2.rep r ψ hψ

/-! ### The sum formed on a chart -/

section Chart

variable {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X.1}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) φ)

include hs in
/-- The closed subscheme given by the product of two ideal sheaves `chartKer` is invariant under the
relation of the chart. -/
theorem isInvariantSubscheme_mul_chartKer (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    IsInvariantSubscheme B S hS hs
      (Subobject.mk (chartKer B S hS X D₁ φ * chartKer B S hS X D₂ φ).subschemeι) := by
  change (Subobject.pullback ((BigFppfOver.toScheme B S hS).map
      (atlasRelationTarget B S hS hs))).obj
        (Subobject.mk (chartKer B S hS X D₁ φ * chartKer B S hS X D₂ φ).subschemeι) =
      (Subobject.pullback ((BigFppfOver.toScheme B S hS).map
        (atlasRelationSource B S hS hs))).obj
        (Subobject.mk (chartKer B S hS X D₁ φ * chartKer B S hS X D₂ φ).subschemeι)
  rw [Scheme.IdealSheafData.subobject_pullback_mk_subschemeι,
    Scheme.IdealSheafData.subobject_pullback_mk_subschemeι,
    Scheme.IdealSheafData.subobject_mk_subschemeι_inj,
    DCAG.IdealSheaf.comap_mul, DCAG.IdealSheaf.comap_mul,
    comap_chartKer B S hS X D₁ φ _ _ rfl, comap_chartKer B S hS X D₂ φ _ _ rfl,
    comap_chartKer B S hS X D₁ φ _ _ (yoneda_map_atlasRelationSource_comp B S hS hs),
    comap_chartKer B S hS X D₂ φ _ _ (yoneda_map_atlasRelationSource_comp B S hS hs)]

include hs he in
/-- The sum of two closed subspaces, formed on a surjective étale scheme chart. -/
noncomputable def sumOfChart (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    ClosedSubspaces B S hS X.1 :=
  ⟨invariantSubspace B S hS φ
    (Subobject.mk (chartKer B S hS X D₁ φ * chartKer B S hS X D₂ φ).subschemeι),
    isClosedSubspace_invariantSubspace_subschemeι B S hS X hs he _
      (isInvariantSubscheme_mul_chartKer B S hS X hs D₁ D₂)⟩

include hs he in
/-- Over an étale chart `A` with a morphism to the chart on which the sum is formed, the defining
ideal of the sum consists of the functions that vanish on the closed subscheme given by
`chartKer D₁ * chartKer D₂`. -/
theorem definingIdealAt_sumOfChart (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (A : SmallEtale B S hS X.1)
    (m : A ⟶ (⟨CostructuredArrow.mk φ, he⟩ : SmallEtale B S hS X.1)) :
    definingIdealAt B S hS X (sumOfChart B S hS X hs he D₁ D₂) (op A) =
      RingHom.ker ((chartKer B S hS X D₁ A.1.hom *
        chartKer B S hS X D₂ A.1.hom).subschemeι.appTop).hom := by
  have hw : yoneda.map ((SmallEtale.toOver B S hS X.1).map m) ≫ φ = A.1.hom :=
    CostructuredArrow.w m.1
  rw [show sumOfChart B S hS X hs he D₁ D₂ =
      ⟨invariantSubspace B S hS φ
        (Subobject.mk (chartKer B S hS X D₁ φ * chartKer B S hS X D₂ φ).subschemeι),
        isClosedSubspace_invariantSubspace_subschemeι B S hS X hs he _
          (isInvariantSubscheme_mul_chartKer B S hS X hs D₁ D₂)⟩ from rfl,
    definingIdealAt_invariantSubspace_subschemeι B S hS X hs he _
      (isInvariantSubscheme_mul_chartKer B S hS X hs D₁ D₂) _ A m,
    DCAG.IdealSheaf.comap_mul, comap_chartKer B S hS X D₁ φ _ _ hw,
    comap_chartKer B S hS X D₂ φ _ _ hw]

end Chart

/-! ### The sum of two closed subspaces -/

/-- The scheme of a chosen surjective étale scheme chart of an algebraic space. -/
noncomputable def atlasObj : BigFppfOver B S hS := X.2.exists_atlas.choose

/-- The morphism of the chosen surjective étale scheme chart. -/
noncomputable def atlasHom : yoneda.obj (atlasObj B S hS X) ⟶ X.1 :=
  X.2.exists_atlas.choose_spec.choose

/-- The chosen chart is surjective. -/
theorem atlasHom_surjective :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (atlasHom B S hS X) :=
  X.2.exists_atlas.choose_spec.choose_spec.1

/-- The chosen chart is étale. -/
theorem atlasHom_etale :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (atlasHom B S hS X) :=
  X.2.exists_atlas.choose_spec.choose_spec.2

/-- The *sum* `D₁ + D₂` of two closed subspaces of an algebraic space: the closed subspace given by
the product `𝓘_{D₁} 𝓘_{D₂}` of their defining ideals. -/
@[stacks 083U "the sum of two effective Cartier divisors, for arbitrary closed subspaces"]
noncomputable def sumClosedSubspaces (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    ClosedSubspaces B S hS X.1 :=
  sumOfChart B S hS X (atlasHom_surjective B S hS X) (atlasHom_etale B S hS X) D₁ D₂

/-- Over an étale chart `A` with a morphism to the chosen chart, the defining ideal of `D₁ + D₂`
consists of the functions that vanish on the closed subscheme given by
`chartKer D₁ * chartKer D₂`. -/
@[stacks 083U "the ideal of the sum on an étale chart"]
theorem definingIdealAt_sumClosedSubspaces (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (A : SmallEtale B S hS X.1)
    (m : A ⟶ (⟨CostructuredArrow.mk (atlasHom B S hS X), atlasHom_etale B S hS X⟩ :
      SmallEtale B S hS X.1)) :
    definingIdealAt B S hS X (sumClosedSubspaces B S hS X D₁ D₂) (op A) =
      RingHom.ker ((chartKer B S hS X D₁ A.1.hom *
        chartKer B S hS X D₂ A.1.hom).subschemeι.appTop).hom :=
  definingIdealAt_sumOfChart B S hS X (atlasHom_surjective B S hS X)
    (atlasHom_etale B S hS X) D₁ D₂ A m

/-- On an affine étale chart with a morphism to the chosen chart, the defining ideal of the sum is
the product of the defining ideals. -/
@[stacks 083U "the ideal of the sum on an affine étale chart"]
theorem definingIdealAt_sumClosedSubspaces_of_isAffine (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (A : SmallEtale B S hS X.1)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj A.1.left)]
    (m : A ⟶ (⟨CostructuredArrow.mk (atlasHom B S hS X), atlasHom_etale B S hS X⟩ :
      SmallEtale B S hS X.1)) :
    definingIdealAt B S hS X (sumClosedSubspaces B S hS X D₁ D₂) (op A) =
      definingIdealAt B S hS X D₁ (op A) * definingIdealAt B S hS X D₂ (op A) := by
  have h : ∀ D : ClosedSubspaces B S hS X.1, chartKer B S hS X D A.1.hom =
      Scheme.IdealSheafData.ofIdealTop (definingIdealAt B S hS X D (op A)) :=
    fun D ↦ ker_rep_snd_eq_ofIdealTop_definingIdealAt B S hS X D A
  have h₃ : chartKer B S hS X D₁ A.1.hom * chartKer B S hS X D₂ A.1.hom =
      Scheme.IdealSheafData.ofIdealTop (definingIdealAt B S hS X D₁ (op A) *
        definingIdealAt B S hS X D₂ (op A)) := by
    rw [h D₁, h D₂]
    exact Scheme.IdealSheafData.ofIdealTop_mul _ _
  rw [definingIdealAt_sumClosedSubspaces B S hS X D₁ D₂ A m, h₃]
  exact Scheme.IdealSheafData.ker_appTop_subschemeι_ofIdealTop _

/-! ### The multiplication of two defining ideal sheaves -/

section Multiplication

open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules.TensorSheafification

/-- The multiplication `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ⟶ 𝒪_X` of the defining ideal sheaves of two closed
subspaces. -/
noncomputable def definingIdealTensorMul (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
          ((structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
          ((structureRingSheaf B S hS X).property)⟩
      ).obj ((idealSheafOfModules B S hS X D₁))).obj ((idealSheafOfModules B S hS X D₂))) ⟶
      SheafOfModules.unit (structureRingSheaf B S hS X) :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        (structureCommRings B S hS X) (forget₂ CommRingCat RingCat)
        (structureRingSheaf B S hS X).property⟩
    ).map (definingIdealSheaf B S hS X D₁).ι).app (idealSheafOfModules B S hS X D₂)) ≫
    (tensorProductLeftUnitor (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property (idealSheafOfModules B S hS X D₂)).hom ≫
    (definingIdealSheaf B S hS X D₂).ι

/-- The tensor product of the inclusion of `𝓘_{D₁}` with `𝓘_{D₂}` is the value on that inclusion of
the functor tensor product with `𝓘_{D₂}`. -/
theorem tensorRightFunctor_map_ι (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
          (structureCommRings B S hS X) (forget₂ CommRingCat RingCat)
          (structureRingSheaf B S hS X).property⟩
      ).flip.obj
        (idealSheafOfModules B S hS X D₂)).map (definingIdealSheaf B S hS X D₁).ι =
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          ⟨(structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
            (structureCommRings B S hS X) (forget₂ CommRingCat RingCat)
            (structureRingSheaf B S hS X).property⟩
        ).map (definingIdealSheaf B S hS X D₁).ι).app (idealSheafOfModules B S hS X D₂)) :=
  rfl

end Multiplication

end Space

end AlgebraicGeometry

end

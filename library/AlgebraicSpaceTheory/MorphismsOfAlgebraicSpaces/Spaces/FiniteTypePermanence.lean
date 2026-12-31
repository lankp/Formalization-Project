/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypePermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import Preliminaries.Categories.Pullback
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Descent.MorphismProperty.LocalFiniteness
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# Permanence of morphisms locally of finite type

An étale morphism of algebraic spaces is locally of finite type, and morphisms locally of finite
type are stable under composition.

## References

* [Stacks Project, Tag 03XG](https://stacks.math.columbia.edu/tag/03XG)
* [Stacks Project, Tag 06LT](https://stacks.math.columbia.edu/tag/06LT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An étale morphism of presheaves on the big fppf site is locally of finite type. -/
@[stacks 06LT]
theorem isLocallyOfFiniteType_of_isEtale' (f : F ⟶ G) (hf : IsEtale B S hS f) :
    IsLocallyOfFiniteType B S hS f := by
  intro U V a b h ha hb comm
  have : Etale ((BigFppfOver.toScheme B S hS).map h) :=
    etale_of_comp_etale_chart B S hS (hf U a ha) hb comm
  infer_instance

/-- Let `u : U ⟶ P` be a morphism from a scheme to an algebraic space. There are an étale chart `V`
of `P` and a surjective étale morphism `Z ⟶ U` such that `Z ⟶ P` factors through `V`. -/
private theorem exists_etale_chart_factorization {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) {U : BigFppfOver B S hS} (u : yoneda.obj U ⟶ P) :
    ∃ (V Z : BigFppfOver B S hS) (d : yoneda.obj V ⟶ P) (p : Z ⟶ V) (q : Z ⟶ U),
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf d ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map q) ∧
      Etale ((BigFppfOver.toScheme B S hS).map q) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map q) ∧
      yoneda.map p ≫ d = yoneda.map q ≫ u := by
  obtain ⟨V, d, hdS, hdE⟩ := hP.exists_atlas
  exact ⟨V, _, d, hdE.rep.fst' u, hdE.rep.snd u, hdE,
    presheaf_of_isPullback B S hS (hdE.rep.isPullback' u) hdE, hdE.property_snd u,
    hdS.2 _ _ _ (hdE.rep.isPullback' u), (hdE.rep.isPullback' u).w⟩

/-- A composite of morphisms locally of finite type is locally of finite type. The source is not
assumed to be an algebraic space. -/
@[stacks 03XG "locally of finite type"]
theorem isLocallyOfFiniteType_comp' (f : F ⟶ G) (g : G ⟶ H)
    (hG : IsAlgebraicSpace B S hS G) (hH : IsAlgebraicSpace B S hS H)
    (hf : IsLocallyOfFiniteType B S hS f) (hg : IsLocallyOfFiniteType B S hS g) :
    IsLocallyOfFiniteType B S hS (f ≫ g) := by
  intro U W a c h ha hc comm
  have := (isMultiplicative_presheaf_etale B S hS).toIsStableUnderComposition
  have hKalg : IsAlgebraicSpace B S hS (pullback g c) :=
    isAlgebraicSpace_pullback B S hS g c hG (isAlgebraicSpace_yoneda B S hS W) hH
  let u : yoneda.obj U ⟶ pullback g c :=
    pullback.lift (a ≫ f) (yoneda.map h) (by rw [Category.assoc, ← comm])
  obtain ⟨V, Z, d, p, q, hdE, hqE', hqE, hqS, hsq⟩ :=
    exists_etale_chart_factorization B S hS hKalg u
  have hdGE := MorphismProperty.IsStableUnderComposition.comp_mem _ _ hdE
    (presheaf_of_isPullback B S hS (IsPullback.of_hasPullback g c).flip hc)
  obtain ⟨β, hβ⟩ : ∃ β : V ⟶ W, yoneda.map β = d ≫ pullback.snd g c :=
    ⟨yoneda.preimage _, yoneda.map_preimage _⟩
  have hgβ : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map β) := by
    refine hg V W (d ≫ pullback.fst g c) c β hdGE hc ?_
    rw [hβ, Category.assoc, Category.assoc, ← pullback.condition]
  have hfp : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map p) := by
    refine hf Z V (yoneda.map q ≫ a) (d ≫ pullback.fst g c) p
      (MorphismProperty.IsStableUnderComposition.comp_mem _ _ hqE' ha) hdGE ?_
    rw [← Category.assoc, hsq, Category.assoc, pullback.lift_fst, Category.assoc]
  have hcomp : p ≫ β = q ≫ h := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, hβ, ← Category.assoc, hsq, Category.assoc,
      pullback.lift_snd]
  have hqh : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map q ≫
      (BigFppfOver.toScheme B S hS).map h) := by
    rw [← Functor.map_comp, ← hcomp, Functor.map_comp]
    infer_instance
  exact locallyOfFiniteType_of_comp_of_fppf
    ((BigFppfOver.toScheme B S hS).map q) ((BigFppfOver.toScheme B S hS).map h)

end AlgebraicGeometry.Space

end

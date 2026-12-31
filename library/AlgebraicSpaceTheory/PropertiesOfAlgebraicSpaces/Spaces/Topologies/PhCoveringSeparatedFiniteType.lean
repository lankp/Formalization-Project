/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/PhCoveringSeparatedFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Induction
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.ChowLemmaAffineBase
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion

/-!
# Proper covers by schemes of separated spaces of finite type over an affine scheme

## Main results

* `AlgebraicGeometry.Space.exists_isProper_isSurjective_yoneda_hom`: an algebraic space that is
  separated and of finite type over an affine scheme is the target of a proper surjective morphism
  from a scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every algebraic space over `S` with a morphism to an object `T` of the site comes from an
algebraic space over `T`. -/
private theorem exists_relocalizePresheaf_iso (T : Scheme.{u}) (hT : B.Contains T)
    (g : B.obj hT ⟶ B.obj hS) {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : IsAlgebraicSpace B S hS Q)
    (q : Q ⟶ yoneda.obj (Over.mk g : BigFppfOver B S hS)) :
    ∃ (P : AlgebraicSpaces B T hT) (e : (OverShriek.relocalizePresheafFunctor g).obj P.1 ≅ Q),
      e.hom ≫ q = OverShriek.relocalizeToYoneda g P.1 := by
  let U : BigFppfOver B S hS := Over.mk g
  let P₀ : ObjectProperty (Over (yoneda.obj U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)) :=
    fun Z ↦ IsAlgebraicSpace B S hS Z.left
  let R : SpacesOverSmallerBase B T S hT hS g := ⟨Over.mk q, hQ⟩
  let E := spacesOverSmallerBaseEquivalence B T S hT hS g
  let P : AlgebraicSpaces B T hT := E.inverse.obj R
  let c : ((spacesOverSmallerBaseFunctor B T S hT hS g).obj P).1 ≅
      (Over.mk q : Over (yoneda.obj U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)) :=
    (ObjectProperty.ι P₀).mapIso (E.counitIso.app R)
  let c' : ((spacesOverSmallerBaseFunctor B T S hT hS g).obj P).1.left ≅ Q :=
    (Over.forget (yoneda.obj U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)).mapIso c
  have hc : c'.hom ≫ q = ((spacesOverSmallerBaseFunctor B T S hT hS g).obj P).1.hom := Over.w c.hom
  let f : (OverShriek.relocalizePresheafFunctor g).obj P.1 ≅
      ((spacesOverSmallerBaseFunctor B T S hT hS g).obj P).1.left :=
    ((spacesOverSmallerBaseFunctorForgetIso B T S hT hS g).app P).symm
  exact ⟨P, f ≪≫ c', (Category.assoc f.hom c'.hom q).trans
    ((congrArg (f.hom ≫ ·) hc).trans (relocalizeToYoneda_eq B T S hT hS g P))⟩

/-- The case of `Spec A` of `exists_isProper_isSurjective_yoneda_hom`. -/
private theorem exists_isProper_isSurjective_yoneda_hom_of_spec (A : CommRingCat.{u})
    (hA : B.Contains (Spec A)) (g : B.obj hA ⟶ B.obj hS)
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : IsAlgebraicSpace B S hS Q)
    (q : Q ⟶ yoneda.obj (Over.mk g : BigFppfOver B S hS)) (hsep : IsSeparated B S hS q)
    (hft : IsFiniteType B S hS q) :
    ∃ (V : BigFppfOver B S hS) (ρ : yoneda.obj V ⟶ Q),
      IsProper B S hS ρ ∧ IsSurjective B S hS ρ := by
  obtain ⟨P, e, he⟩ := exists_relocalizePresheaf_iso B S hS (Spec A) hA g hQ q
  have : IsIso e.hom := e.isIso_hom
  have hsep' : IsSeparated B (Spec A) hA (toYonedaId B (Spec A) hA P.1) :=
    (isSeparated_relocalizeToYoneda_iff B (Spec A) S hA hS g P.1 P.2).mp
      (he ▸ (isSeparated_isIso_comp_iff B S hS e.hom q).mpr hsep)
  have hft' : IsFiniteType B (Spec A) hA (toYonedaId B (Spec A) hA P.1) :=
    (isFiniteType_relocalizeToYoneda_iff B (Spec A) S hA hS g P.1).mp
      (he ▸ (isFiniteType_isIso_comp_iff B S hS e.hom q).mpr hft)
  obtain ⟨V, p, hproper, hsurj, -⟩ :=
    hasChowSchemeCover_of_isSeparated_isFiniteType B A hA P.1 P.2
      (toYonedaId B (Spec A) hA P.1) hsep' hft'
  let y := relocalizedYonedaIso B (B.obj hA) (B.obj hS) g V
  refine ⟨(Over.map g).obj V,
    y.inv ≫ (OverShriek.relocalizePresheafFunctor g).map p ≫ e.hom, ?_, ?_⟩
  · exact (isProper_isIso_comp_iff B S hS y.inv _).mpr <|
      (isProper_comp_isIso_iff B S hS _ e.hom).mpr <|
        (isProper_relocalize_iff B (Spec A) hA S hS g
          (isAlgebraicSpace_yoneda B (Spec A) hA V) P.2 p).mpr hproper
  · exact isSurjective_comp B S hS (isSurjective_of_isIso B S hS y.inv)
      (isSurjective_comp B S hS (isSurjective_relocalize B (Spec A) hA S hS g p hsurj)
        (isSurjective_of_isIso B S hS e.hom))

/-- An algebraic space over `S` that is separated and of finite type over an affine object `U` of
the site is the target of a proper surjective morphism from an object of the site. This is a form of
Chow's lemma. -/
theorem exists_isProper_isSurjective_yoneda_hom (U : BigFppfOver B S hS)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : IsAlgebraicSpace B S hS Q)
    (q : Q ⟶ yoneda.obj U) (hsep : IsSeparated B S hS q) (hft : IsFiniteType B S hS q) :
    ∃ (V : BigFppfOver B S hS) (ρ : yoneda.obj V ⟶ Q),
      IsProper B S hS ρ ∧ IsSurjective B S hS ρ := by
  let e : Spec Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) ≅ (BigFppfOver.toScheme B S hS).obj U :=
    ((BigFppfOver.toScheme B S hS).obj U).isoSpec.symm
  have hA : B.Contains (Spec Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :=
    (Scheme.size_congr e).trans_lt U.left.property
  let ε : B.obj hA ≅ U.left := B.inclusion.preimageIso e
  let g : B.obj hA ⟶ B.obj hS := ε.hom ≫ U.hom
  let θ : (Over.mk g : BigFppfOver B S hS) ≅ U := Over.isoMk ε rfl
  let y : yoneda.obj U ≅ yoneda.obj (Over.mk g : BigFppfOver B S hS) := yoneda.mapIso θ.symm
  exact exists_isProper_isSurjective_yoneda_hom_of_spec B S hS _ hA g hQ (q ≫ y.hom)
    ((isSeparated_comp_isIso_iff B S hS q y.hom).mpr hsep)
    ((isFiniteType_comp_isIso_iff B S hS q y.hom).mpr hft)

end AlgebraicGeometry.Space

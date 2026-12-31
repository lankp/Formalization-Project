/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/QuasiAffineClosedInFinitePresentationAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicQuasicoherent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineOverChartSectionCriteria
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedImmersionDescent.EventualImmersion
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedImmersionDescent.PreimagesAndRepresentations
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.QuasiAffineOpenImmersionChartSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecBounded
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecUniversalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.Descent.FlatBaseChange

/-!
# A quasi-affine morphism of finite type is closed in one of finite presentation, via algebras

Let `f : Y ⟶ X` be a quasi-affine morphism of algebraic spaces, locally of finite type, with `X`
quasi-compact and quasi-separated. Then there are an affine surjective étale chart `U` of `X` and
finitely many sections `s` of `f_* 𝒪_Y` over `U` with the following property. Let `𝒞` be a
quasi-coherent `𝒪_X`-algebra of finite presentation with a morphism `𝒞 ⟶ f_* 𝒪_Y` whose image over
`U` contains `s`. Then `f` is a closed immersion `Y ⟶ X'` followed by a morphism `X' ⟶ X` of finite
presentation.

## Main results

* `AlgebraicGeometry.Space.exists_finset_forall_algebraHom_exists_isClosedImmersion`: let
  `f : Y ⟶ X` be quasi-affine and locally of finite type with `X` quasi-compact and quasi-separated.
  There are an affine étale chart `U` of `X` and a finite set `s` of sections of `f_* 𝒪_Y` over `U`
  with the following property. Let `φ : 𝒞 ⟶ f_* 𝒪_Y` be a morphism from a quasi-coherent
  `𝒪_X`-algebra of finite presentation, with fewer than `B.cutoff` sections on every chart, whose
  image over `U` contains `s`. Then `f` factors as a closed immersion followed by a morphism of
  finite presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Being of finite presentation passes to an isomorphic algebra. -/
theorem AlgebraSheaf.IsFinitePresentation.of_iso {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X : AlgebraicSpaces B S hS} {A A' : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    (e : A ≅ A') (hA : A.IsFinitePresentation) : A'.IsFinitePresentation := fun W hW ↦ by
  have hbij : Function.Bijective (e.hom.right.hom.app (op W)).hom :=
    Function.bijective_iff_has_inverse.2 ⟨e.inv.right.hom.app (op W),
      fun c ↦ congrArg (fun m ↦ (m.right.hom.app (op W)) c) e.hom_inv_id,
      fun c ↦ congrArg (fun m ↦ (m.right.hom.app (op W)) c) e.inv_hom_id⟩
  rw [← AlgebraSheaf.comp_algebraMap e.hom (op W)]
  exact (RingHom.FinitePresentation.of_bijective hbij).comp (hA W hW)

/-- A quasi-affine morphism of algebraic spaces is quasi-compact. -/
theorem isQuasiCompact_of_isQuasiAffineHom {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsQuasiAffineHom B S hS f.hom) : IsQuasiCompact B S hS f.hom :=
  isQuasiCompact_of_presheaf_quasiCompact B S hS
    (MorphismProperty.relative_monotone (MorphismProperty.monotone_inverseImage _
      fun X' Y' k (_ : @_root_.AlgebraicGeometry.IsQuasiAffineHom X' Y' k) ↦
        (inferInstance : QuasiCompact k)) _
      (((isQuasiAffineHom_tfae_of_isAlgebraicSpace Y.2 X.2 f.hom).out 2 1).mp hf))

/-- Let `f : Y ⟶ X` be quasi-affine and locally of finite type with `X` quasi-compact and
quasi-separated. There are an affine étale chart `U` of `X` and a finite set `s` of sections of
`f_* 𝒪_Y` over `U` with the following property. Let `φ : 𝒞 ⟶ f_* 𝒪_Y` be a morphism from a
quasi-coherent `𝒪_X`-algebra of finite presentation, with fewer than `B.cutoff` sections on every
chart, whose image over `U` contains `s`. Then `f` factors as a closed immersion followed by a
morphism of finite presentation. -/
theorem exists_finset_forall_algebraHom_exists_isClosedImmersion
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqa : IsQuasiAffineHom B S hS f.hom) (hft : IsLocallyOfFiniteType B S hS f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) :
    ∃ (U : SmallEtale B S hS X.1), IsAffine (chartScheme U) ∧
      ∃ (s : Finset ((pushforwardAlgebra B S hS (Over.mk f)).right.obj.obj (op U))),
      ∀ (C : QuasicoherentAlgebra B S hS X), AlgebraSheaf.SectionsBelowCutoff B S hS C.obj →
        C.obj.IsFinitePresentation →
        ∀ φ : C.obj ⟶ pushforwardAlgebra B S hS (Over.mk f),
          (s : Set _) ⊆ Set.range (φ.right.hom.app (op U)) →
          ∃ (X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f' : X' ⟶ X.1) (i : Y.1 ⟶ X'),
            IsAlgebraicSpace B S hS X' ∧ IsFinitePresentation B S hS f' ∧
              IsClosedImmersion B S hS i ∧ i ≫ f' = f.hom := by
  obtain ⟨U, hUaff, s, hs⟩ :=
    exists_finset_isImmersion_of_pushforwardRingMap_app B S hS f hfqa hft hXqc
  refine ⟨U, hUaff, s, fun C hC hCfp φ hsφ ↦ ?_⟩
  let P := boundedRelativeSpec B S hS C hC
  let e := pushforwardAlgebraBoundedRelativeSpecIso B S hS C hC
  let g : Over.mk f ⟶ P.obj :=
    (overHomEquivPushforwardAlgebraHom B S hS (Over.mk f) P).symm (e.hom ≫ φ)
  have hrange : (s : Set _) ⊆ Set.range ((pushforwardRingMap B S hS g).hom.app (op U)) := by
    refine fun t ht ↦ (hsφ ht).elim fun c hc ↦ ⟨(e.inv.right.hom.app (op U)) c, ?_⟩
    rw [← pushforwardAlgebraMap_right,
      pushforwardAlgebraMap_overHomEquivPushforwardAlgebraHom_symm B S hS (Over.mk f) P]
    exact (congrArg (fun m ↦ (φ.right.hom.app (op U)) ((m.right.hom.app (op U)) c))
      e.inv_hom_id).trans hc
  have hYqc : IsQuasiCompactSpace B S hS Y.1 := (isQuasiCompact_of_isQuasiAffineHom hfqa X.1 X.2
    hXqc (𝟙 X.1)).of_iso B S hS (asIso (pullback.snd (𝟙 X.1) f.hom))
  obtain ⟨V, h, hV, hVqc, hcl, hhV⟩ :=
    exists_isQuasiCompactSpace_isClosedImmersion_of_isImmersion B S hS P.obj.left.2 Y.2 hYqc
      g.left.hom (hs P g hrange)
  have hPfp : IsFinitePresentation B S hS P.obj.hom.hom :=
    isFinitePresentation_of_isFinitePresentation_pushforwardAlgebra B S hS hXqc P
      (hCfp.of_iso e.symm)
  refine ⟨V.toFunctor, V.ι ≫ P.obj.hom.hom, h, hV.1, ⟨?_, ?_, ?_⟩, hcl, ?_⟩
  · exact isLocallyOfFinitePresentation_comp B S hS hV.1 P.obj.left.2 X.2 _ _
      (isLocallyOfFinitePresentation_of_isOpenImmersion B S hS hV.2) hPfp.1
  · exact isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs hVqc _
  · exact isQuasiSeparated_comp B S hS hV.1 P.obj.left.2 _ _
      (isQuasiSeparated_of_mono B S hS V.ι inferInstance) hPfp.2.2
  · rw [← Category.assoc, hhV]
    exact congrArg (fun m : Y ⟶ X ↦ m.hom) (Over.w g)

end AlgebraicGeometry.Space

end

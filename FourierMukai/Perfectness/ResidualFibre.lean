/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Points.QuasiAffine
public import FourierMukai.AlgebraicSpace.Points.ResidualSpace
public import FourierMukai.BaseChange.BoundedCoherent.Coherent
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Etale.OverField
public import FourierMukai.Perfectness.ClosedImmersionStalk
public import FourierMukai.RelativelyQuasiPerfect.Adjoint
public import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GenericFibreResidueFieldSquare
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionProper
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ClosedImmersions
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange

/-!
# The fibre of an étale chart over a closed field spectrum

Let `X` be a Noetherian algebraic space, `t : Spec κ ⟶ X` a closed immersion from the spectrum of a
field, and `s : U ⟶ X` an étale morphism from an affine space.  Then `U ×_X Spec κ` is affine and
regular, and it is nonempty if `s` is surjective.  If every object of `Dᵇ_coh(X)` is perfect, the
direct image on `U` of its structure sheaf is perfect.

## Main results

* `FourierMukai.Perfectness.isAffineSpace_and_isRegularSpace_of_isPullback`: the fibre is
  affine and regular.
* `FourierMukai.Perfectness.nonempty_pts_of_isPullback`: the fibre is nonempty.
* `FourierMukai.Perfectness.perf_push_structureObj_of_isPullback`: the perfect direct image.

## References

* [GL26b], proof of Lemma 5.6
* [Stacks Project, Tag 02GL](https://stacks.math.columbia.edu/tag/02GL)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

namespace FourierMukai.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X U Z : AlgebraicSpaces B S hS} {s : U ⟶ X} {x : Representative X} {i : Z ⟶ U}
  {b : Z ⟶ x.space}

/-- The base change `i : Z ⟶ U` of a closed immersion `Spec κ ⟶ X` is a closed immersion. -/
theorem isClosedImmersion_of_isPullback (sq : IsPullback i b s x.hom)
    (hx : IsClosedImmersion B S hS x.hom.hom) : IsClosedImmersion B S hS i.hom :=
  (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
    (AlgebraicSpaces.isPullback_hom _ _ _ sq.flip) hx

/-- Let `s : U ⟶ X` be an étale morphism from an affine scheme to a quasi-separated algebraic space
and `Spec κ ⟶ X` a morphism from the spectrum of a field.  Then `U ×_X Spec κ` is affine and
regular.  The morphism `s` is quasi-affine ([GL26, Lemma 2.19]), so the fibre is a quasi-compact
scheme; it is étale over `Spec κ`, hence a finite disjoint union of spectra of finite separable
extensions of `κ` ([Stacks, Tag 02GL]). -/
theorem isAffineSpace_and_isRegularSpace_of_isPullback
    (hX : IsQuasiSeparatedSpace X) (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] {s : Space.yonedaSpace B S hS T ⟶ X}
    {i : Z ⟶ Space.yonedaSpace B S hS T} (sq : IsPullback i b s x.hom)
    (hs : IsEtale B S hS s.hom) : IsAffineSpace B S hS Z.1 ∧ IsRegularSpace Z := by
  obtain ⟨W, hW, ⟨e⟩⟩ := AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine
    hX T inferInstance s
    ⟨x.siteObject B S hS X.1, isAffine_toScheme_obj_siteObject B S hS x⟩ x.hom.hom
  let e' : yoneda.obj W ≅ Z.1 :=
    e ≪≫ (AlgebraicSpaces.isPullback_hom _ _ _ sq.flip).isoPullback.symm
  let φ : W ⟶ x.siteObject B S hS X.1 := yoneda.preimage (e'.hom ≫ b.hom)
  have hφ : IsEtale B S hS (yoneda.map φ) := by
    rw [Functor.map_preimage]
    exact isEtale_comp B S hS (isEtale_of_isIso B S hS e'.hom)
      (isEtale_of_isPullback B S hS _ _ _ _ sq hs)
  have : Etale ((BigFppfOver.toScheme B S hS).map φ) :=
    (presheaf_yoneda_map_iff B S hS inferInstance φ).1
      ((isEtale_iff_presheaf_of_yoneda B S hS _).1 hφ)
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj W) := inferInstance
  exact ⟨⟨W, isAffine_of_etale_of_field x.carrier ((BigFppfOver.toScheme B S hS).map φ), ⟨e'.symm⟩⟩,
    hasEtaleLocalProperty_of_representable B S hS _ _ W e'.symm
      (isRegular_of_etale_of_field x.carrier ((BigFppfOver.toScheme B S hS).map φ))⟩

/-- The fibre `U ×_X Spec κ` of a surjective morphism `U ⟶ X` has a point. -/
theorem nonempty_pts_of_isPullback (sq : IsPullback i b s x.hom)
    (hs : IsSurjective B S hS s.hom) : Nonempty (Pts Z) := by
  obtain ⟨z, -⟩ := isSurjective_of_isPullback B S hS sq hs
    (AlgebraicSpace.tautological hS x.contained x.toBase).point
  exact ⟨z⟩

/-- Let `X` be Noetherian with `Dᵇ_coh(X) ⊆ Perf(X)`, `x : Spec κ ⟶ X` a closed immersion and
`s : U ⟶ X` étale.  Then the direct image on `U` of the structure sheaf of `U ×_X Spec κ` is
perfect: it is the restriction of the coherent, hence perfect, direct image of `𝒪_{Spec κ}` on
`X`. -/
theorem perf_push_structureObj_of_isPullback
    (hX : IsNoetherianSpace X) (hperf : DbCoh X ≤ Perf X) (sq : IsPullback i b s x.hom)
    (hx : IsClosedImmersion B S hS x.hom.hom) (hs : IsEtale B S hS s.hom) :
    Perf U ((push i).obj (IntegralTransform.structureObj Z)) := by
  have hp : IsProperHom x.hom := isProper_of_isClosedImmersion B S hS x.space.2 X.2 x.hom.hom hx
  have hO : DbCoh x.space (IntegralTransform.structureObj x.space) :=
    perf_le_dbCoh (BaseChange.isNoetherianSpace_of_isProperHom x.hom hX hp).1 _
      (RelativelyQuasiPerfect.perf_structureObj x.space)
  have h := hperf _ (BaseChange.dbCoh_push_of_isProper x.hom hX hp hO)
  have haff := isAffineHom_of_isClosedImmersion B S hS x.hom.hom hx
  have hβ := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _ sq.flip
    (isQuasiCompact_of_isAffineHom x.hom haff) (isQuasiSeparated_of_isAffineHom x.hom haff)
    (TorIndependent.symm B S hS
      (torIndependent_of_isFlat_left s x.hom (isFlat_of_isEtale B S hS hs)))
    (IntegralTransform.structureObj x.space) hO.1.2
  exact RingedSite.IsPerfect.of_iso _ (perf_pull s h)
    (@asIso _ _ _ _ _ hβ ≪≫ (push i).mapIso (smallEtaleDerivedPullbackUnitIso B S hS b))

end FourierMukai.Perfectness

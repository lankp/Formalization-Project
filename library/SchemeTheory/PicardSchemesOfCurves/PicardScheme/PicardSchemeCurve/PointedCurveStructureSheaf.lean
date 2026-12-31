/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/PicardSchemeCurve/PointedCurveStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Defs.Projective

/-!
# The structure sheaf of a pointed curve after base change

Let $X$ be a smooth projective curve over a field $k$ with a rational point. For every $k$-scheme
$T$ the morphism $\mathcal{O}_T \to f_{T,*}\mathcal{O}_{X_T}$ is an isomorphism, where
$f_T \colon X_T \to T$ is the projection. First
$f_*\mathcal{O}_X = \mathcal{O}_{\operatorname{Spec} k}$, because $\Gamma(X, \mathcal{O}_X)$ is a
field with a $k$-homomorphism to $k$. This is preserved by the flat base change to $T$.

## Main results

* `DCAG.AlgebraicGeometry.AffinePushforward.unitToPushforwardUnit_eq_baseChangeNatTrans`: for a
  commutative square, the morphism from the structure sheaf to its direct image is given by the
  base change morphism.
* `DCAG.AlgebraicGeometry.AffinePushforward.isIso_unitToPushforwardUnit_of_isPullback`:
  $f_*\mathcal{O}_X = \mathcal{O}_S$ is preserved by flat base change.
* `AlgebraicGeometry.isIso_c_of_section_of_universallyClosed`: $f_*\mathcal{O}_X = \mathcal{O}_S$
  for a universally closed integral scheme over a field with a rational point.
* `AlgebraicGeometry.isIso_c_baseChange_of_section_of_universallyClosed`,
  `AlgebraicGeometry.isIso_c_baseChange_of_isCurve_of_section`: the statement after base change.

## References

* [Stacks Project, Tag 0B9U](https://stacks.math.columbia.edu/tag/0B9U)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffinePushforward

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The morphisms `𝒪 ⟶ a_* 𝒪` and `𝒪 ⟶ b_* 𝒪` agree for equal morphisms `a` and `b`. -/
private theorem unitToPushforwardUnit_pushforwardCongr {a b : X' ⟶ S} (e : a = b) :
    Scheme.Modules.unitToPushforwardUnit a ≫
        (Scheme.Modules.pushforwardCongr e).hom.app (Scheme.unitModule X') =
      Scheme.Modules.unitToPushforwardUnit b := by
  subst e
  have hcongr : Scheme.Modules.pushforwardCongr (rfl : a = a) = Iso.refl _ := by
    ext M U; simp
  rw [hcongr, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

/-- The composite `𝒪_B ⟶ h_* h^* 𝒪_B ≅ h_* 𝒪_A` is the morphism `𝒪_B ⟶ h_* 𝒪_A`. -/
private theorem unit_app_comp_pullbackUnitIso {A B : Scheme.{u}} (h : A ⟶ B) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app (Scheme.unitModule B) ≫
        (Scheme.Modules.pushforward h).map (Scheme.Modules.pullbackUnitIso h).hom =
      Scheme.Modules.unitToPushforwardUnit h := by
  simpa only [Adjunction.homEquiv_unit] using Scheme.Modules.pullbackUnitIso_homEquiv h

/-- For a commutative square `g' ≫ f = f' ≫ g` the two composites `𝒪_S ⟶ g_* 𝒪 ⟶ g_* f'_* 𝒪` and
`𝒪_S ⟶ f_* 𝒪 ⟶ f_* g'_* 𝒪` agree under the isomorphism `f_* g'_* ≅ g_* f'_*`. -/
private theorem unitToPushforwardUnit_comp_pushforwardSquareIso (w : g' ≫ f = f' ≫ g) :
    Scheme.Modules.unitToPushforwardUnit f ≫
        (Scheme.Modules.pushforward f).map (Scheme.Modules.unitToPushforwardUnit g') ≫
          (pushforwardSquareIso w).hom.app (Scheme.unitModule X') =
      Scheme.Modules.unitToPushforwardUnit g ≫
        (Scheme.Modules.pushforward g).map (Scheme.Modules.unitToPushforwardUnit f') := by
  have h₁ := Scheme.Modules.unitToPushforwardUnit_comp g' f
  have h₂ := Scheme.Modules.unitToPushforwardUnit_comp f' g
  have h₃ := unitToPushforwardUnit_pushforwardCongr (X' := X') w
  rw [← h₁, ← h₂] at h₃
  simpa [pushforwardSquareIso] using (Iso.comp_inv_eq ((Scheme.Modules.pushforwardComp f' g).app
    (Scheme.unitModule X'))).2 (h₃.trans (Category.assoc _ _ _).symm)

/-- For a commutative square `g' ≫ f = f' ≫ g` of schemes the morphism `𝒪_{S'} ⟶ f'_* 𝒪_{X'}` is,
under `g^* 𝒪_S ≅ 𝒪_{S'}` and `g'^* 𝒪_X ≅ 𝒪_{X'}`, the composite of the pullback
`g^* 𝒪_S ⟶ g^* f_* 𝒪_X` of `𝒪_S ⟶ f_* 𝒪_X` and the base change morphism
`g^* f_* 𝒪_X ⟶ f'_* g'^* 𝒪_X`. -/
theorem unitToPushforwardUnit_eq_baseChangeNatTrans (w : g' ≫ f = f' ≫ g) :
    (Scheme.Modules.pullbackUnitIso g).hom ≫ Scheme.Modules.unitToPushforwardUnit f' =
      (Scheme.Modules.pullback g).map (Scheme.Modules.unitToPushforwardUnit f) ≫
        (baseChangeNatTrans w).app (Scheme.unitModule X) ≫
        (Scheme.Modules.pushforward f').map (Scheme.Modules.pullbackUnitIso g').hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  have h₁ := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality
    (Scheme.Modules.unitToPushforwardUnit f)
  have h₂ := FlatBaseChangeCohomology.pushforward_unit_comp_pushforwardSquareIso w
    (Scheme.unitModule X)
  have h₃ := (pushforwardSquareIso w).hom.naturality (Scheme.Modules.pullbackUnitIso g').hom
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h₁ h₂ h₃
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  rw [reassoc_of% (unit_app_comp_pullbackUnitIso g),
    ← unitToPushforwardUnit_comp_pushforwardSquareIso w, ← unit_app_comp_pullbackUnitIso g',
    Functor.map_comp, Category.assoc, h₃, reassoc_of% h₂, reassoc_of% h₁]

/-- Let `f : X ⟶ S` be quasi-compact and quasi-separated with `𝒪_S ≅ f_* 𝒪_X`, and let `f'` be its
base change along a flat morphism `S' ⟶ S`. Then `𝒪_{S'} ≅ f'_* 𝒪_{X'}`. -/
@[sga "7 VII 1.3.8" "partial"]
theorem isIso_unitToPushforwardUnit_of_isPullback (H : IsPullback g' f' f g)
    [Flat g] [QuasiCompact f] [QuasiSeparated f]
    (hf : IsIso (Scheme.Modules.unitToPushforwardUnit f)) :
    IsIso (Scheme.Modules.unitToPushforwardUnit f') := by
  have := FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_flat H (Scheme.unitModule X)
  have : IsIso ((Scheme.Modules.pullbackUnitIso g).hom ≫
      Scheme.Modules.unitToPushforwardUnit f') := by
    rw [unitToPushforwardUnit_eq_baseChangeNatTrans H.w]
    infer_instance
  exact IsIso.of_isIso_comp_left (Scheme.Modules.pullbackUnitIso g).hom _

end DCAG.AlgebraicGeometry.AffinePushforward

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Spec k` be a universally closed morphism from an integral scheme with a section,
where `k` is a field. Then `𝒪_{Spec k} ⟶ f_* 𝒪_X` is an isomorphism. -/
theorem isIso_c_of_section_of_universallyClosed {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsIntegral X] [UniversallyClosed f]
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) :
    IsIso f.toLRSHom.toHom.c := by
  let _ : Field Γ(X, ⊤) := (isField_of_universallyClosed k f).toField
  have h : f.appTop ≫ σ.appTop = 𝟙 _ := by rw [← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop]
  have : Nontrivial Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have : Mono σ.appTop := ConcreteCategory.mono_of_injective _ σ.appTop.hom.injective
  have : IsSplitEpi σ.appTop := ⟨⟨f.appTop, h⟩⟩
  have := isIso_of_mono_of_isSplitEpi σ.appTop
  have : IsIso (f.appTop ≫ σ.appTop) := h ▸ inferInstance
  have := IsIso.of_isIso_comp_right f.appTop σ.appTop
  exact (AlgebraicGeometry.Scheme.Hom.isIso_c_iff_bijective_appTop f).2
    (ConcreteCategory.bijective_of_isIso f.appTop)

/-- Let `X` be an integral, universally closed and quasi-separated scheme over a field `k` with a
rational point. Then `𝒪_T ⟶ f_{T,*} 𝒪_{X_T}` is an isomorphism for every `k`-scheme `T`, where
`f_T : X_T ⟶ T` is the projection. -/
theorem isIso_c_baseChange_of_section_of_universallyClosed {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsIntegral X] [UniversallyClosed f] [QuasiSeparated f]
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) {T : Scheme.{u}} (g : T ⟶ Spec (.of k)) :
    IsIso (pullback.snd f g).toLRSHom.toHom.c :=
  (AlgebraicGeometry.Scheme.Hom.isIso_c_iff_isIso_unitToPushforwardObjUnit _).2 <|
    DCAG.AlgebraicGeometry.AffinePushforward.isIso_unitToPushforwardUnit_of_isPullback
      (IsPullback.of_hasPullback f g) <|
      (AlgebraicGeometry.Scheme.Hom.isIso_c_iff_isIso_unitToPushforwardObjUnit f).1
        (isIso_c_of_section_of_universallyClosed f σ hσ)

/-- **Let `X` be a smooth projective curve over a field `k` with a rational point. Then
`𝒪_T ⟶ f_{T,*} 𝒪_{X_T}` is an isomorphism for every `k`-scheme `T`**, where `f_T : X_T ⟶ T` is the
projection. -/
@[stacks 0B9U]
theorem isIso_c_baseChange_of_isCurve_of_section {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsCurve k f] [IsProjectiveVariety k f] [Smooth f]
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
    {T : Scheme.{u}} (g : T ⟶ Spec (.of k)) :
    IsIso (pullback.snd f g).toLRSHom.toHom.c :=
  isIso_c_baseChange_of_section_of_universallyClosed f σ hσ g

end AlgebraicGeometry

end

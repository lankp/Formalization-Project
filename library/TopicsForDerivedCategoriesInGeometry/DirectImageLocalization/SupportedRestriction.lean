/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatBaseChange
public import TriangulatedCategories.VerdierLocalization.VerdierQuotientAdjunction
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre

/-!
# Change of the support and flat base change of the functor `Φ^T_f`

Let `f : Y ⟶ X` be a proper morphism to a Noetherian algebraic space.  For closed subsets `T' ⊆ T`
of `|X|`, the inclusion induces an exact functor from the Verdier quotient of
`D^b_{coh,|f|⁻¹(T')}(Y)` by the kernel of `Rf_*` to that for `T`.  For a flat morphism `g : X' ⟶ X`
of Noetherian algebraic spaces with projections `p : Y ×_X X' ⟶ X'` and `q : Y ×_X X' ⟶ Y`, the
functor `Lq^*` induces an exact functor from the Verdier quotient for `f` and `T` to that for `p`
and `|g|⁻¹(T)`.  Both are compatible with the functors `Φ`.

## Main definitions

* `DCAG.DirectImageLocalization.quotientInclusion`: the functor on the Verdier quotients.
* `DCAG.DirectImageLocalization.quotientPull`: the functor on the Verdier quotients.

## Main results

* `DCAG.DirectImageLocalization.quotientInclusionCompQuotientPushIso`,
  `DCAG.DirectImageLocalization.quotientPushCompSupportedPullIso`: the compatibility with
  the functors `Φ`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 4.2.

## Tags

derived direct image, Verdier quotient, support, flat base change
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y X' : AlgebraicSpaces B S hS}

/-! ### Change of the support -/

section Inclusion

variable {T' T : Set (Pts X)}

variable (f : Y ⟶ X)

/-- **Remark 4.2** (`rem:pointwise-setup`), (1), the criterion: a morphism of
`D^b_{coh,|f|⁻¹(T)}(Y)` is zero in the Verdier quotient by the kernel of `Rf_*` if and only if it
factors through an object of the kernel.  It is Lemma 2.1 (1)
(`CategoryTheory.ObjectProperty.map_eq_zero_iff_exists_fac`) for this kernel.

Source statement: "A morphism of $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ is zero in
$\mathcal{Q}_T$ if, and only if, it factors through an object of $\mathcal{K}_T$ [...]." -/
@[paper Lan26m "rem:pointwise-setup-quotients" "(morphisms)"]
theorem toSupportedQuotient_map_eq_zero_iff
    {A A' : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (φ : A ⟶ A') :
    (toSupportedQuotient f T).map φ = 0 ↔
      ∃ (K : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory) (_ : supportedKernel f T K)
        (a : A ⟶ K) (b : K ⟶ A'), a ≫ b = φ :=
  ObjectProperty.map_eq_zero_iff_exists_fac _ _ _

/-- **Remark 4.2** (`rem:pointwise-setup`), (1), the functor: for `T' ⊆ T`, the functor from the
Verdier quotient of `D^b_{coh,|f|⁻¹(T')}(Y)` by the kernel of `Rf_*` to that of
`D^b_{coh,|f|⁻¹(T)}(Y)` induced by the inclusion.  It is exact
(`isTriangulated_quotientInclusion`).

Source statement: "Let $T^\prime \subseteq T \subseteq |X|$ be closed subsets. [...] Since
$\mathcal{K}_{T^\prime} \subseteq \mathcal{K}_T$, the inclusion induces an exact functor
$\mathcal{Q}_{T^\prime} \to \mathcal{Q}_T$ [...]."  It is defined for arbitrary subsets. -/
@[paper Lan26m "rem:pointwise-setup-quotients"]
def quotientInclusion (h : T' ⊆ T) : SupportedQuotient f T' ⥤ SupportedQuotient f T :=
  (supportedInclusion (Set.preimage_mono h)).mapVerdierQuotient (A := supportedKernel f T')
    (B := supportedKernel f T) (fun _ hA ↦ hA) (toSupportedQuotient f T') (toSupportedQuotient f T)

/-- The functor on the Verdier quotients is compatible with the quotient functors. -/
def quotientInclusionIso (h : T' ⊆ T) :
    toSupportedQuotient f T' ⋙ quotientInclusion f h ≅
      supportedInclusion (Set.preimage_mono h) ⋙ toSupportedQuotient f T :=
  Functor.mapVerdierQuotientIso _ _ _ _

instance instCommShiftQuotientInclusion (h : T' ⊆ T) :
    (quotientInclusion f h).CommShift ℤ :=
  Functor.instCommShiftMapVerdierQuotient _ _ _ _

instance isTriangulated_quotientInclusion (h : T' ⊆ T) :
    (quotientInclusion f h).IsTriangulated :=
  Functor.isTriangulated_mapVerdierQuotient _ _ _ _

/-- **Remark 4.2** (`rem:pointwise-setup`), (1), the compatibility: the composite of the functor
induced by the inclusion with `Φ^T_f` is `Φ^{T'}_f` followed by the inclusion of `D^b_{coh,T'}(X)`
into `D^b_{coh,T}(X)`.

Source statement: "Its composite with $\Phi^T_f$ is $\Phi^{T^\prime}_f$ followed by the inclusion of
$D^b_{\operatorname{coh},T^\prime}(X)$ into $D^b_{\operatorname{coh},T}(X)$." -/
@[paper Lan26m "rem:pointwise-setup-quotients" "(compatibility)"]
def quotientInclusionCompQuotientPushIso (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (hT' : IsClosed T') (hT : IsClosed T) (h : T' ⊆ T) :
    quotientInclusion f h ⋙ quotientPush f hX hf hT ≅
      quotientPush f hX hf hT' ⋙ supportedInclusion h :=
  Localization.liftNatIso (toSupportedQuotient f T') (supportedKernel f T').trW
    (toSupportedQuotient f T' ⋙ quotientInclusion f h ⋙ quotientPush f hX hf hT)
    (toSupportedQuotient f T' ⋙ quotientPush f hX hf hT' ⋙ supportedInclusion h) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (quotientInclusionIso f h) (quotientPush f hX hf hT) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (supportedInclusion (Set.preimage_mono h))
        (quotientPushIso f hX hf hT) ≪≫
      (Functor.isoWhiskerRight (quotientPushIso f hX hf hT') (supportedInclusion h)).symm ≪≫
      Functor.associator _ _ _)

/-- The isomorphism `quotientInclusionCompQuotientPushIso` on the images of complexes. -/
theorem quotientInclusionCompQuotientPushIso_hom_app (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hT' : IsClosed T') (hT : IsClosed T) (h : T' ⊆ T)
    (A : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) :
    (quotientInclusionCompQuotientPushIso f hX hf hT' hT h).hom.app
        ((toSupportedQuotient f T').obj A) =
      (quotientPush f hX hf hT).map ((quotientInclusionIso f h).hom.app A) ≫
        (quotientPushIso f hX hf hT).hom.app _ ≫
          (supportedInclusion h).map ((quotientPushIso f hX hf hT').inv.app A) := by
  simp [quotientInclusionCompQuotientPushIso]

/-- The inverse of the isomorphism `quotientInclusionCompQuotientPushIso` on the images of
complexes. -/
theorem quotientInclusionCompQuotientPushIso_inv_app (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hT' : IsClosed T') (hT : IsClosed T) (h : T' ⊆ T)
    (A : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) :
    (quotientInclusionCompQuotientPushIso f hX hf hT' hT h).inv.app
        ((toSupportedQuotient f T').obj A) =
      (supportedInclusion h).map ((quotientPushIso f hX hf hT').hom.app A) ≫
        (quotientPushIso f hX hf hT).inv.app ((supportedInclusion (Set.preimage_mono h)).obj A) ≫
          (quotientPush f hX hf hT).map ((quotientInclusionIso f h).inv.app A) := by
  simp [quotientInclusionCompQuotientPushIso]

end Inclusion

/-! ### Flat base change -/

section Pull

variable (f : Y ⟶ X) (g : X' ⟶ X)

/-- **Remark 4.2** (`rem:pointwise-setup`), (2), the supports: the preimages of a subset `T` of
`|X|` in `|Y ×_X X'|` along the two projections agree.

Source statement: "Since $f \circ q^\prime = g \circ p^\prime$, the preimages of $T$ in
$|Y \times_X X^\prime|$ under these two morphisms agree." -/
@[paper Lan26m "rem:pointwise-setup-base-change" "(supports)"]
theorem preimage_ptsMap_fst_eq (T : Set (Pts X)) :
    ptsMap (pullback.fst f g) ⁻¹' (ptsMap f ⁻¹' T) =
      ptsMap (pullback.snd f g) ⁻¹' (ptsMap g ⁻¹' T) := by
  ext x
  simp only [Set.mem_preimage, ← BaseChange.ptsMap_comp_apply, pullback.condition]

variable {f g}

/-- The projection `Y ×_X X' ⟶ Y` is flat for a flat morphism `g : X' ⟶ X`. -/
theorem isFlatHom_fst (hg : IsFlatHom g) : IsFlatHom (pullback.fst f g) :=
  (isFlat_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f g).flip hg

/-- **Remark 4.2** (`rem:pointwise-setup`), (2), morphisms: for a flat morphism `g : X' ⟶ X` and a
proper morphism `f : Y ⟶ X`, the functor `Lq^*` of the projection `q : Y ×_X X' ⟶ Y` sends a
morphism `α` of `D_qc(Y)` with `Rf_*α = 0` to a morphism with direct image zero under the
projection to `X'`.

Source statement: "By [the isomorphism above], [$\mathbf{L}(q^\prime)^\ast$] maps objects and
morphisms killed by $\mathbf{R}f_\ast$ to objects and morphisms killed by
$\mathbf{R}(p^\prime)_\ast$."  The claim on objects is `supportedKernel_le_inverseImage`. -/
@[paper Lan26m "rem:pointwise-setup-base-change" "(morphisms)"]
theorem push_map_pull_map_eq_zero (hf : IsProperHom f) (hg : IsFlatHom g) {E E' : D B S hS Y}
    (hE : Dqc Y E) {α : E ⟶ E'} (hα : (push f).map α = 0) :
    (push (pullback.snd f g)).map ((pull (pullback.fst f g)).map α) = 0 := by
  have := isIso_baseChangeMap f g (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf)
    (.inr hg) hE
  have h := baseChangeMap_naturality f g α
  rw [hα, (pull g).map_zero, zero_comp] at h
  exact (cancel_epi _).1 (h.symm.trans comp_zero.symm)

variable (hX : IsNoetherianSpace X) (hX' : IsNoetherianSpace X') (hf : IsProperHom f)
  (hg : IsFlatHom g) {T : Set (Pts X)} (hT : IsClosed T)

/-- **Remark 4.2** (`rem:pointwise-setup`), (2), the natural isomorphism: for a proper morphism
`f : Y ⟶ X` and a flat morphism `g : X' ⟶ X` of Noetherian algebraic spaces with projections
`p : Y ×_X X' ⟶ X'` and `q : Y ×_X X' ⟶ Y`, there is an isomorphism `Lg^* Rf_* M ≅ Rp_* Lq^* M`,
natural in `M` in `D^b_{coh,|f|⁻¹(T)}(Y)`, where `Lq^*` takes values in
`D^b_{coh,|p|⁻¹(|g|⁻¹(T))}(Y ×_X X')`.  It is the base change morphism, which is an isomorphism on
`D_qc(Y)` (`isIso_baseChangeMap`) and natural (`baseChangeMap_naturality`).

Source statement: "Moreover, by [Lemma 2.11 (1)], there exists an isomorphism
$\mathbf{L}g^\ast\mathbf{R}f_\ast M \cong \mathbf{R}(p^\prime)_\ast\mathbf{L}(q^\prime)^\ast M$
natural in $M \in D_{\operatorname{qc}}(Y)$. [...] As $q^\prime$ is flat,
$\mathbf{L}(q^\prime)^\ast$ maps $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ into
$D^b_{\operatorname{coh},|p^\prime|^{-1}(|g|^{-1}(T))}(Y \times_X X^\prime)$ [...]." -/
@[paper Lan26m "rem:pointwise-setup-base-change"]
def supportedPushCompSupportedPullIso :
    supportedPush f hX hf hT ⋙ supportedPull g hg subset_rfl ≅
      supportedPull (pullback.fst f g) (isFlatHom_fst hg) (preimage_ptsMap_fst_eq f g T).subset ⋙
        supportedPush (pullback.snd f g) hX' (BaseChange.isProperHom_snd hf)
          (hT.preimage (continuous_pointsMap B S hS g.hom)) :=
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _
      (@asIso _ _ _ _ (smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g)
        (pullback.fst f g) pullback.condition E.obj)
        (isIso_baseChangeMap f g (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf)
          (.inr hg) E.property.1.1.2)))
    fun φ ↦ ObjectProperty.hom_ext _ (baseChangeMap_naturality f g φ.hom)

include hf in
/-- **Remark 4.2** (`rem:pointwise-setup`), (2), objects: the functor `Lq^*` sends the objects of
`D^b_{coh,|f|⁻¹(T)}(Y)` killed by `Rf_*` to objects killed by the direct image to `X'`.

Source statement: "By [the isomorphism above], [$\mathbf{L}(q^\prime)^\ast$] maps objects and
morphisms killed by $\mathbf{R}f_\ast$ to objects and morphisms killed by
$\mathbf{R}(p^\prime)_\ast$." -/
@[paper Lan26m "rem:pointwise-setup-base-change" "(objects)"]
theorem supportedKernel_le_inverseImage (T : Set (Pts X)) :
    supportedKernel f T ≤ (supportedKernel (pullback.snd f g) (ptsMap g ⁻¹' T)).inverseImage
      (supportedPull (pullback.fst f g) (isFlatHom_fst hg)
        (preimage_ptsMap_fst_eq f g T).subset) := fun E hE ↦
  ((pull g).map_isZero hE).of_iso (@asIso _ _ _ _ _ (isIso_baseChangeMap f g
    (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf) (.inr hg)
      E.property.1.1.2)).symm

/-- For a proper morphism `f : Y ⟶ X` and a flat morphism `g : X' ⟶ X`, the functor from the Verdier
quotient of `D^b_{coh,|f|⁻¹(T)}(Y)` by the kernel of `Rf_*` to that for the projection
`p : Y ×_X X' ⟶ X'` and `|g|⁻¹(T)` induced by the pullback to `Y ×_X X'`. -/
def quotientPull (T : Set (Pts X)) :
    SupportedQuotient f T ⥤ SupportedQuotient (pullback.snd f g) (ptsMap g ⁻¹' T) :=
  (supportedPull (pullback.fst f g) (isFlatHom_fst hg)
    (preimage_ptsMap_fst_eq f g T).subset).mapVerdierQuotient
      (supportedKernel_le_inverseImage hf hg T) (toSupportedQuotient f T)
        (toSupportedQuotient (pullback.snd f g) (ptsMap g ⁻¹' T))

/-- The functor on the Verdier quotients is compatible with the quotient functors. -/
def quotientPullIso (T : Set (Pts X)) :
    toSupportedQuotient f T ⋙ quotientPull hf hg T ≅
      supportedPull (pullback.fst f g) (isFlatHom_fst hg) (preimage_ptsMap_fst_eq f g T).subset ⋙
        toSupportedQuotient (pullback.snd f g) (ptsMap g ⁻¹' T) :=
  Functor.mapVerdierQuotientIso _ _ _ _

instance instCommShiftQuotientPull (T : Set (Pts X)) : (quotientPull hf hg T).CommShift ℤ :=
  Functor.instCommShiftMapVerdierQuotient _ _ _ _

instance isTriangulated_quotientPull (T : Set (Pts X)) : (quotientPull hf hg T).IsTriangulated :=
  Functor.isTriangulated_mapVerdierQuotient _ _ _ _

/-- The base change isomorphism `Lg^* Rf_* ≅ Rp_* Lq^*` on the Verdier quotients: the composite of
`Φ^T_f` with `Lg^*` is isomorphic to the composite of `quotientPull` with the functor `Φ` of the
projection `p : Y ×_X X' ⟶ X'` and `|g|⁻¹(T)`. -/
def quotientPushCompSupportedPullIso :
    quotientPush f hX hf hT ⋙ supportedPull g hg subset_rfl ≅
      quotientPull hf hg T ⋙ quotientPush (pullback.snd f g) hX' (BaseChange.isProperHom_snd hf)
        (hT.preimage (continuous_pointsMap B S hS g.hom)) :=
  let q := supportedPull (pullback.fst f g) (isFlatHom_fst hg)
    (preimage_ptsMap_fst_eq f g T).subset
  let Φ' := quotientPush (pullback.snd f g) hX' (BaseChange.isProperHom_snd hf)
    (hT.preimage (continuous_pointsMap B S hS g.hom))
  Localization.liftNatIso (toSupportedQuotient f T) (supportedKernel f T).trW
    (toSupportedQuotient f T ⋙ quotientPush f hX hf hT ⋙ supportedPull g hg subset_rfl)
    (toSupportedQuotient f T ⋙ quotientPull hf hg T ⋙ Φ') _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (quotientPushIso f hX hf hT) _ ≪≫
      supportedPushCompSupportedPullIso hX hX' hf hg hT ≪≫
      Functor.isoWhiskerLeft q (quotientPushIso _ _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      (Functor.isoWhiskerRight (quotientPullIso hf hg T) Φ').symm ≪≫
      Functor.associator _ _ _)

end Pull

end DCAG.DirectImageLocalization

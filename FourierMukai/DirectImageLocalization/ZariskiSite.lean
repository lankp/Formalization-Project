/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.ZariskiSite.Modules
public import FourierMukai.AlgebraicSpace.ZariskiSite.Morphisms
public import FourierMukai.DirectImageLocalization.Basic
public import FourierMukai.Examples.EllipticFibration.FibreScheme
public import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.RetractDense
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientEquivalence
public import StacksFrontier.AlgebraicGeometry.Spaces.ConstructiblePoints

/-!
# The direct image on a Verdier quotient, on the Zariski sites

Let `p : S' ⟶ S` be a proper morphism of Noetherian schemes and `T ⊆ |S|` a closed subset. The
functor `Φ^T_p`, induced by `Rp_*` on the Verdier quotient of `D^b_{coh,|p|⁻¹(T)}(S')` by the kernel
of `Rp_*`, may be formed on the Zariski sites or on the small étale sites. The two functors
correspond to each other under equivalences of their sources and targets.

## Main definitions

* `FourierMukai.DirectImageLocalization.SchemeDbCohSupported`: the bounded complexes with coherent
  cohomology sheaves on the Zariski site that vanish outside a closed subset.
* `FourierMukai.DirectImageLocalization.schemeQuotientPush`: the functor induced by `Rp_{Zar,*}`.

## Main results

* `FourierMukai.DirectImageLocalization.isEquivalenceOn_schemeDbCohSupported`: the comparison of
  the categories on the two sites.
* `FourierMukai.DirectImageLocalization.schemeQuotientPush_iff_quotientPush`: the comparison of the
  functors.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.14.

## Tags

Zariski site, étale site, derived direct image, Verdier quotient
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver TopologicalSpace
open FourierMukai.CategoricalPreliminaries FourierMukai.IntegralTransform.Elliptic
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.Mates

namespace FourierMukai.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] pointTopology

/-! ### The categories on the Zariski site -/

section Scheme

variable {Y X : Scheme.{u}} (f : Y ⟶ X)

/-- The derived pullback on the Zariski sites is exact. -/
instance isTriangulated_schemeDerivedPullback :
    (Scheme.Modules.derivedPullback f).IsTriangulated :=
  Stacks.Cohomology.KFlatDerivedPullback.derivedPullback_isTriangulated f.toLRSHom.toShHom

/-- The derived direct image `Rf_{Zar,*} : D(Y_Zar) ⥤ D(X_Zar)`, between the derived categories of
Mathlib's `AlgebraicGeometry.Scheme.Modules`. -/
def schemePush : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  Scheme.Modules.derivedPushforward f

instance instCommShiftSchemePush : (schemePush f).CommShift ℤ :=
  Scheme.Modules.instCommShiftDerivedPushforward f

/-- The derived direct image on the Zariski sites is exact. -/
instance isTriangulated_schemePush : (schemePush f).IsTriangulated :=
  (Scheme.Modules.derivedPullbackPushforwardAdjunction f).isTriangulated_rightAdjoint

/-- The complexes killed by a derived pullback on the Zariski sites form a triangulated
subcategory. -/
private theorem isTriangulated_kernel_schemeDerivedPullback :
    (Scheme.Modules.derivedPullback f).kernel.IsTriangulated :=
  (Functor.isTriangulated_and_isSaturated_kernel _).1

/-- The bounded complexes on the Zariski site of a scheme `X` with coherent cohomology sheaves that
vanish on `X ∖ T`, for a closed subset `T`. -/
def SchemeDbCohSupported (X : Scheme.{u}) (T : Closeds X) :
    ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategoryB.derivedCategoryBBounded (fun F : X.Modules ↦ F.IsCoherent) ⊓
    (Scheme.Modules.derivedPullback (Scheme.Opens.ι (X := X) T.compl)).kernel

/-- The complexes of `SchemeDbCohSupported X T` form a triangulated subcategory. -/
instance isTriangulated_schemeDbCohSupported (X : Scheme.{u}) (T : Closeds X) :
    (SchemeDbCohSupported X T).IsTriangulated := by
  let P : ObjectProperty (DerivedCategory X.Modules) :=
    DerivedCategoryB.derivedCategoryBBounded fun F : X.Modules ↦ F.IsCoherent
  let Q : ObjectProperty (DerivedCategory X.Modules) :=
    (Scheme.Modules.derivedPullback (Scheme.Opens.ι (X := X) T.compl)).kernel
  have : P.IsTriangulated := DerivedCategoryB.derivedCategoryBBounded_isTriangulated _
    (Stacks.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre X)
  have : P.IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (Stacks.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre X)
  have : Q.IsTriangulated := isTriangulated_kernel_schemeDerivedPullback _
  exact inferInstanceAs (P ⊓ Q).IsTriangulated

instance isClosedUnderIsomorphisms_schemeDbCohSupported (X : Scheme.{u}) (T : Closeds X) :
    (SchemeDbCohSupported X T).IsClosedUnderIsomorphisms where
  of_iso {_ _} e h :=
    ⟨(DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (Stacks.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre X)).of_iso e h.1,
      h.2.of_iso ((Scheme.Modules.derivedPullback (Scheme.Opens.ι (X := X) T.compl)).mapIso e.symm)⟩

end Scheme

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The subset of `|X|` that corresponds to a closed subset `T` of a scheme `X`. -/
def closedPts (X : BigFppfOver B S hS) (T : Closeds ((toScheme B S hS).obj X)) :
    Set (Pts (schemeSpace X)) :=
  schemePointsHomeomorph B S hS X ⁻¹' T

theorem isClosed_closedPts (X : BigFppfOver B S hS) (T : Closeds ((toScheme B S hS).obj X)) :
    IsClosed (closedPts X T) :=
  T.isClosed.preimage (schemePointsHomeomorph B S hS X).continuous

/-- The preimage of `T` under a morphism of schemes `f : Y ⟶ X` corresponds to `|f|⁻¹(T)`. -/
theorem closedPts_preimage {Y X : BigFppfOver B S hS} (f : Y ⟶ X)
    (T : Closeds ((toScheme B S hS).obj X)) :
    closedPts Y (T.preimage ((toScheme B S hS).map f).continuous) =
      ptsMap (schemeSpaceMap f) ⁻¹' closedPts X T := by
  refine Set.ext fun x ↦ Iff.of_eq (congrArg (· ∈ T) ?_)
  exact (schemePointsHomeomorph B S hS X).symm_apply_eq.1
    ((schemePointsHomeomorph_symm_naturality B S hS f _).symm.trans
      (congrArg (ptsMap (schemeSpaceMap f)) ((schemePointsHomeomorph B S hS Y).symm_apply_apply x)))

/-- For a Noetherian scheme `X` and a closed subset `T`, the functor `Lε_X^*` restricts to an
equivalence from the bounded complexes with coherent cohomology sheaves on the Zariski site that
vanish on `X ∖ T` to `D^b_{coh,T}(X)`. -/
theorem isEquivalenceOn_schemeDbCohSupported (X : BigFppfOver B S hS)
    [IsNoetherian ((toScheme B S hS).obj X)] (T : Closeds ((toScheme B S hS).obj X)) :
    IsEquivalenceOn (SchemeDbCohSupported ((toScheme B S hS).obj X) T)
      (DbCohSupported (schemeSpace X) (closedPts X T)) (schemeAssociated X) := by
  have hX : IsNoetherianSpace (schemeSpace X) :=
    AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian X
  have h := (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit X).1
  have h' := (isEquivalenceOn_dminusCoh_and_boundedCoh X).2
  have hle := derivedCategoryB_isCoherent_le_isQuasicoherent ((toScheme B S hS).obj X)
  let P : ObjectProperty (DerivedCategory ((toScheme B S hS).obj X).Modules) :=
    DerivedCategoryB.derivedCategoryBBounded fun F ↦ F.IsCoherent
  have : P.IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (Stacks.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre _)
  have := isClosedUnderIsomorphisms_dbCohSupported (schemeSpace X) (closedPts X T)
  refine isEquivalenceOn_of_le h (fun E hE ↦ hle E hE.1.2) (fun E hE ↦ hE.1.1.2) fun E hE ↦ ?_
  have hcoh : coh (schemeSpace X) =
      isCoherent.{u, u} B S hS (schemeSpace X).1 (schemeSpace X).2 :=
    funext fun M ↦ propext (Duality.coh_iff_isCoherent _ M)
  rw [hcoh] at h'
  refine and_congr ((prop_iff_of_isEquivalenceOn (P' := P) h h' (fun E hE ↦ hle E hE.2) hE).trans
    (BaseChange.dbCoh_iff_of_isNoetherian hX _).symm) ?_
  refine (isZero_derivedPullback_iff_supp_subset T.compl E hE).trans ?_
  rw [closedPts, Closeds.coe_compl, compl_compl]

/-! ### The functor on the quotient -/

section Functor

variable {Y X : BigFppfOver B S hS} (f : Y ⟶ X)
  [IsNoetherian ((toScheme B S hS).obj Y)] [IsNoetherian ((toScheme B S hS).obj X)]
  [_root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map f)]
  (T : Closeds ((toScheme B S hS).obj X))

/-- The functor `Rf_{Zar,*}` maps the bounded complexes with coherent cohomology sheaves that vanish
on `Y ∖ |f|⁻¹(T)` to those that vanish on `X ∖ T`, for a proper morphism `f : Y ⟶ X` of Noetherian
schemes: this holds for `Rf_*` on the small étale sites, and `ρ` is an isomorphism. -/
theorem schemeDbCohSupported_derivedPushforward :
    SchemeDbCohSupported _ (T.preimage ((toScheme B S hS).map f).continuous) ≤
      (SchemeDbCohSupported _ T).inverseImage (schemePush ((toScheme B S hS).map f)) := by
  intro E hE
  have hqc := derivedCategoryB_isCoherent_le_isQuasicoherent _ E hE.1.2
  have hpush := isQuasicoherent_derivedPushforward_affineLocal ((toScheme B S hS).map f) ⟨E, hqc⟩
  have := isIso_schemeAssociatedPushMap_app f E hqc
  have := isClosedUnderIsomorphisms_dbCohSupported (schemeSpace X) (closedPts X T)
  have := isClosedUnderIsomorphisms_schemeDbCohSupported ((toScheme B S hS).obj X) T
  refine (prop_iff_of_isEquivalenceOn (P' := SchemeDbCohSupported _ T)
    (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit X).1
    (isEquivalenceOn_schemeDbCohSupported X T)
    (fun E hE ↦ derivedCategoryB_isCoherent_le_isQuasicoherent _ E hE.1.2) hpush).2 ?_
  refine (DbCohSupported _ _).prop_of_iso (asIso ((schemeAssociatedPushMap f).app E)).symm ?_
  refine dbCohSupported_push (schemeSpaceMap f)
    (AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian X)
    ((Examples.Elliptic.isProper_yoneda_map_iff f).2 inferInstance) (isClosed_closedPts X T) _ ?_
  rw [← closedPts_preimage]
  exact (isEquivalenceOn_schemeDbCohSupported Y _).choose E hE

/-- The direct image `Rf_{Zar,*}` on the bounded complexes with coherent cohomology sheaves and
supports. An abbreviation, so that what holds for the restriction of a functor to full subcategories
applies. -/
abbrev schemeSupportedPush :
    (SchemeDbCohSupported _ (T.preimage ((toScheme B S hS).map f).continuous)).FullSubcategory ⥤
      (SchemeDbCohSupported ((toScheme B S hS).obj X) T).FullSubcategory :=
  (SchemeDbCohSupported _ T).lift ((SchemeDbCohSupported _ _).ι ⋙
    schemePush ((toScheme B S hS).map f)) fun E ↦
      schemeDbCohSupported_derivedPushforward f T _ E.property

instance instCommShiftSchemeSupportedPush : (schemeSupportedPush f T).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

instance isTriangulated_schemeSupportedPush : (schemeSupportedPush f T).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- The kernel of `Rf_{Zar,*}` on the bounded complexes with coherent cohomology sheaves that vanish
on `Y ∖ |f|⁻¹(T)`. An abbreviation, so that what holds for the kernel of a functor applies. -/
abbrev schemeSupportedKernel : ObjectProperty (SchemeDbCohSupported _
    (T.preimage ((toScheme B S hS).map f).continuous)).FullSubcategory :=
  (schemeSupportedPush f T).kernel

instance isTriangulated_schemeSupportedKernel : (schemeSupportedKernel f T).IsTriangulated :=
  (Functor.isTriangulated_and_isSaturated_kernel _).1

/-- **Lemma 2.14** (`lem:spaces-unit-sites`), the functor: the functor from the Verdier quotient of
`𝒜_Zar` by the kernel of `Rf_{Zar,*}` to `ℬ_Zar`, for a proper morphism `f : Y ⟶ X` of Noetherian
schemes. It is exact (`isTriangulated_schemeQuotientPush`), and its composite with the quotient
functor is `Rf_{Zar,*}` (`schemeQuotientPushIso`).

Source statement: "Let $p\colon S^\prime \to S$ be a proper morphism of Noetherian schemes and
$T \subseteq |S|$ a closed subset. Denote by $\mathcal{A}_{\textrm{Zar}}$ the full subcategory of
$D_{\operatorname{qc}}(S^\prime_{\textrm{Zar}})$ of bounded complexes with coherent cohomology
sheaves which vanish on $S^\prime \setminus |p|^{-1}(T)$. Likewise, denote by
$\mathcal{B}_{\textrm{Zar}}$ the full subcategory of $D_{\operatorname{qc}}(S_{\textrm{Zar}})$ of
bounded complexes with coherent cohomology sheaves which vanish on $S \setminus T$. Then
$\mathbf{R}p_{\textrm{Zar},\ast}$ induces an exact functor from the Verdier quotient of
$\mathcal{A}_{\textrm{Zar}}$ by its objects $B$ with $\mathbf{R}p_{\textrm{Zar},\ast}B = 0$ to
$\mathcal{B}_{\textrm{Zar}}$." -/
@[paper Lan26m "lem:spaces-unit-sites" "(functor)"]
def schemeQuotientPush : (schemeSupportedKernel f T).verdierQuotient ⥤
    (SchemeDbCohSupported ((toScheme B S hS).obj X) T).FullSubcategory :=
  (schemeSupportedPush f T).liftVerdierQuotient (A := schemeSupportedKernel f T) le_rfl
    (schemeSupportedKernel f T).trW.Q

/-- The composite of the quotient functor and `schemeQuotientPush` is `Rf_{Zar,*}`. -/
def schemeQuotientPushIso : (schemeSupportedKernel f T).trW.Q ⋙ schemeQuotientPush f T ≅
    schemeSupportedPush f T :=
  (schemeSupportedPush f T).liftVerdierQuotientIso _ _

instance instCommShiftSchemeQuotientPush : (schemeQuotientPush f T).CommShift ℤ :=
  Functor.instCommShiftLiftVerdierQuotient _ _ _

/-- The functor `schemeQuotientPush` is exact. -/
instance isTriangulated_schemeQuotientPush : (schemeQuotientPush f T).IsTriangulated :=
  Functor.isTriangulated_liftVerdierQuotient _ _ _

/-! ### The comparison -/

/-- The functor `Lε_X^*` between the categories with supports. -/
private abbrev supportedAssociated {X : BigFppfOver B S hS}
    {P : ObjectProperty (DerivedCategory ((toScheme B S hS).obj X).Modules)}
    {Q : ObjectProperty (D B S hS (schemeSpace X))}
    (h : IsEquivalenceOn P Q (schemeAssociated X)) : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ schemeAssociated X) fun E ↦ h.choose E.obj E.property

omit [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj X)]
  [AlgebraicGeometry.IsProper ((toScheme B S hS).map f)] in
include T in
/-- The functor `Lε_Y^*` restricts to an equivalence from `𝒜_Zar` to `D^b_{coh,|f|⁻¹(T)}(Y)`. -/
private theorem isEquivalenceOn_preimage :
    IsEquivalenceOn (SchemeDbCohSupported _ (T.preimage ((toScheme B S hS).map f).continuous))
      (DbCohSupported (schemeSpace Y) (ptsMap (schemeSpaceMap f) ⁻¹' closedPts X T))
      (schemeAssociated Y) :=
  closedPts_preimage f T ▸ isEquivalenceOn_schemeDbCohSupported Y _

/-- **Lemma 2.14** (`lem:spaces-unit-sites`): for a proper morphism `f : Y ⟶ X` of Noetherian
schemes and a closed subset `T`, the functor induced by `Rf_{Zar,*}` on the Verdier quotient is
full, faithful, essentially surjective, or has dense image, if and only if `Φ^T_f` has the same
property.

Source statement: "This functor is full, faithful, essentially surjective, or has dense image (see
[Definition 3.2]) if, and only if, $\Phi^T_p$ has the same property." -/
@[paper Lan26m "lem:spaces-unit-sites"]
theorem schemeQuotientPush_iff_quotientPush :
    let Φ := quotientPush (schemeSpaceMap f) (AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian X)
      ((Examples.Elliptic.isProper_yoneda_map_iff f).2 inferInstance) (isClosed_closedPts X T)
    ((schemeQuotientPush f T).Full ↔ Φ.Full) ∧ ((schemeQuotientPush f T).Faithful ↔ Φ.Faithful) ∧
      ((schemeQuotientPush f T).EssSurj ↔ Φ.EssSurj) ∧
      ((schemeQuotientPush f T).HasRetractDenseImage ↔ Φ.HasRetractDenseImage) := by
  intro Φ
  have hX : IsNoetherianSpace (schemeSpace X) :=
    AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian X
  have hf : IsProperHom (schemeSpaceMap f) :=
    (Examples.Elliptic.isProper_yoneda_map_iff f).2 inferInstance
  have hY := isEquivalenceOn_preimage f T
  have hX' := isEquivalenceOn_schemeDbCohSupported X T
  let G := supportedAssociated hY
  let H := supportedAssociated hX'
  have : G.IsEquivalence := hY.choose_spec
  have : H.IsEquivalence := hX'.choose_spec
  let : G.CommShift ℤ := ObjectProperty.commShiftLift _ _ _
  have : G.IsTriangulated := ObjectProperty.isTriangulated_lift _ _ _
  have hqc (E : (SchemeDbCohSupported _
      (T.preimage ((toScheme B S hS).map f).continuous)).FullSubcategory) :=
    derivedCategoryB_isCoherent_le_isQuasicoherent _ E.obj E.property.1.2
  have hρ (E) := isIso_schemeAssociatedPushMap_app f _ (hqc E)
  let α : schemeSupportedPush f T ⋙ H ≅
      G ⋙ supportedPush (schemeSpaceMap f) hX hf (isClosed_closedPts X T) :=
    NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _
      (@asIso _ _ _ _ ((schemeAssociatedPushMap f).app E.obj) (hρ E)))
      fun φ ↦ ObjectProperty.hom_ext _ ((schemeAssociatedPushMap f).naturality φ.hom)
  have hker : schemeSupportedKernel f T =
      (supportedKernel (schemeSpaceMap f) (closedPts X T)).inverseImage G :=
    (Functor.kernel_eq_inverseImage_kernel_of_iso α).trans
      (congrArg (·.inverseImage G) (kernel_supportedPush _ hX hf (isClosed_closedPts X T)))
  obtain ⟨E, _, -, ⟨β⟩⟩ := G.exists_isEquivalence_liftVerdierQuotient_iso hker
    (schemeSupportedPush f T) (supportedPush (schemeSpaceMap f) hX hf (isClosed_closedPts X T)) H α
    le_rfl (kernel_supportedPush _ hX hf (isClosed_closedPts X T)).ge
    (schemeSupportedKernel f T).trW.Q (toSupportedQuotient (schemeSpaceMap f) (closedPts X T))
  exact Functor.full_and_faithful_and_essSurj_and_hasRetractDenseImage_iff E H β

end Functor

end FourierMukai.DirectImageLocalization

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.Basic
public import FourierMukai.DirectImageLocalization.ZariskiSite.Defs
public import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.RetractDense
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientEquivalence
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.BoundedCoherent

/-!
# The direct image on a Verdier quotient, on the Zariski sites

Let `p : S' ⟶ S` be a proper morphism of Noetherian schemes and `T ⊆ |S|` a closed subset. The
functor `Φ^T_p`, induced by `Rp_*` on the Verdier quotient of `D^b_{coh,|p|⁻¹(T)}(S')` by the kernel
of `Rp_*`, may be formed on the Zariski sites or on the small étale sites. The two functors
correspond to each other under equivalences of their sources and targets.

## Main results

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

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Functor

variable {Y X : BigFppfOver B S hS} (f : Y ⟶ X)
  [IsNoetherian ((toScheme B S hS).obj Y)] [IsNoetherian ((toScheme B S hS).obj X)]
  [_root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map f)]
  (T : Closeds ((toScheme B S hS).obj X))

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

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentPushforwardCriteria/ClosedImmersionCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.PropertiesOfSchemes.CoherentTFAE.Local
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic

/-!
# Coherence of a direct image along a closed immersion

Let `f : Z ⟶ X` be an affine morphism of schemes and `G` a quasi-coherent `𝒪_Z`-module.

## Main results

* `DCAG.AlgebraicGeometry.ClosedImmersionCoherence.isFiniteType_of_isFiniteType_pushforward`: `G` is
  of finite type if `f_* G` is.
* `DCAG.AlgebraicGeometry.ClosedImmersionCoherence.isCoherent_pushforward_iff`: for a closed
  immersion of locally Noetherian schemes, `f_* G` is coherent if and only if `G` is.

## References

* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 087T](https://stacks.math.columbia.edu/tag/087T)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.CoherenceCriteria

universe u

namespace DCAG.AlgebraicGeometry.ClosedImmersionCoherence

/-- For an isomorphism of schemes `e`, restriction along `e⁻¹` is the direct image along `e`. -/
noncomputable def restrictIsoPushforward {Y Z : Scheme.{u}} (e : Y ≅ Z) :
    Scheme.Modules.restrictFunctor e.inv ≅ Scheme.Modules.pushforward e.hom :=
  haveI : IsOpenImmersion e.inv := IsOpenImmersion.of_isIso e.inv
  haveI : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
  let hFG : Scheme.Modules.pushforward e.hom ⋙ Scheme.Modules.pushforward e.inv ≅ 𝟭 _ :=
    Scheme.Modules.pushforwardComp e.hom e.inv ≪≫
      Scheme.Modules.pushforwardCongr e.hom_inv_id ≪≫ Scheme.Modules.pushforwardId Y
  let hGR : Scheme.Modules.pushforward e.inv ⋙ Scheme.Modules.restrictFunctor e.inv ≅ 𝟭 _ :=
    Scheme.Modules.restrictFunctorAdjCounitIso e.inv
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight hFG.symm (Scheme.Modules.restrictFunctor e.inv) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.pushforward e.hom) hGR ≪≫
    Functor.rightUnitor _

/-- Let `f : Z ⟶ X` be a morphism and `V` an affine open of `X` whose preimage is affine.  Under the
isomorphisms of `V` and `f⁻¹(V)` with spectra, `f ∣_ V` is `Spec.map (f.app V)`. -/
theorem isoSpec_comp_morphismRestrict {Z X : Scheme.{u}} (f : Z ⟶ X) {V : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V)) :
    hW.isoSpec.hom ≫ Spec.map (f.app V) = (f ∣_ V) ≫ hV.isoSpec.hom := by
  have key := IsAffineOpen.SpecMap_appLE_fromSpec f hV hW (le_refl (f ⁻¹ᵁ V))
  simp only [IsAffineOpen.fromSpec, Category.assoc] at key
  rw [← morphismRestrict_ι f V] at key
  have key2 : Spec.map (f.appLE V (f ⁻¹ᵁ V) (le_refl _)) ≫ hV.isoSpec.inv =
      hW.isoSpec.inv ≫ (f ∣_ V) := by
    refine (cancel_mono V.ι).mp ?_
    simpa only [Category.assoc] using key
  rw [Scheme.Hom.app_eq_appLE, ← Iso.eq_inv_comp, ← Category.assoc, ← key2, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Let `V` be an affine open of `X` whose preimage under `f : Z ⟶ X` is affine.  On the spectrum of
`Γ(X, V)`, the module `f_* G` is the direct image of `G|_{f⁻¹(V)}` along `Spec.map (f.app V)`. -/
noncomputable def specRestrictPushforwardIso {Z X : Scheme.{u}} (f : Z ⟶ X) (G : Z.Modules)
    {V : X.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V)) :
    specRestrict ((Scheme.Modules.pushforward f).obj G) hV ≅
      (Scheme.Modules.pushforward (Spec.map (f.app V))).obj (specRestrict G hW) :=
  haveI : IsOpenImmersion hV.isoSpec.inv := IsOpenImmersion.of_isIso _
  haveI : IsOpenImmersion hW.isoSpec.inv := IsOpenImmersion.of_isIso _
  let A := (Scheme.Modules.restrictFunctor hV.isoSpec.inv).mapIso
      ((AffinePushforward.restrictPushforwardIso f V).app G) ≪≫
    (restrictIsoPushforward hV.isoSpec).app _ ≪≫
    (Scheme.Modules.pushforwardComp (f ∣_ V) hV.isoSpec.hom).app _
  let B := (Scheme.Modules.pushforward (Spec.map (f.app V))).mapIso
      ((restrictIsoPushforward hW.isoSpec).app (G.restrict (f ⁻¹ᵁ V).ι)) ≪≫
    (Scheme.Modules.pushforwardComp hW.isoSpec.hom (Spec.map (f.app V))).app _ ≪≫
    (Scheme.Modules.pushforwardCongr (isoSpec_comp_morphismRestrict f hV hW)).app _
  A ≪≫ B.symm

/-- Let `V` be an affine open of `X` whose preimage under `f : Z ⟶ X` is affine. The `Γ(X,
V)`-module of sections of `f_* G` on `V` is the module of sections of `G` on `f⁻¹(V)`, with scalars
restricted along `f.app V`. -/
private noncomputable def specModulePushforwardIso {Z X : Scheme.{u}} (f : Z ⟶ X) (G : Z.Modules)
    {V : X.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V)) :
    specModule ((Scheme.Modules.pushforward f).obj G) hV ≅
      (ModuleCat.restrictScalars (f.app V).hom).obj (specModule G hW) :=
  moduleSpecΓFunctor.mapIso (specRestrictPushforwardIso f G hV hW) ≪≫
    (Descent.pushforwardSpecΓIso (f.app V)).app (specRestrict G hW)

/-- A quasi-coherent module is of finite type if its direct image along an affine morphism is of
finite type. -/
theorem isFiniteType_of_isFiniteType_pushforward {Z X : Scheme.{u}}
    (f : Z ⟶ X) [IsAffineHom f] (G : Z.Modules) [G.IsQuasicoherent]
    [((Scheme.Modules.pushforward f).obj G).IsFiniteType] : G.IsFiniteType := by
  refine isFiniteType_of_cover_isFiniteTildeOn G (fun V : X.affineOpens ↦ f ⁻¹ᵁ (V : X.Opens))
    (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top X)) (fun V ↦ V.2.preimage f) fun V ↦ ?_
  refine isFiniteTildeOn_of_finite_specModule G _ (V.2.preimage f) ?_
  have := CoherentFinite.finite_specModule ((Scheme.Modules.pushforward f).obj G) V.2
  have := Module.Finite.equiv (specModulePushforwardIso f G V.2 (V.2.preimage f)).toLinearEquiv
  exact Dualizing.finite_of_restrictScalars_finite (f.app (V : X.Opens)).hom _

/-- A quasi-coherent module on a locally Noetherian scheme is coherent if its direct image along an
affine morphism is coherent. -/
theorem isCoherent_of_isCoherent_pushforward {Z X : Scheme.{u}}
    [IsLocallyNoetherian Z] (f : Z ⟶ X) [IsAffineHom f] (G : Z.Modules) [G.IsQuasicoherent]
    (h : ((Scheme.Modules.pushforward f).obj G).IsCoherent) : G.IsCoherent := by
  have := (isQuasicoherent_isFiniteType_of_isCoherent ((Scheme.Modules.pushforward f).obj G)).2
  have := isFiniteType_of_isFiniteType_pushforward f G
  exact isCoherent_of_isQuasicoherent_of_isFiniteType G

/-- Let `f : Z ⟶ X` be a closed immersion of locally Noetherian schemes and `G` a quasi-coherent
`𝒪_Z`-module.  Then `f_* G` is coherent if and only if `G` is coherent. -/
theorem isCoherent_pushforward_iff {Z X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Z] (f : Z ⟶ X) [IsClosedImmersion f] (G : Z.Modules)
    [G.IsQuasicoherent] :
    ((Scheme.Modules.pushforward f).obj G).IsCoherent ↔ G.IsCoherent := by
  refine ⟨isCoherent_of_isCoherent_pushforward f G, fun _ ↦ ?_⟩
  have := (isQuasicoherent_isFiniteType_of_isCoherent G).2
  have := FiniteDirectImageCoherent.isFiniteType_pushforward_of_isFinite f G
  exact isCoherent_of_isQuasicoherent_of_isFiniteType _

end DCAG.AlgebraicGeometry.ClosedImmersionCoherence

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/IndQuasiAffineFpqcEffective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Descent.DescendingTypesOfMorphismsGeneralBase
public import SchemeTheory.Descent.DescentDatumLegsPreimage
public import SchemeTheory.Descent.DescentDatumResidueInvariants
public import SchemeTheory.Descent.LocalOnSourceTopologies.CanonicalDatum
public import SchemeTheory.Descent.RestrictOpenDescended
public import SchemeTheory.Descent.Scheme.SingleMorphism
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine.Coproducts
import SchemeTheory.Descent.OpenSubsetFpqc
import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Basic
import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange

/-!
# Fpqc descent for ind-quasi-affine morphisms

## Main results

* `AlgebraicGeometry.DescentData.isFamilyEffective_of_forall_isIndQuasiAffineHom_of_anyIndex`: a
  descent datum on ind-quasi-affine schemes over the members of an fpqc covering is effective.

## References

* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
* [Stacks Project, Tag 0AP7](https://stacks.math.columbia.edu/tag/0AP7)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry

namespace DescentDatum

/-- Let `E` be an invariant intersection of quasi-compact opens of `V` and `W ⊆ E` an invariant
open. The image of `W` in the spectrum of the functions on `E` is the preimage of an open of the
spectrum of the invariants. -/
private theorem exists_opens_descentInvariants {S X : Scheme.{u}} {f : X ⟶ S}
    (D : DescentDatum f) [IsAffine S] [IsAffine X] [Flat f] [Surjective f]
    [IsIndQuasiAffineHom D.over.hom] [IsIndQuasiAffine D.over.left]
    [QuasiSeparatedSpace D.over.left]
    (E : Set D.over.left) [Algebra ↥Γ(S, ⊤) ↥Γ(X, ⊤)]
    [Algebra ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    [Algebra ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    [IsScalarTower ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop)
    (hRC : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      (D.over.hom ≫ f).appTop ≫ D.over.left.topToSubset E)
    (hAC : CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      D.over.hom.appTop ≫ D.over.left.topToSubset E)
    {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
    (hU : ∀ i, IsCompact (U i : Set D.over.left)) (hE : E = ⋂ i, (U i : Set D.over.left))
    (hEinv : D.IsTransitionInvariantSet E) (W : D.over.left.Opens)
    (hWinv : D.IsTransitionInvariant W) (hWE : (W : Set D.over.left) ⊆ E) :
    ∃ W₀ : (Spec (CommRingCat.of ↥(ModuleCat.descentInvariants ↥Γ(S, ⊤) ↥Γ(X, ⊤)
          ↥(D.over.left.sectionsRingOnSubset E) (D.descentAlgebraTransition E hRA hRC hAC U hU hE
            (D.subset_preimage_transitionPullbackIso_hom E hEinv)
            (D.subset_preimage_transitionPullbackIso_inv E hEinv))))).Opens,
      ((Spec.map (CommRingCat.ofHom (algebraMap (ModuleCat.descentInvariants ↥Γ(S, ⊤) ↥Γ(X, ⊤)
          ↥(D.over.left.sectionsRingOnSubset E) (D.descentAlgebraTransition E hRA hRC hAC U hU hE
            (D.subset_preimage_transitionPullbackIso_hom E hEinv)
            (D.subset_preimage_transitionPullbackIso_inv E hEinv)))
          ↥(D.over.left.sectionsRingOnSubset E))) ⁻¹ᵁ W₀ :
          (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E))).Opens) :
          Set (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E)))) =
        subsetΓSpecImage D.over.left E (W : Set D.over.left) := by
  have hff : Module.FaithfullyFlat ↥Γ(S, ⊤) ↥Γ(X, ⊤) :=
    faithfullyFlat_of_algebraMap_eq_appTop f hRA
  have h₁ := D.subset_preimage_transitionPullbackIso_hom E hEinv
  have h₂ := D.subset_preimage_transitionPullbackIso_inv E hEinv
  obtain ⟨Q₃, i₃, j₃, Λ, Λ', hQ₃, hΛ₁, hΛ₂, hΛ₁', hΛ₂', hcoc⟩ :=
    D.exists_cocycleDiagram_descentAlgebraTransition E hRA U hU hE h₁ h₂
  have hpush := D.isPushout_descentInvariants_of_invariantSet E hRA hRC hAC U hU hE hEinv
    (D.unitCoassoc_descentAlgebraTransition E hRA hRC hAC U hU hE _ _
      hQ₃ hΛ₁ hΛ₂ hΛ₁' hΛ₂' hcoc)
  obtain ⟨W₀, hW₀, -⟩ := ModuleCat.existsUnique_opens_preimage_eq_descentInvariants
    (D.isPushout_algebraMap_transitionSource E hRA hRC U hU hE)
    (D.isPushout_algebraMap_transitionTarget E hRA hRC U hU hE) (D.transitionSectionsIso E h₁ h₂)
    (D.algebraMap_comp_transitionSectionsIso_hom E hAC _ _)
    (D.transitionSectionsIso_hom_eq_algebraMap_comp E hAC _ _)
    hpush (subsetΓSpecOpens D.over.left U hU E (W : Set D.over.left) hE hWE W.isOpen)
    (preimage_specMap_legs_subsetΓSpecImage D E U hU hE hEinv W hWinv hWE)
  exact ⟨W₀, TopologicalSpace.Opens.ext_iff.mp hW₀⟩

/-- Let `g : T' ⟶ T` be a flat surjective morphism of affine schemes. Then every descent datum
relative to `g` on a scheme that is ind-quasi-affine over `T'` is effective. -/
theorem isEffective_of_isIndQuasiAffineHom {T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    (g : T' ⟶ T) (hsurj : Surjective g) (hflat : Flat g) (D : DescentDatum g)
    (hiqa : IsIndQuasiAffineHom (D.obj ()).hom) :
    DescentData.IsEffective D := by
  have : IsIndQuasiAffineHom D.over.hom := hiqa
  refine isEffective_of_forall_exists_restrictOpen D fun v ↦ ?_
  obtain ⟨W, E, I, hI, U, hWinv, hU, hEeq, hEinv, hv, hWE, -⟩ :=
    D.exists_mem_isTransitionInvariant_subsetΓSpecOpens v
  have _ := hI
  refine ⟨W, hWinv, hv, ?_⟩
  let _instRA : Algebra ↥Γ(T, ⊤) ↥Γ(T', ⊤) := g.appTop.hom.toAlgebra
  let _instAC : Algebra ↥Γ(T', ⊤) ↥(D.over.left.sectionsRingOnSubset E) :=
    (D.over.hom.appTop ≫ D.over.left.topToSubset E).hom.toAlgebra
  let _instRC : Algebra ↥Γ(T, ⊤) ↥(D.over.left.sectionsRingOnSubset E) :=
    ((D.over.hom ≫ g).appTop ≫ D.over.left.topToSubset E).hom.toAlgebra
  have hRA : CommRingCat.ofHom (algebraMap ↥Γ(T, ⊤) ↥Γ(T', ⊤)) = g.appTop := rfl
  have hAC : CommRingCat.ofHom (algebraMap ↥Γ(T', ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      D.over.hom.appTop ≫ D.over.left.topToSubset E := rfl
  have hRC : CommRingCat.ofHom (algebraMap ↥Γ(T, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      (D.over.hom ≫ g).appTop ≫ D.over.left.topToSubset E := rfl
  have hst : IsScalarTower ↥Γ(T, ⊤) ↥Γ(T', ⊤) ↥(D.over.left.sectionsRingOnSubset E) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom
      (by rw [Scheme.Hom.comp_appTop, Category.assoc] : (D.over.hom ≫ g).appTop ≫
        D.over.left.topToSubset E = g.appTop ≫ D.over.hom.appTop ≫ D.over.left.topToSubset E))
  clear_value _instRA _instAC _instRC
  have hiqa : IsIndQuasiAffine D.over.left := isIndQuasiAffine_of_isIndQuasiAffineHom_hom D.over
  have hqs : QuasiSeparatedSpace D.over.left :=
    quasiSeparatedSpace_of_isIndQuasiAffineHom_hom D.over
  obtain ⟨W₀, hW₀⟩ := D.exists_opens_descentInvariants E hRA hRC hAC U hU hEeq hEinv W hWinv hWE
  exact isEffective_restrictOpen_descentInvariants D E W hWinv hWE _ _ U hU hEeq hRC hRA hAC W₀ hW₀

end DescentDatum

namespace DescentData

/-- **Gabber.** Let `{X i ⟶ S}` be an fpqc covering, indexed in any universe. Then every descent
datum `(V i, φ i j)` with `V i ⟶ X i` ind-quasi-affine is effective. -/
@[stacks 0APK]
theorem isFamilyEffective_of_forall_isIndQuasiAffineHom_of_anyIndex {ι : Type v} {S : Scheme.{u}}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData f) (hP : ∀ i, IsIndQuasiAffineHom (D.obj i).hom) :
    D.IsFamilyEffective :=
  isFamilyEffective_fpqc_of_forall_affine (P := @IsIndQuasiAffineHom)
    (fun a ha ↦ isIndQuasiAffineHom_sigmaMap a ha)
    (fun a hsurj hflat E hPE ↦
      DescentDatum.isEffective_of_isIndQuasiAffineHom a hsurj hflat E hPE)
    f hf D hP

/-- Let `{X i ⟶ S}` be an fpqc covering of an affine scheme. Then every descent datum `(V i, φ i j)`
with `V i ⟶ X i` ind-quasi-affine is effective. -/
@[stacks 0APK "affine base"]
theorem isFamilyEffective_of_forall_isIndQuasiAffineHom {ι : Type u} {S : Scheme.{u}} [IsAffine S]
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData f) (hP : ∀ i, IsIndQuasiAffineHom (D.obj i).hom) :
    D.IsFamilyEffective :=
  isFamilyEffective_of_forall_isIndQuasiAffineHom_of_anyIndex f hf D hP

end DescentData

end AlgebraicGeometry

end

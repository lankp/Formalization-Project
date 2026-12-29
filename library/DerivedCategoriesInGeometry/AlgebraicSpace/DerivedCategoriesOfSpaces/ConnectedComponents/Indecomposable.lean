/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.InvertibleModuleTriviality
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.ProperGeometricallyConnectedGlobalFunctions
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ConnectedComponents.Decomposition
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffinePushforwardPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedChow.StructureSheafPushforwardSingle
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.LinearForm
public import Preliminaries.DerivedCategories.Sup
public import Preliminaries.DerivedCategories.TopCohomology
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.FieldObjectDivision
public import TriangulatedCategories.OrthogonalDecomposition.Indecomposable
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.AffineCharts
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic

/-!
# The derived category of a connected Noetherian algebraic space is indecomposable

Let $X$ be a Noetherian algebraic space such that $|X|$ is nonempty and connected.  Then
$D^b_{\mathrm{coh}}(X)$ has no orthogonal decomposition with two nonzero members.  The structure
sheaf and the objects $\mathbf{R}(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ of the closed
points $x$ are indecomposable, there is a nonzero morphism from the first to each of the others, and
every nonzero object of $D^b_{\mathrm{coh}}(X)$ has a nonzero morphism to a shift of one of the
latter.

## Main results

In the namespace `DCAG.AlgebraicSpace`:

* `isIndecomposable_dbCoh`: [Lan26k, Lemma 6.9 (4)].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 6.9.
* [Stacks] The Stacks Project, Tags 04CJ, 07TZ, 0H1R and 0H1U.

## Tags

algebraic space, connected, derived category, indecomposable, residue field
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space DCAG.RelativelyQuasiPerfect

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-! ### The structure sheaf -/

/-- If $|X|$ is connected, then the only idempotent endomorphisms of $\mathcal{O}_X$ are $0$ and
$1$.  The endomorphism ring is $\Gamma(X, \mathcal{O}_X)$, and an idempotent global function
determines an open and closed subset of $|X|$. -/
theorem eq_zero_or_eq_id_of_comp_self (hX : ConnectedPoints B S hS X.1)
    (e : structureModule X ⟶ structureModule X) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 _ := by
  let φ := unitEndRingEquivGlobalFunctions B S hS X.1 X.2
  let e' : End (structureModule X) := End.of e
  have he' : IsIdempotentElem e' := End.homEquiv.injective he
  refine (isIdempotentElem_eq_zero_or_one_of_connectedPoints B S hS X.1 X.2 hX (φ e')
    (he'.map φ)).imp (fun h ↦ ?_) fun h ↦ ?_
  · exact congrArg End.asHom (φ.injective (h.trans (map_zero φ).symm))
  · exact congrArg End.asHom (φ.injective (h.trans (map_one φ).symm))

/-! ### Quasi-coherent modules on the spectrum of a field -/

/-- Let $U$ be an affine scheme whose ring of functions is a field.  A nonzero quasi-coherent module
on the algebraic space represented by $U$ has a nonzero morphism to the structure sheaf: a nonzero
vector space has a nonzero linear form. -/
theorem exists_ne_zero_of_isField (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (hR : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    (N : Space.Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hN : N.IsQuasicoherentOnSite) (h0 : ¬IsZero N) :
    ∃ g : N ⟶ structureModule ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩, g ≠ 0 := by
  have := isIso_representedAffineAssociatedAdjunction_counit_app B S hS N hN
  obtain ⟨V, ⟨ε⟩⟩ : (representedAffineAssociated B S hS U).essImage N :=
    ⟨_, ⟨asIso ((representedAffineAssociatedAdjunction B S hS U).counit.app N)⟩⟩
  obtain ⟨l, hl⟩ := ModuleCat.exists_hom_ne_zero_of_isField hR fun h ↦
    h0 (((representedAffineAssociated B S hS U).map_isZero h).of_iso ε.symm)
  refine ⟨ε.inv ≫ (representedAffineAssociated B S hS U).map l ≫
    (representedAffineAssociatedObjUnitIso B S hS U).hom, fun h ↦ hl ?_⟩
  rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h
  exact (representedAffineAssociatedFullyFaithful B S hS U).map_injective
    (h.trans (Functor.map_zero _ _ _).symm)

/-- A nonzero quasi-coherent module on the spectrum of a field has a nonzero morphism to the
structure sheaf. -/
theorem exists_ne_zero_of_isQuasicoherentOnSite (x : Representative X)
    (N : Space.Modules.{u, u} B S hS x.space.1 x.space.2) (hN : N.IsQuasicoherentOnSite)
    (h0 : ¬IsZero N) : ∃ g : N ⟶ structureModule x.space, g ≠ 0 :=
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (x.siteObject B S hS X.1)) :=
    isAffine_toScheme_obj_siteObject B S hS x
  exists_ne_zero_of_isField (x.siteObject B S hS X.1)
    (AlgebraicGeometry.isField_sections_of_isoSpecField x.carrier (Iso.refl _)) N hN h0

/-- The point space of the spectrum of a field is connected. -/
theorem connectedPoints_space (x : Representative X) : ConnectedPoints B S hS x.space.1 := by
  let U : BigFppfOver B S hS := x.siteObject B S hS X.1
  let e := schemePointsHomeomorph B S hS U
  have : ConnectedSpace ((BigFppfOver.toScheme B S hS).obj U) :=
    inferInstanceAs (ConnectedSpace (Spec (.of x.carrier)))
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-! ### The objects of the closed points -/

/-- The $\mathcal{O}_X$-module `M` placed in degree `n`, as an object of $D(X)$.  An abbreviation,
so that a morphism induced by an isomorphism of modules is an isomorphism. -/
abbrev singleModule (M : Space.Modules.{u, u} B S hS X.1 X.2) (n : ℤ) : D B S hS X :=
  (DerivedCategory.singleFunctor
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) n).obj M

/-- The object $\mathbf{R}i_*\mathcal{O}_Z$ is the module $i_*\mathcal{O}_Z$ placed in degree zero,
for a closed immersion $i \colon Z \to X$. -/
def pushUnitIso {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom) :
    (push i).obj (structureDerived Z) ≅
      singleModule ((modulePushforward B S hS i).obj (structureModule Z)) 0 :=
  derivedModulePushforwardStructureModuleIso B S hS i (isAffineHom_of_isClosedImmersion B S hS _ hi)

/-- There is a nonzero morphism $\mathcal{O}_X \to i_*\mathcal{O}_Z$ in the derived category, for a
closed immersion $i \colon Z \to X$ with $Z$ nonempty: it corresponds to the isomorphism
$\mathbf{L}i^*\mathcal{O}_X \cong \mathcal{O}_Z$. -/
theorem exists_hom_structureDerived_ne_zero {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (z : Pts Z) :
    ∃ f : structureDerived X ⟶ singleModule
      ((modulePushforward B S hS i).obj (structureModule Z)) 0,
      f ≠ 0 := by
  have h0 : (smallEtaleDerivedPullbackUnitIso B S hS i).hom ≠ 0 := fun h ↦
    not_isZero_unit_of_nonempty_points B S hS Z ⟨z⟩ <|
    .of_full_of_faithful_of_isZero (DerivedCategory.singleFunctor
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)) 0) _ <|
        (IsZero.iff_id_eq_zero (structureDerived Z)).2 <| by
          rw [← (smallEtaleDerivedPullbackUnitIso B S hS i).inv_hom_id, h, comp_zero]
  have : (pull i).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS i
  refine ⟨(pullPushAdj i).homEquiv _ _ (smallEtaleDerivedPullbackUnitIso B S hS i).hom ≫
    (pushUnitIso i hi).hom,
    fun h ↦ h0 (((pullPushAdj i).homEquiv _ _).injective ?_)⟩
  exact ((Preadditive.IsIso.comp_right_eq_zero _ _).1 h).trans
    ((pullPushAdj i).homAddEquiv_zero _ _).symm

/-- The object $\mathbf{R}i_*\mathcal{O}_{\operatorname{Spec}(\kappa)}$ of a closed point of a
Noetherian algebraic space lies in $D^b_{\mathrm{coh}}(X)$. -/
theorem dbCoh_push_structureDerived (x : Representative X) (hx : IsClosedImmersion B S hS x.hom.hom)
    (hX : IsNoetherianSpace X) :
    DbCoh X ((push x.hom).obj (structureDerived x.space)) :=
  ⟨Perfectness.dbqc_push_representative_structureDerived hX.2.1 x,
    isPseudoCoherent_of_iso (pushUnitIso x.hom hx).symm
      (isPseudoCoherent_single_structureSheafPushforward B S hS B.contains_terminal hX x.hom hx)⟩

/-! ### Indecomposability -/

/-- A nonzero object $F$ of $D^b_{\mathrm{coh}}(X)$, for a Noetherian algebraic space $X$, has a
nonzero morphism to a shift of $i_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ for a closed point
$x$, with its closed immersion $i \colon \operatorname{Spec}(\kappa(x)) \to X$.

Let $b = \sup(F)$.  The point $x$ is a closed point of the support of $\mathcal{H}^b(F)$, and the
morphism is given by a nonzero linear form on the vector space $i^*\mathcal{H}^b(F)$. -/
theorem exists_hom_singleFunctor_ne_zero (hX : IsNoetherianSpace X) {F : D B S hS X}
    (hF : DbCoh X F) (h0 : ¬IsZero F) :
    ∃ (x : Representative X) (_ : IsClosedImmersion B S hS x.hom.hom) (b : ℤ)
      (f : F ⟶ singleModule ((modulePushforward B S hS x.hom).obj (structureModule x.space)) b),
        f ≠ 0 := by
  have hm : DerivedCategory.TStructure.t.minus F := by
    obtain ⟨n, hn⟩ := hF.1.1.2
    exact ⟨n, (DerivedCategory.isLE_iff F n).2 fun i hi ↦ hn i hi⟩
  let H : Space.Modules.{u, u} B S hS X.1 X.2 := (DerivedCategory.homologyFunctor
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) F.sup).obj F
  have hH : ¬IsZero H := DerivedCategory.not_isZero_homology_sup h0 hm
  have hc := ((BaseChange.dbCoh_iff_of_isNoetherian hX F).1 hF).2 F.sup
  have hft : SheafOfModules.IsFiniteTypeOnSite H :=
    @isFiniteTypeOnSite_of_isCoherentOnSite B S hS X H hc.2
  obtain ⟨p, hp, hpc⟩ := exists_isClosedPt_of_isClosed hX
    (isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.2 H)
    (Set.nonempty_iff_ne_empty.2 fun h ↦
      hH ((supportOfSheaf_eq_empty_iff_isZero B S hS X H).1 h))
  obtain ⟨x, hxp, hx⟩ := BaseChange.exists_representative_isClosedImmersion B S hS hX p hpc
  have hN : ¬IsZero ((modulePullback B S hS x.hom).obj H) := fun h ↦ by
    have h := (supportOfSheaf_eq_empty_iff_isZero B S hS x.space _).2 h
    rw [supportOfSheaf_modulePullback_eq B S hS x.hom H (hF.1.2 F.sup) hft] at h
    obtain ⟨q⟩ := (connectedPoints_space x).toNonempty
    exact Set.eq_empty_iff_forall_notMem.1 h q
      (show ptsMap x.hom q ∈ _ from (BaseChange.ptsMap_hom_eq x q).trans hxp ▸ hp)
  obtain ⟨g, hg⟩ := exists_ne_zero_of_isQuasicoherentOnSite x _
    (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS x.hom H (hF.1.2 F.sup)) hN
  have := DerivedCategory.isLE_sup h0 hm
  have := modulePullback_additive x.hom
  let g' : H ⟶ (modulePushforward B S hS x.hom).obj (structureModule x.space) :=
    (modulePullbackAdjunction B S hS x.hom).homEquiv _ _ g
  have hg' : g' ≠ 0 := fun h ↦ hg <|
    ((modulePullbackAdjunction B S hS x.hom).homEquiv _ _).injective <|
      h.trans ((modulePullbackAdjunction B S hS x.hom).homAddEquiv_zero _ _).symm
  obtain ⟨f, hf⟩ := DerivedCategory.exists_ne_zero_of_homology F F.sup g' hg'
  exact ⟨x, hx, F.sup, f, hf⟩

/-- A module that is not zero and has no idempotent endomorphisms other than $0$ and $1$ gives an
indecomposable object of $D^b_{\mathrm{coh}}(X)$, when placed in degree zero. -/
theorem indecomposable_singleFunctor (M : Space.Modules.{u, u} B S hS X.1 X.2)
    (hM : DbCoh X (singleModule M 0)) (h0 : ¬IsZero M)
    (h : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) :
    Indecomposable (⟨_, hM⟩ : (DbCoh X).FullSubcategory) := by
  let G := DerivedCategory.singleFunctor
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) 0
  refine indecomposable_of_forall_isIdempotentElem
    (fun hz ↦ h0 (.of_full_of_faithful_of_isZero G _ ((DbCoh X).ι.map_isZero hz))) ?_
  exact ((DbCoh X).ι.forall_isIdempotentElem_map_iff _).1
    ((G.forall_isIdempotentElem_map_iff M).2 h)

/-- For a closed immersion $i \colon Z \to X$ with $|Z|$ connected, the object $i_*\mathcal{O}_Z$ of
$D^b_{\mathrm{coh}}(X)$ is indecomposable: its endomorphisms are those of $\mathcal{O}_Z$. For the
closed immersion $i_x \colon \operatorname{Spec}(\kappa(x)) \to X$ of a closed point this is
$\operatorname{End}((i_x)_*\mathcal{O}) =
\operatorname{End}(\mathcal{O}_{\operatorname{Spec}(\kappa(x))}) = \kappa(x)$, of which only the
idempotents are used. -/
theorem indecomposable_modulePushforward {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (hZc : ConnectedPoints B S hS Z.1)
    (h : DbCoh X (singleModule ((modulePushforward B S hS i).obj (structureModule Z)) 0)) :
    Indecomposable (⟨_, h⟩ : (DbCoh X).FullSubcategory) := by
  obtain ⟨z⟩ := hZc.toNonempty
  have := (fullyFaithfulModulePushforward B S hS i hi).full
  have := (fullyFaithfulModulePushforward B S hS i hi).faithful
  have := modulePullback_additive i
  have := (modulePullbackAdjunction B S hS i).right_adjoint_additive
  exact indecomposable_singleFunctor _ h
    (fun h0 ↦ not_isZero_unit_of_nonempty_points B S hS Z ⟨z⟩
      (.of_full_of_faithful_of_isZero (modulePushforward B S hS i) _ h0))
    (((modulePushforward B S hS i).forall_isIdempotentElem_map_iff _).2
      (eq_zero_or_eq_id_of_comp_self hZc))

/-- **Lemma 6.9** (`lem:connected_components`), (4).

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (4) If $|X|$ is nonempty and
connected, then $D^b_{\mathrm{coh}}(X)$ is indecomposable." -/
@[paper Lan26k "lem:connected_components" "(4)"]
theorem isIndecomposable_dbCoh (hX : IsNoetherianSpace X)
    (hc : ConnectedPoints B S hS X.1) : IsIndecomposable (DbCoh X).FullSubcategory := by
  let κ := {x : Representative X // IsClosedImmersion B S hS x.hom.hom}
  let M (x : κ) := (modulePushforward B S hS x.1.hom).obj (structureModule x.1.space)
  have hM (x : κ) : DbCoh X (singleModule (M x) 0) :=
    (DbCoh X).prop_of_iso (pushUnitIso x.1.hom x.2) (dbCoh_push_structureDerived x.1 x.2 hX)
  have hO : DbCoh X (structureDerived X) := ⟨Perfectness.dbqc_structureDerived X,
    RingedSite.isPseudoCoherent_of_isPerfect_general _ (RelativelyQuasiPerfect.perf_structureObj X)⟩
  obtain ⟨p⟩ := hc.toNonempty
  refine isIndecomposable_of_exists_hom_ne_zero (O := ⟨structureDerived X, hO⟩)
    (K := fun x : κ ↦ ⟨_, hM x⟩)
    (indecomposable_singleFunctor _ hO (not_isZero_unit_of_nonempty_points B S hS X ⟨p⟩)
      (eq_zero_or_eq_id_of_comp_self hc))
    (fun x ↦ indecomposable_modulePushforward _ x.2 (connectedPoints_space x.1) (hM x))
    (fun x ↦ ?_) fun F hF ↦ ?_
  · obtain ⟨q⟩ := (connectedPoints_space x.1).toNonempty
    obtain ⟨f, hf⟩ := exists_hom_structureDerived_ne_zero x.1.hom x.2 q
    exact ⟨ObjectProperty.homMk f, fun h ↦ hf (congrArg (DbCoh X).ι.map h)⟩
  · obtain ⟨x, hx, b, f, hf⟩ := exists_hom_singleFunctor_ne_zero hX F.property
      fun h ↦ hF (.of_full_of_faithful_of_isZero (DbCoh X).ι _ h)
    let e : singleModule (M ⟨x, hx⟩) b ≅
        (DbCoh X).ι.obj ((⟨_, hM ⟨x, hx⟩⟩ : (DbCoh X).FullSubcategory)⟦-b⟧) :=
      (((DerivedCategory.singleFunctors
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))).shiftIso (-b) b 0
          (by lia)).app (M ⟨x, hx⟩)).symm ≪≫
        (((DbCoh X).ι.commShiftIso (-b)).app ⟨_, hM ⟨x, hx⟩⟩).symm
    refine ⟨⟨x, hx⟩, -b, ObjectProperty.homMk (f ≫ e.hom), fun h ↦ hf ?_⟩
    have h' : f ≫ e.hom = 0 := congrArg (DbCoh X).ι.map h
    rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, h', zero_comp]

end DCAG.AlgebraicSpace

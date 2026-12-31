/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentSubquotients/NowhereDense.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Embedded
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.Divisors.AssociatedPoints.EmbeddedCharacterization
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.EmbeddedPoints.NowhereDense
public import SchemeTheory.Divisors.EmbeddedPoints.SupportStalk
public import SchemeTheory.Divisors.EmbeddedPoints.SupportedSectionsQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.Scheme.QuasiCoherent.LargestSubsheaf
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneratedSmall
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Abelian
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits

/-!
# The nowhere dense part of a coherent sheaf

Let `F` be a coherent sheaf on a locally Noetherian scheme. Among its coherent subsheaves whose
support is nowhere dense in that of `F` there is a greatest one, `K`.

## Main definitions

* `DCAG.AlgebraicGeometry.CoherentSubquotients.IsNowhereDenseCoherentSubobject`: coherent
  subsheaves with nowhere dense support.

## Main results

* `DCAG.AlgebraicGeometry.CoherentSubquotients.exists_greatest_isNowhereDenseCoherentSubobject`:
  the greatest one exists.
* `DCAG.AlgebraicGeometry.CoherentSubquotients.supp_cokernel_eq`: `F / K` has the support of `F`.
* `DCAG.AlgebraicGeometry.CoherentSubquotients.cokernel_hasNoEmbeddedAssociatedPoints`: `F / K` has
  no embedded associated points.

## References

* [Stacks Project, Tag 02OL](https://stacks.math.columbia.edu/tag/02OL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.CoherentSubquotients

/-- A monomorphism of modules on a scheme, read in the category of sheaves of modules over
the structure sheaf. `AlgebraicGeometry.Scheme.Modules` is a definition whose category
instance is a copy of the one on `SheafOfModules`, so the two readings of `Mono f` are not
interchangeable by instance search. -/
private theorem mono_sheafOfModules {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f] :
    @Mono (SheafOfModules.{u} X.ringCatSheaf) (inferInstance) M N f :=
  ⟨fun g h hcomp ↦ (‹Mono f›).right_cancellation g h hcomp⟩

/-- The forgetful functor to sheaves of abelian groups preserves monomorphisms, being left
exact. -/
private theorem mono_toSheaf_map {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f] :
    Mono ((SheafOfModules.toSheaf X.ringCatSheaf).map f) := by
  have hm : @Mono (SheafOfModules.{u} X.ringCatSheaf) (inferInstance) M N f :=
    mono_sheafOfModules f
  have hlim : PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf) := inferInstance
  exact CategoryTheory.preserves_mono_of_preservesLimit (SheafOfModules.toSheaf X.ringCatSheaf) f

/-- Zero morphisms between modules on a scheme, named so that instance search finds it in one
step. `AlgebraicGeometry.Scheme.Modules` reaches `HasZeroMorphisms` only through its abelian
structure, and that search does not terminate within the project's `maxSynthPendingDepth`
inside a long proof. -/
private instance hasZeroMorphisms_modules (X : Scheme.{u}) : HasZeroMorphisms X.Modules :=
  inferInstance

/-- Taking stalks of the underlying sheaf of abelian groups preserves monomorphisms. The
monomorphism is passed explicitly: `TopCat.Sheaf` and `Sheaf (Opens.grothendieckTopology _)`
are the same category with different instance paths, so instance search does not see it. -/
private theorem mono_stalk_map {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f] (x : X) :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map f).hom) :=
  (TopCat.Presheaf.mono_iff_stalk_mono ((SheafOfModules.toSheaf X.ringCatSheaf).map f)).mp
    (mono_toSheaf_map f) x

/-- A monomorphism of modules on a scheme is injective on stalks. -/
private theorem injective_stalkFunctor_map {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    [Mono f] (x : X) :
    Function.Injective ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).map f) :=
  (AddCommGrpCat.mono_iff_injective _).mp (mono_stalk_map f x)

private lemma nontrivial_stalk_of_mem_support {X : Scheme.{u}} (M : X.Modules)
    {x : X} (hx : x ∈ (⟨M.val, M.isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp) :
    Nontrivial ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).obj M) := by
  rwa [EmbeddedPoints.supp_eq_setOf_nontrivial_stalk] at hx

/-- A subobject of `F` is a *nowhere dense coherent subobject* if it is coherent and its support is
nowhere dense in the support of `F` ([Stacks, Tag 02OL]). -/
def IsNowhereDenseCoherentSubobject {X : Scheme.{u}} (F : X.Modules)
    (K : Subobject F) : Prop :=
  (K : X.Modules).IsCoherent ∧
    IsNowhereDense
      {x : ↥((⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp) |
        (x : X) ∈
      (⟨(K : X.Modules).val, (K : X.Modules).isSheaf⟩ :
            RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp}

private lemma support_closed_of_coherent_module {X : Scheme.{u}}
    [IsLocallyNoetherian X] (M : X.Modules) [M.IsCoherent] :
    IsClosed ((⟨M.val, M.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp) := by
  have hMqcft : M.IsQuasicoherent ∧ M.IsFiniteType :=
    ((DCAG.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X M).out 1 2).mp
      (inferInstance : M.IsCoherent)
  let M' : SheafOfModules
      ((sheafCompose (Opens.grothendieckTopology X.toRingedSpace.carrier)
        (forget₂ CommRingCat.{u} RingCat.{u})).obj X.toRingedSpace.sheaf) := M
  have : M'.IsFiniteType := hMqcft.2
  have h := SheafOfModules.isClosed_supp M'
  rw [← SheafOfModules.supp_eq_moduleSheaf_supp (F := M')] at h
  simpa [M', AlgebraicGeometry.SheafOfModules.moduleSheafOfModules] using h

/-- If the stalk map at `y` of a monomorphism vanishes, then `y` is not in the support of its
source. -/
private lemma notMem_support_of_stalk_map_eq_zero {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) [Mono f] {y : X}
    (h : (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf y).map f = 0) :
    y ∉ (⟨M.val, M.isSheaf⟩ : RingedSpace.ModuleSheaf X.toRingedSpace).supp := fun hy ↦
  not_nontrivial_iff_subsingleton.mpr
    ⟨fun a b ↦ injective_stalkFunctor_map f y (by rw [h]; simp)⟩
    (nontrivial_stalk_of_mem_support M hy)

/-- If a function that does not vanish at a point of an affine open kills a section, then the germ
of the section at the point is zero. -/
private lemma germ_eq_zero_of_smul_eq_zero {X : Scheme.{u}} (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) {z : X} (hz : z ∈ U) {r : Γ(X, U)} {s : Γ(F, U)} (h : r • s = 0)
    (hr : r ∉ (hU.primeIdealOf ⟨z, hz⟩).asIdeal) : F.presheaf.germ U z hz s = 0 := by
  let : Algebra Γ(X, U) (X.presheaf.stalk z) := (X.presheaf.germ U z hz).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk z) (hU.primeIdealOf ⟨z, hz⟩).asIdeal :=
    hU.isLocalization_stalk ⟨z, hz⟩
  have hu : IsUnit ((X.presheaf.germ U z hz).hom r) :=
    IsLocalization.map_units (X.presheaf.stalk z)
      (⟨r, hr⟩ : (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl)
  exact hu.smul_eq_zero.mp ((PresheafOfModules.germ_smul F.val z U hz r s).symm.trans
    ((congrArg _ h).trans (map_zero _)))

private lemma affine_section_mem_supportedSections_closure
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (s : Γ(F, U)) (hs : (⊥ : Submodule Γ(X, U) Γ(F, U)).colon
      (Submodule.span Γ(X, U) {s}) = (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    s ∈ (AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule
      (closure ({x} : Set X)) F).toSubmodule.obj (op U) := by
  rw [AlgebraicGeometry.Scheme.Modules.mem_supportedSectionsSubmodule_iff]
  intro z hz hznot
  have hpq : ¬ hU.primeIdealOf ⟨x, hx⟩ ≤ hU.primeIdealOf ⟨z, hz⟩ := fun hpq ↦ by
    have hspec := (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff).mpr
      ((PrimeSpectrum.le_iff_specializes _ _).mp hpq)
    exact hznot (specializes_iff_mem_closure.mp
      (by simpa only [hU.fromSpec_primeIdealOf] using hspec))
  obtain ⟨r, hrp, hrq⟩ := Set.not_subset.mp hpq
  have hrkill : r • s = 0 := Submodule.mem_colon_span_singleton.mp
    (hs.symm ▸ hrp : r ∈ (⊥ : Submodule Γ(X, U) Γ(F, U)).colon (Submodule.span Γ(X, U) {s}))
  exact germ_eq_zero_of_smul_eq_zero F hU hz hrkill hrq

private def affineSupportHomeomorph {X : Type*} [TopologicalSpace X]
    (U S : Set X) :
    {u : ↥U // (u : X) ∈ S} ≃ₜ {x : ↥S // (x : X) ∈ U} where
  toEquiv := {
    toFun := fun u ↦ ⟨⟨u.1.1, u.2⟩, u.1.2⟩
    invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun z : {u : ↥U // (u : X) ∈ S} ↦ (z.1.1 : X))
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun z : {x : ↥S // (x : X) ∈ U} ↦ (z.1.1 : X))
    exact continuous_subtype_val.comp continuous_subtype_val

private lemma exists_largest_quasicoherent_subobject {X : Scheme.{u}}
    (F : X.Modules) [F.IsQuasicoherent] (G : Subobject F) :
    ∃ L : Subobject F, L ≤ G ∧ (L : X.Modules).IsQuasicoherent ∧
      ∀ P : Subobject F, P ≤ G → (P : X.Modules).IsQuasicoherent → P ≤ L := by
  obtain ⟨H, hH, _⟩ := AlgebraicGeometry.existsUnique_quasicoherentSubobject X F G
  let L : Subobject F := (Subobject.map G.arrow).obj H.1
  have hL : L = Subobject.mk (H.1.arrow ≫ G.arrow) := by
    dsimp [L]
    rw [← Subobject.map_mk, Subobject.mk_arrow]
  have hLqc : (L : X.Modules).IsQuasicoherent := by
    rw [hL]
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso (H.1.arrow ≫ G.arrow)).symm H.2
  have hLG : L ≤ G := by
    rw [hL]
    apply Subobject.le_of_comm
      ((Subobject.underlyingIso (H.1.arrow ≫ G.arrow)).hom ≫ H.1.arrow)
    simp [Category.assoc]
  refine ⟨L, hLG, hLqc, ?_⟩
  intro P hPG hPqc
  let f₀ := Subobject.ofLE P G hPG
  obtain ⟨f, hf⟩ := (hH (P : X.Modules)).2 f₀
  change f ≫ H.1.arrow = f₀ at hf
  have hcomp : f ≫ H.1.arrow ≫ G.arrow = P.arrow := by
    rw [← Category.assoc, hf]
    exact Subobject.ofLE_arrow hPG
  rw [hL]
  apply Subobject.le_of_comm (f ≫ (Subobject.underlyingIso (H.1.arrow ≫ G.arrow)).inv)
  rw [Category.assoc, Subobject.underlyingIso_arrow, hcomp]

private lemma stalk_sSup_isZero_of_isGenericPoint {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) {V : Type*} [TopologicalSpace V] [NoetherianSpace V]
    {e : V → ↥((⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp)}
    (he : Topology.IsOpenEmbedding e) {Z : Set V} (hZ : Z ∈ irreducibleComponents V)
    {y : V} (hy : IsGenericPoint y Z) :
    IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf (e y : X)).obj
      ((sSup {L | IsNowhereDenseCoherentSubobject F L} : Subobject F) : X.Modules)) := by
  refine EmbeddedPoints.isZero_stalkFunctor_obj_sSup F _ (e y : X) fun L hL ↦ ?_
  have : (L : X.Modules).IsCoherent := hL.1
  refine ModuleCat.isZero_iff_subsingleton.mpr (not_nontrivial_iff_subsingleton.mp fun hnon ↦ ?_)
  apply EmbeddedPoints.notMem_of_isGenericPoint_of_isNowhereDense e he
    ((support_closed_of_coherent_module (L : X.Modules)).preimage continuous_subtype_val)
    hL.2 hZ hy
  change (e y : X) ∈ (⟨(L : X.Modules).val, (L : X.Modules).isSheaf⟩ :
    RingedSpace.ModuleSheaf X.toRingedSpace).supp
  rwa [EmbeddedPoints.supp_eq_setOf_nontrivial_stalk]

/-- Every nonempty open part of the support of `F` contains a point at which the stalk of the join
of the nowhere dense coherent subobjects of `F` vanishes. -/
private lemma exists_mem_isZero_stalk_sSup {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent]
    {W : Set ((⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp)}
    (hW : IsOpen W) {x} (hx : x ∈ W) :
    ∃ y ∈ W, IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf (y : X)).obj
      ((sSup {L | IsNowhereDenseCoherentSubobject F L} : Subobject F) : X.Modules)) := by
  let SF : Set X := (⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf X.toRingedSpace).supp
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := (x : X)) (by simp)
  let V : Set U := {z | z.1 ∈ SF}
  have hVclosed : IsClosed V :=
    (support_closed_of_coherent_module F).preimage continuous_subtype_val
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  have : QuasiSober V := hVclosed.isClosedEmbedding_subtypeVal.quasiSober
  let z : V := ⟨⟨(x : X), hxU⟩, (x : SF).property⟩
  have hZ := irreducibleComponent_mem_irreducibleComponents z
  have hy : IsGenericPoint hZ.1.genericPoint (irreducibleComponent z) :=
    hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)
  let e₀ : V ≃ₜ {q : ↥SF // (q : X) ∈ U} := affineSupportHomeomorph (U : Set X) SF
  let e : V → ↥SF := fun q ↦ (e₀ q).1
  have he : Topology.IsOpenEmbedding e :=
    (U.2.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp e₀.isOpenEmbedding
  refine ⟨e hZ.1.genericPoint, (hy.mem_open_set_iff (hW.preimage he.continuous)).2
    ⟨z, mem_irreducibleComponent, ?_⟩, stalk_sSup_isZero_of_isGenericPoint F he hZ hy⟩
  rwa [Set.mem_preimage, show e z = x from Subtype.ext rfl]

private lemma isNowhereDense_supp_of_le_sSup {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (K : Subobject F) [(K : X.Modules).IsCoherent]
    (hKG : K ≤ sSup {L | IsNowhereDenseCoherentSubobject F L}) :
    IsNowhereDense
      {x : ↥((⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp) |
        (x : X) ∈ (⟨(K : X.Modules).val, (K : X.Modules).isSheaf⟩ :
          RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp} := by
  refine ((support_closed_of_coherent_module (K : X.Modules)).preimage
    continuous_subtype_val).isNowhereDense_iff.mpr
      (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
  obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_interior.mp hx
  obtain ⟨y, hyW, hy⟩ := exists_mem_isZero_stalk_sSup F hWopen hxW
  let T : X.Modules ⥤ ModuleCat.{u} _ :=
    AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf (y : X)
  have hTG : T.map (sSup {L | IsNowhereDenseCoherentSubobject F L} : Subobject F).arrow = 0 :=
    hy.eq_of_src _ _
  have hmapzero : T.map K.arrow = 0 := by
    rw [← Subobject.ofLE_arrow hKG, Functor.map_comp, hTG, comp_zero]
  exact notMem_support_of_stalk_map_eq_zero K.arrow hmapzero (hWsub hyW)

/-- For a nowhere dense coherent subobject `K` of `F`, the points of the support of `F` outside
the support of `K` are dense in the support of `F`. -/
private lemma dense_support_diff_of_isNowhereDenseCoherentSubobject {X : Scheme.{u}}
    [IsLocallyNoetherian X] {F : X.Modules} (K : Subobject F)
    (hK : IsNowhereDenseCoherentSubobject F K) :
    Dense {x : ↥((⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp) |
      (x : X) ∉ (⟨(K : X.Modules).val, (K : X.Modules).isSheaf⟩ :
        RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp} := by
  have : (K : X.Modules).IsCoherent := hK.1
  exact (isClosed_isNowhereDense_iff_compl.mp ⟨(support_closed_of_coherent_module
    (K : X.Modules)).preimage continuous_subtype_val, hK.2⟩).2

/-- Among the coherent subsheaves of a coherent sheaf `F` on a locally Noetherian scheme whose
support is nowhere dense in the support of `F` there is a greatest one. -/
@[stacks 02OL "greatest subsheaf"]
theorem exists_greatest_isNowhereDenseCoherentSubobject
    {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules) [F.IsCoherent] :
    ∃ K : Subobject F,
      IsNowhereDenseCoherentSubobject F K ∧
        ∀ L : Subobject F, IsNowhereDenseCoherentSubobject F L → L ≤ K := by
  classical
  let S : Set (Subobject F) := {L | IsNowhereDenseCoherentSubobject F L}
  have : F.IsQuasicoherent := @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ F
    inferInstance
  obtain ⟨K, hKG, hKqc, hKmax⟩ := exists_largest_quasicoherent_subobject F (sSup S)
  have hKcoh : (K : X.Modules).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono K.arrow
  refine ⟨K, ⟨hKcoh, isNowhereDense_supp_of_le_sSup F K hKG⟩, fun L hL ↦ ?_⟩
  exact hKmax L (Subobject.le_sSup S L hL)
    (@_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ _ hL.1)

/-- The quotient of `F` by a coherent subsheaf with nowhere dense support has the same support as
`F`. -/
@[stacks 02OL "part (1): support of the quotient"]
theorem supp_cokernel_eq {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (K : Subobject F)
    (hK : IsNowhereDenseCoherentSubobject F K) :
    (⟨(cokernel K.arrow).val, (cokernel K.arrow).isSheaf⟩ :
      RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp =
      (⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf.{u} X.toRingedSpace).supp := by
  classical
  let Q : X.Modules := cokernel K.arrow
  let SF : Set X :=
    (⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf X.toRingedSpace).supp
  let SK : Set X := (⟨(K : X.Modules).val, (K : X.Modules).isSheaf⟩ :
    RingedSpace.ModuleSheaf X.toRingedSpace).supp
  let SQ := (⟨Q.val, Q.isSheaf⟩ : RingedSpace.ModuleSheaf X.toRingedSpace).supp
  have : (K : X.Modules).IsCoherent := hK.1
  have : (K : X.Modules).IsQuasicoherent := @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _
    _ _ hK.1
  have : F.IsQuasicoherent := @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ F
    inferInstance
  have : Q.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel K.arrow
  have : Q.IsCoherent :=
    DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_epi (cokernel.π K.arrow)
  have hQclosed : IsClosed SQ := support_closed_of_coherent_module Q
  have hSdense : Dense {x : ↥SF | (x : X) ∉ SK} :=
    dense_support_diff_of_isNowhereDenseCoherentSubobject K hK
  have himage : Subtype.val '' {x : ↥SF | (x : X) ∉ SK} ⊆ SQ := by
    rintro x ⟨y, hy, rfl⟩
    exact EmbeddedPoints.mem_supp_cokernel_of_mem_supp_of_notMem_supp F K y.2 hy
  exact (EmbeddedPoints.supp_cokernel_subset_supp F K).antisymm fun x hx ↦
    closure_minimal himage hQclosed
      ((Subtype.dense_iff (s := SF) (t := {x : ↥SF | (x : X) ∉ SK})).mp hSdense hx)

private lemma supportedSections_stalk_isZero {X : Scheme.{u}} (Z : Set X)
    (F : X.Modules) {x : X} (hx : x ∉ Z) :
    IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).obj
      (AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule Z F).toSheafOfModules) := by
  let H := AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule Z F
  let T := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x
  have hmono : Mono H.ι := AlgebraicGeometry.Scheme.Modules.mono_submodule_ι H
  have hinj := @injective_stalkFunctor_map X H.toSheafOfModules F H.ι hmono x
  have hz (a : T.obj H.toSheafOfModules) : a = 0 := by
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq H.toSheafOfModules.val.presheaf a
    apply hinj
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) U x hxU
      ((SheafOfModules.toSheaf X.ringCatSheaf).map H.ι).hom s).trans ?_
    change TopCat.Presheaf.germ F.val.presheaf U x hxU s.1 = _
    rw [(AlgebraicGeometry.Scheme.Modules.mem_supportedSectionsSubmodule_iff Z F U s.1).mp
      s.2 x hxU hx]
    exact ((T.map H.ι).hom.map_zero).symm
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

private lemma not_mem_support_of_comp_cokernel_π_eq_zero {X : Scheme.{u}} {F : X.Modules}
    (K L : Subobject F) {H₀ : X.Modules} (hι : H₀ ⟶ cokernel K.arrow)
    (hL : L.arrow ≫ cokernel.π K.arrow ≫ cokernel.π hι = 0) {y : X}
    (hK : y ∉ (⟨(K : X.Modules).val, (K : X.Modules).isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp)
    (hH : IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf y).obj H₀)) :
    y ∉ (⟨(L : X.Modules).val, (L : X.Modules).isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp := by
  intro hy
  let T : X.Modules ⥤ ModuleCat.{u} _ :=
    AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf y
  have : PreservesColimits T := SheafOfModules.stalkFunctor_preservesColimits _ _
  have : T.PreservesZeroMorphisms := inferInstance
  have : IsIso (T.map (cokernel.π K.arrow)) :=
    EmbeddedPoints.isIso_map_cokernelπ_of_isZero T K.arrow
      (EmbeddedPoints.isZero_stalkFunctor_obj_of_notMem_supp _ hK)
  have : IsIso (T.map (cokernel.π hι)) := EmbeddedPoints.isIso_map_cokernelπ_of_isZero T hι hH
  have : IsIso (T.map (cokernel.π K.arrow ≫ cokernel.π hι)) := by
    rw [T.map_comp]
    infer_instance
  have hz : T.map L.arrow = 0 := by
    apply (cancel_mono (T.map (cokernel.π K.arrow ≫ cokernel.π hι))).mp
    rw [← Functor.map_comp, hL, Functor.map_zero, zero_comp]
  exact notMem_support_of_stalk_map_eq_zero L.arrow hz hy

private lemma eq_zero_of_kernel_comp_cokernel_π_le {X : Scheme.{u}} {F : X.Modules}
    (K L : Subobject F) {H₀ : X.Modules} (hι : H₀ ⟶ cokernel K.arrow)
    (g : kernel (cokernel.π K.arrow ≫ cokernel.π hι) ⟶ (L : X.Modules))
    (hg : g ≫ L.arrow = kernel.ι (cokernel.π K.arrow ≫ cokernel.π hι)) (hLK : L ≤ K) :
    hι = 0 := by
  have hLπ : L.arrow ≫ cokernel.π K.arrow = 0 := by
    rw [← Subobject.ofLE_arrow hLK, Category.assoc, cokernel.condition, comp_zero]
  have hkπ : kernel.ι (cokernel.π K.arrow ≫ cokernel.π hι) ≫ cokernel.π K.arrow = 0 := by
    rw [← hg, Category.assoc, hLπ, comp_zero]
  have haf : pullback.fst (cokernel.π K.arrow) hι ≫ cokernel.π K.arrow ≫ cokernel.π hι = 0 := by
    rw [← Category.assoc, pullback.condition, Category.assoc, cokernel.condition, comp_zero]
  have haπ : pullback.fst (cokernel.π K.arrow) hι ≫ cokernel.π K.arrow = 0 := by
    rw [← kernel.lift_ι (cokernel.π K.arrow ≫ cokernel.π hι) _ haf, Category.assoc, hkπ,
      comp_zero]
  apply (cancel_epi (pullback.snd (cokernel.π K.arrow) hι)).mp
  rw [comp_zero]
  exact pullback.condition.symm.trans haπ

/-- The kernel of a map from a coherent module to a quasi-coherent one is coherent. -/
private lemma isCoherent_kernelSubobject {X : Scheme.{u}} [IsLocallyNoetherian X] {F C : X.Modules}
    [F.IsCoherent] [C.IsQuasicoherent] (f : F ⟶ C) :
    ((kernelSubobject f : Subobject F) : X.Modules).IsCoherent := by
  have : F.IsQuasicoherent := @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ F
    inferInstance
  have : (kernel f).IsQuasicoherent := DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel f
  have : ((kernelSubobject f : Subobject F) : X.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (kernelSubobjectIso f).symm
      inferInstance
  exact DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono (kernelSubobject f).arrow

private theorem supportedSections_ι_eq_zero_aux {X : Scheme.{u}} {F : X.Modules} {K : Subobject F}
    (hK : IsNowhereDenseCoherentSubobject F K) {Z : Set X}
    (hZnd : IsNowhereDense {y : ↥((⟨F.val, F.isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp) | (y : X) ∈ Z}) :
    let Q := cokernel K.arrow
    let H := AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule Z Q
    let H₀ : X.Modules := H.toSheafOfModules
    ∀ (hι : H₀ ⟶ Q),
    let L : Subobject F := kernelSubobject (cokernel.π K.arrow ≫ cokernel.π hι)
    (kernelSubobject (cokernel.π K.arrow ≫ cokernel.π hι)).arrow ≫
      cokernel.π K.arrow ≫ cokernel.π hι =
      0 →
    IsNowhereDense {y : ↥((⟨F.val, F.isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp) | (y : X) ∈
      (⟨(L : X.Modules).val, (L : X.Modules).isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp} := by
  intro Q H H₀ hι L hLcond
  classical
  apply (hK.2.union hZnd).mono
  intro y hy
  by_contra hn
  exact not_mem_support_of_comp_cokernel_π_eq_zero K L hι hLcond (fun h ↦ hn (Or.inl h))
    (supportedSections_stalk_isZero Z Q fun h ↦ hn (Or.inr h)) hy

private lemma supportedSections_ι_eq_zero {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (K : Subobject F)
    (hK : IsNowhereDenseCoherentSubobject F K)
    (hmax : ∀ L : Subobject F, IsNowhereDenseCoherentSubobject F L → L ≤ K)
    {Z : Set X} (hZ : IsClosed Z)
    (hZnd : IsNowhereDense {y : ↥((⟨F.val, F.isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp) | (y : X) ∈ Z}) :
    (AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule Z (cokernel K.arrow)).ι =
      @Zero.zero _ ((hasZeroMorphisms_modules X).zero _ _) := by
  classical
  let Q := cokernel K.arrow
  have : (K : X.Modules).IsQuasicoherent := @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _
    _ _ hK.1
  have : F.IsQuasicoherent := @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ F
    inferInstance
  have : Q.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel K.arrow
  let H := AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule Z Q
  let H₀ : X.Modules := H.toSheafOfModules
  have : H₀.IsQuasicoherent :=
    AlgebraicGeometry.supportedSectionsSubmodule_isQuasicoherent
      Z hZ (EmbeddedPoints.isRetrocompact_of_isLocallyNoetherian _) Q
  let hι : H₀ ⟶ Q := H.ι
  have hιmono : Mono hι := AlgebraicGeometry.Scheme.Modules.mono_submodule_ι H
  let C₁ : X.Modules := cokernel hι
  have : C₁.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel hι
  let L : Subobject F := kernelSubobject (cokernel.π K.arrow ≫ cokernel.π hι)
  have hLcond := kernelSubobject_arrow_comp (cokernel.π K.arrow ≫ cokernel.π hι)
  have hLnd : IsNowhereDense {y : ↥((⟨F.val, F.isSheaf⟩ :
      RingedSpace.ModuleSheaf X.toRingedSpace).supp) | (y : X) ∈
      (⟨(L : X.Modules).val, (L : X.Modules).isSheaf⟩ :
        RingedSpace.ModuleSheaf X.toRingedSpace).supp} :=
    supportedSections_ι_eq_zero_aux hK hZnd hι hLcond
  exact eq_zero_of_kernel_comp_cokernel_π_le K L hι
    (kernelSubobjectIso _).inv (kernelSubobject_arrow' _)
    (hmax L ⟨isCoherent_kernelSubobject _, hLnd⟩)

private lemma supportedSections_closure_ι_ne_zero {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Q : X.Modules) [Q.IsQuasicoherent] {x : X} (hx : DCAG.Divisors.IsAssociatedPoint Q x) :
    (AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule (closure ({x} : Set X)) Q).ι ≠
      @Zero.zero _ ((hasZeroMorphisms_modules X).zero _ _) := by
  intro hHz
  let H := AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule (closure ({x} : Set X)) Q
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := x) (by simp)
  obtain ⟨hp, s, hs⟩ :=
    (AlgebraicGeometry.isAssociatedPrime_sections_iff_isAssociatedPoint_of_isLocallyNoetherian
      Q U hU hxU).mpr hx
  have hsH : s ∈ H.toSubmodule.obj (op U) :=
    affine_section_mem_supportedSections_closure Q U hU hxU s hs
  have hs0 : s = 0 := congrArg (fun g : @Quiver.Hom X.Modules _ H.toSheafOfModules Q ↦
    g.val.app (op U) (⟨s, hsH⟩ : H.toSheafOfModules.val.obj (op U))) hHz
  rw [hs0, Submodule.span_zero_singleton, Submodule.colon_bot] at hs
  exact hp.ne_top hs.symm

/-- The quotient of `F` by a coherent subsheaf with nowhere dense support has no embedded associated
points. -/
@[stacks 02OL "part (2): no embedded associated points"]
theorem cokernel_hasNoEmbeddedAssociatedPoints
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (K : Subobject F)
    (hK : IsNowhereDenseCoherentSubobject F K)
    (hmax : ∀ L : Subobject F, IsNowhereDenseCoherentSubobject F L → L ≤ K) :
    AlgebraicGeometry.HasNoEmbeddedAssociatedPoints (cokernel K.arrow) := by
  let Q := cokernel K.arrow
  have : (K : X.Modules).IsCoherent := hK.1
  have : (K : X.Modules).IsQuasicoherent := @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _
    _ _ hK.1
  have : F.IsQuasicoherent := @_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ F
    inferInstance
  have : Q.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel K.arrow
  have : Q.IsCoherent :=
    DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_epi (cokernel.π K.arrow)
  intro x hx
  have hxng := (AlgebraicGeometry.isEmbeddedAssociatedPoint_iff_not_genericPoint X Q x).mp hx
  let SF := (⟨F.val, F.isSheaf⟩ : RingedSpace.ModuleSheaf X.toRingedSpace).supp
  have hQS : SheafOfModules.supp Q = SF := by
    rw [← SheafOfModules.supp_eq_moduleSheaf_supp (F := Q)]
    exact supp_cokernel_eq F K hK
  have hxSF : x ∈ SF := by
    rw [← hQS]
    exact AlgebraicGeometry.associatedPoints_subset_support Q hxng.1
  have hng : ¬ ∃ Z ∈ irreducibleComponents (↥SF),
      IsGenericPoint x (Subtype.val '' Z) := by
    rw [← hQS]
    exact hxng.2
  exact supportedSections_closure_ι_ne_zero Q hx.1
    (supportedSections_ι_eq_zero F K hK hmax isClosed_closure
      (EmbeddedPoints.isNowhereDense_setOf_mem_closure_singleton SF
        (support_closed_of_coherent_module F) hxSF hng))

end DCAG.AlgebraicGeometry.CoherentSubquotients

end

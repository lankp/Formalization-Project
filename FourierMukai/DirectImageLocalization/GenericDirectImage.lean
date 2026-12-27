/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.EulerCharacteristic.Defs
public import FourierMukai.DirectImageLocalization.Defs
import FourierMukai.AlgebraicSpace.ClosedImmersionPushforward
import FourierMukai.AlgebraicSpace.EulerCharacteristic.Basic
import FourierMukai.AlgebraicSpace.EulerCharacteristic.ClosedPoint
import FourierMukai.AlgebraicSpace.EulerCharacteristic.Finiteness
import FourierMukai.AlgebraicSpace.EulerCharacteristic.GenericPushforward
import FourierMukai.AlgebraicSpace.IntegralNoetherian
import FourierMukai.AlgebraicSpace.ProperOverField
import FourierMukai.AlgebraicSpace.Regular
import FourierMukai.BaseChange.BoundedCoherent.TrivialFibre
import FourierMukai.BaseChange.Properness.PreservesPerfect
import FourierMukai.DirectImageLocalization.Lift
import FourierMukai.Duality.RepresentedCoherent
import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.FinitelyBuilt
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionCoherentEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentFiniteProduct
import StacksFrontier.AlgebraicGeometry.Spaces.LiftDifferenceDescent
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardSupport
import StacksFrontier.AlgebraicGeometry.Spaces.PointsPullback

/-!
# Direct images of modules which come from the fibre over a generic point

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and `i : W ⟶ X` an integral
closed subspace.  By [Lan26m, Lemma 3.10] a coherent module on the fibre of `f` over the generic
point of `W` gives a coherent module on `Y` whose derived direct image has the cohomology sheaves
`i_*(𝒪_W^n)`, up to modules supported in smaller closed subsets.  This file states that lemma in
`D(X)`, where such a difference is a morphism with cone in a triangulated subcategory, and gives the
module on the fibre to which the proof of [Lan26m, Theorem 3.11 (1)] applies it.

## Main definitions

* `FourierMukai.DirectImageLocalization.freePush`: the complex `i_*(𝒪_W^n)`.

## Main results

* `FourierMukai.DirectImageLocalization.nonempty_pts_pullback_iff_mem_range`: the points over which
  the fibre is nonempty.
* `FourierMukai.DirectImageLocalization.exists_isCoherent_finrank_fieldCohomology`: a coherent
  module on a proper algebraic space over a field with cohomology in degree `0` only.
* `FourierMukai.DirectImageLocalization.exists_isCoherent_forall_trW`: Lemma 3.10 in `D(X)`.

## References

* [Lan26m] P. Lank, Lemma 3.10 and the proof of Theorem 3.11.
* [Stacks] The Stacks Project, Tag 03H4.

## Tags

derived direct image, coherent module, generic point, Verdier quotient
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

universe u

namespace FourierMukai.DirectImageLocalization

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W X Y : AlgebraicSpaces B S hS}

/-! ### The fibre over a point -/

/-- The fibre of a morphism `f : Y ⟶ X` over a point `x` of `X`, represented by `Spec κ ⟶ X`, is
nonempty if and only if `x` lies in the image of `|Y|` ([Stacks, Tag 03H4]). -/
theorem nonempty_pts_pullback_iff_mem_range (f : Y ⟶ X) {x : Pts X} {r : Representative X}
    (hr : r.Represents x) : Nonempty (Pts (pullback f r.hom)) ↔ x ∈ Set.range (ptsMap f) := by
  refine ⟨fun ⟨z⟩ ↦ ⟨ptsMap (pullback.fst f r.hom) z, ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  · rw [← BaseChange.ptsMap_comp_apply, pullback.condition, BaseChange.ptsMap_comp_apply,
      BaseChange.ptsMap_hom_eq, hr]
  · obtain ⟨z, -⟩ := exists_point_of_isPullback B S hS (IsPullback.of_hasPullback f r.hom) y
      (AlgebraicSpace.tautological hS r.contained r.toBase).point
      (hy.trans (hr.symm.trans (BaseChange.ptsMap_hom_eq r _).symm))
    exact ⟨z⟩

/-- A nonempty proper algebraic space over a field has a coherent module whose cohomology vanishes
in the degrees `q ≠ 0` and is not zero in degree `0`: the structure sheaf of a closed point. -/
theorem exists_isCoherent_finrank_fieldCohomology {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {P : AlgebraicSpaces B S hS}
    {f : P ⟶ fieldSpace hS hk σ} (hf : IsProperHom f) [Nonempty (Pts P)] :
    ∃ F : Space.Modules.{u, u} B S hS P.1 P.2, IsCoherent B S hS P.1 P.2 F ∧
      1 ≤ Module.finrank k (fieldCohomology f F 0) ∧
      ∀ q ≠ 0, Module.finrank k (fieldCohomology f F q) = 0 := by
  obtain ⟨y, hy⟩ := exists_isClosedPt_of_isProperHom hf
  obtain ⟨x, hx, hm, -⟩ := (isDecentSpace_of_isNoetherianSpace
    (isNoetherianSpace_of_isProperHom_fieldSpace hf)) y
  let x : Representative P := x
  have : Mono x.hom.hom := hm
  obtain ⟨hp, hfin⟩ := isClosedImmersion_and_finite_of_isClosedPt hf hy (x := x) hx
  let := (fieldSpaceRingHom (hL := x.contained) (τ := x.toBase) (x.hom ≫ f)).toAlgebra
  have : Module.Finite k x.carrier := hfin
  refine ⟨structureSheafPushforward B S hS x.hom,
    isCoherent_structureSheafPushforward B S hS
      (isNoetherianSpace_of_isProperHom_fieldSpace hf).2.2 x.hom hp, ?_, fun q hq ↦ ?_⟩
  · rw [(nonempty_fieldCohomology_structureSheafPushforward_zero (hL := x.contained)
      (τ := x.toBase) (f := f) hp rfl).some.finrank_eq]
    exact Module.finrank_pos
  · have := ModuleCat.subsingleton_of_isZero (isZero_fieldCohomology_structureSheafPushforward
      (hL := x.contained) (τ := x.toBase) (f := f) hp hq)
    exact Module.finrank_zero_of_subsingleton

/-! ### Morphisms of modules which are isomorphisms outside a closed subset -/

/-- Let `i : W ⟶ X` be a closed immersion into a Noetherian algebraic space and `a : M ⟶ N` a
morphism of coherent modules on `W` whose kernel and cokernel are supported in a closed subset `T`.
Then the cone of `i_* a` lies in `D^b_{coh,|i|(T)}(X)`. -/
private theorem trW_map_modulePushforward (hX : IsNoetherianSpace X) {i : W ⟶ X}
    (hi : IsClosedImmersion B S hS i.hom) {T : Set (Pts W)} (hT : IsClosed T)
    {M N : Space.Modules.{u, u} B S hS W.1 W.2} (hM : IsCoherent B S hS W.1 W.2 M)
    (hN : IsCoherent B S hS W.1 W.2 N) (a : M ⟶ N)
    (hk : supportedModules B S hS W T (kernel a)) (hc : supportedModules B S hS W T (cokernel a)) :
    (DbCohSupported X (ptsMap i '' T)).trW
      ((DerivedCategory.singleFunctor _ 0).map ((modulePushforward B S hS i).map a)) := by
  have hmem {K : Space.Modules.{u, u} B S hS W.1 W.2} (hK : IsCoherent B S hS W.1 W.2 K)
      (hs : supportedModules B S hS W T K) : DbCohSupported X (ptsMap i '' T)
        ((DerivedCategory.singleFunctor _ 0).obj ((modulePushforward B S hS i).obj K)) :=
    dbCohSupported_singleAt hX 0 ((Duality.coh_iff_isCoherent X _).2
      (isCoherent_modulePushforward_of_isClosedImmersion B S hS hX.2.2 i hi _ hK))
      (supportOfSheaf_modulePushforward_subset_of_isClosed B S hS i _ _
        ((isClosedEmbedding_ptsMap_of_isClosedImmersion i hi).isClosedMap _ hT)
        (hs.trans (Set.subset_preimage_image _ _)))
  have h₁ : (ShortComplex.mk (kernel.ι a) (Abelian.factorThruImage a)
      (by simp [← cancel_mono (Abelian.image.ι a)])).ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel _
      (isKernelOfComp (Abelian.image.ι a) a (kernelIsKernel a) _ (by simp)))
      inferInstance inferInstance
  have h₂ : (ShortComplex.mk (Abelian.image.ι a) (cokernel.π a) (by simp)).ShortExact :=
    .mk' (ShortComplex.exact_kernel (cokernel.π a)) inferInstance inferInstance
  let G : Space.Modules.{u, u} B S hS W.1 W.2 ⥤ D B S hS X :=
    modulePushforward B S hS i ⋙ DerivedCategory.singleFunctor _ 0
  have := isTriangulated_dbCohSupported X (ptsMap i '' T)
  have h₃ : (DbCohSupported X (ptsMap i '' T)).trW (G.map (Abelian.factorThruImage a)) :=
    ((DbCohSupported X (ptsMap i '' T)).trW_iff' _).2 ⟨_, _, _,
      (shortExact_modulePushforward_of_isClosedImmersion i hi h₁).singleTriangle_distinguished,
      hmem (isCoherent_kernel B S hS W.1 W.2 hM hN a) hk⟩
  have h₄ : (DbCohSupported X (ptsMap i '' T)).trW (G.map (Abelian.image.ι a)) :=
    ((DbCohSupported X (ptsMap i '' T)).trW_iff _).2 ⟨_, _, _,
      (shortExact_modulePushforward_of_isClosedImmersion i hi h₂).singleTriangle_distinguished,
      hmem (isCoherent_cokernel B S hS W.1 W.2 hM hN a) hc⟩
  have h₅ := MorphismProperty.comp_mem _ _ _ h₃ h₄
  rw [← G.map_comp, Abelian.image.fac] at h₅
  exact h₅

/-! ### The structure sheaf of an integral closed subspace -/

section Integral

variable (hX : IsNoetherianSpace X) {f : Y ⟶ X} (hf : IsProperHom f) {i : W ⟶ X}
  (hi : IsClosedImmersion B S hS i.hom) (hW : IsIntegralSpace B S hS W.1)
  (P : ObjectProperty (D B S hS X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  (hP : ∀ T : Set (Pts W), IsClosed T → T ≠ Set.univ → DbCohSupported X (ptsMap i '' T) ≤ P)

/-- The complex `i_*(𝒪_W^n)`, placed in degree `0`.  It is an abbreviation, so that the lemmas on
the functor `singleFunctor _ 0` apply to it. -/
abbrev freePush (i : W ⟶ X) (n : ℕ) : D B S hS X :=
  (DerivedCategory.singleFunctor _ 0).obj ((modulePushforward B S hS i).obj
    (biproduct (C := Space.Modules.{u, u} B S hS W.1 W.2) fun _ : Fin n ↦ SheafOfModules.unit _))

/-- The complex `i_*(𝒪_W^0)` is zero. -/
theorem isZero_freePush_zero (i : W ⟶ X) : IsZero (freePush i 0) :=
  (DerivedCategory.singleFunctor _ 0).map_isZero ((modulePushforward B S hS i).map_isZero
    ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j ↦ j.elim0)))

/-- The sum of `n` copies of `M` as a sum of copies of the sum of one copy. -/
private def biproductConstIso {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    (M : C) (n : ℕ) : (⨁ fun _ : Fin n ↦ M) ≅ ⨁ fun _ : Fin n ↦ ⨁ fun _ : Fin 1 ↦ M :=
  biproduct.mapIso fun _ ↦ (biproductUniqueIso fun _ : Fin 1 ↦ M).symm

/-- For `1 ≤ n` an object is a direct summand of the sum of `n` copies of it. -/
private def retractBiproductConst {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    (M : C) {n : ℕ} (hn : 1 ≤ n) : Retract (⨁ fun _ : Fin 1 ↦ M) (⨁ fun _ : Fin n ↦ M) :=
  (Retract.ofIso (biproductUniqueIso fun _ : Fin 1 ↦ M)).trans
    { i := biproduct.ι (fun _ : Fin n ↦ M) ⟨0, hn⟩
      r := biproduct.π (fun _ : Fin n ↦ M) ⟨0, hn⟩ }

/-- The complex `i_*(𝒪_W^n)` is the sum of `n` copies of `i_*𝒪_W`. -/
theorem nonempty_freePush_iso_biproduct (i : W ⟶ X) (n : ℕ) :
    Nonempty (freePush i n ≅ ⨁ fun _ : Fin n ↦ freePush i 1) :=
  have := additive_modulePushforward B S hS i
  ⟨(DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).mapIso
    ((modulePushforward B S hS i).mapIso (biproductConstIso _ n) ≪≫
      (modulePushforward B S hS i).mapBiproduct _) ≪≫
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).mapBiproduct _⟩

/-- For `1 ≤ n` the complex `i_*𝒪_W` is a direct summand of `i_*(𝒪_W^n)`. -/
theorem nonempty_retract_freePush (i : W ⟶ X) {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (Retract (freePush i 1) (freePush i n)) :=
  ⟨((retractBiproductConst _ hn).map (modulePushforward B S hS i)).map
    (DerivedCategory.singleFunctor _ 0)⟩

omit [P.IsClosedUnderIsomorphisms] in
include hX hf hi hW hP in
/-- Let `P` be a triangulated subcategory of `D(X)` which contains `D^b_{coh,T}(X)` for every closed
subset `T ≠ |W|` of `|W|`.  Then a coherent module `F` on the generic fibre gives a coherent module
`G` on `Y`, supported over `W`, such that `H^q(Rf_* G)` and `i_*(𝒪_W^{n_q})` differ by cones in such
a subcategory `D^b_{coh,T}(X)`. -/
theorem exists_isCoherent_forall_trW {η : Pts W} (hη : IsGenericPoint η Set.univ)
    {r : Representative X} (hr : r.Represents (ptsMap i η)) [Mono r.hom.hom]
    {F : Space.Modules.{u, u} B S hS (pullback f r.hom).1 (pullback f r.hom).2}
    (hF : IsCoherent B S hS (pullback f r.hom).1 (pullback f r.hom).2 F) :
    ∃ G : Space.Modules.{u, u} B S hS Y.1 Y.2, IsCoherent B S hS Y.1 Y.2 G ∧
      supportedModules B S hS Y (ptsMap f ⁻¹' Set.range (ptsMap i)) G ∧
      (∀ q : ℕ, ∃ (K : D B S hS X) (a : K ⟶ (DerivedCategory.singleFunctor _ 0).obj
          ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj
            ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj G))))
        (b : K ⟶ freePush i (Module.finrank r.carrier
          (fieldCohomology (pullback.snd f r.hom) F q))),
        DbCohSupported X (Set.range (ptsMap i)) K ∧ P.trW a ∧ P.trW b) ∧
      ∀ q : ℤ, q < 0 → IsZero ((DerivedCategory.homologyFunctor _ q).obj
        ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj G))) := by
  obtain ⟨G, T, hG, hGs, hT, hTne, h, hneg⟩ :=
    exists_isCoherent_forall_homology_push_iso hX hf hi hW hη hr hF
  refine ⟨G, hG, hGs, fun q ↦ ?_, hneg⟩
  obtain ⟨N, M, a, b, hN, hM, ⟨e⟩, h₁, h₂, h₃, h₄⟩ := h q
  have hle := ObjectProperty.trW_monotone (hP T hT hTne)
  have hu := hle _ (trW_map_modulePushforward hX hi hT hM hN a h₁ h₂)
  have hW' : IsNoetherianSpace W := BaseChange.isNoetherianSpace_of_isProperHom i hX
    (isProper_of_isClosedImmersion B S hS W.2 X.2 i.hom hi)
  have : Fact _ := ⟨hW'.2.2⟩
  have hv := hle _ (trW_map_modulePushforward hX hi hT hM
    (isCoherent_biproductConst B S hS W.1 W.2 _ (isCoherent_structureSheaf B S hS W.1 W.2) _)
    b h₃ h₄)
  have he := P.trW_of_isIso ((DerivedCategory.singleFunctor _ 0).mapIso e.symm).hom
  have hK := dbCohSupported_singleAt hX 0 ((Duality.coh_iff_isCoherent X _).2
    (isCoherent_modulePushforward_of_isClosedImmersion B S hS hX.2.2 i hi _ hM))
    (supportOfSheaf_modulePushforward_subset_of_isClosed B S hS i M _
      (isClosedEmbedding_ptsMap_of_isClosedImmersion i hi).isClosed_range
      fun x _ ↦ Set.mem_range_self x)
  exact ⟨_, _, _, hK, MorphismProperty.comp_mem _ _ _ hu he, hv⟩

end Integral

end FourierMukai.DirectImageLocalization

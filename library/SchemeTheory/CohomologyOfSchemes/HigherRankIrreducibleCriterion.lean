/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/HigherRankIrreducibleCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.AbelianExact
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.IdealPowers
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicPro
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.CohomologyOfSchemes.StalkBridge.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.Functoriality
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
import SchemeTheory.Divisors.ReflexiveExtensionGate.Basic
import SchemeTheory.Divisors.TwistedSheaf.NowhereDenseDrop
import SchemeTheory.Varieties.EulerCharDirectSum.Basic
import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# Coherent modules with support in an irreducible closed subset

Let `X` be a Noetherian scheme and `Z₀` an irreducible closed subset with generic point `ξ`.

## Main results

* `DCAG.AlgebraicGeometry.HigherRankIrreducibleDevissage.property_irreducible_higher_rank`: a
  criterion for a property of coherent modules to hold for all coherent modules with support in
  `Z₀`.

## References

* [Stacks Project, Tag 01YL](https://stacks.math.columbia.edu/tag/01YL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Opposite
open DCAG.AlgebraicGeometry.CoherentDevissage
open _root_.AlgebraicGeometry.ClosedImmersionCoherentImage
  (isCoherent_ideal isCoherent_pushforward_ideal)

universe u

namespace DCAG.AlgebraicGeometry.HigherRankIrreducibleDevissage

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules.Hom
attribute [local instance_reducible] TopCat.Sheaf

/-! ### Multiples by powers of an ideal -/

private lemma subsheaf_le_idealPowerMultiple {X : Scheme.{u}} {M : X.Modules}
    (I : X.IdealSheafData) (n : ℕ) (H : M.Submodule)
    (h : ∀ (U : X.affineOpens) (s : Γ(H.toSheafOfModules, U.1)),
      (Scheme.Modules.Hom.app H.ι U.1 s : Γ(M, U.1)) ∈
        I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) Γ(M, U.1))) :
    H ≤ DCAG.Algebraization.idealPowerMultiple I n M := by
  apply DCAG.Algebraization.submodule_le_of_affine
  intro U
  apply IsConcreteLE.le_iff.mpr
  intro s hs
  have hgen : I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) Γ(M, U.1)) ≤
      (DCAG.Algebraization.idealPowerMultiple I n M).toSubmodule.obj (op U.1) :=
    (DCAG.Algebraization.idealPowerMultiple_le_iff I n M
      (DCAG.Algebraization.idealPowerMultiple I n M)).mp le_rfl U
  exact IsConcreteLE.le_iff.mp hgen (h U ⟨s, hs⟩)

private lemma comp_eq_zero_of_le_idealPowerMultiple {X : Scheme.{u}}
    (J : X.IdealSheafData) (n : ℕ) {G Q : X.Modules} (q : G ⟶ Q)
    (hq : DCAG.Algebraization.idealPowerMultiple J n Q = ⊥)
    (H : G.Submodule) (hH : H ≤ DCAG.Algebraization.idealPowerMultiple J n G) :
    H.ι ≫ q = 0 := by
  have h := SheafOfModules.Submodule.le_iff.mp
    (hH.trans (DCAG.Algebraization.idealPowerMultiple_le_sheafSubmoduleComap J n q ⊥ hq.le))
  refine hom_ext_apply fun U s => ?_
  have hs := h U s.property
  change (q.val.app U).hom s.val ∈ (⊥ : Q.Submodule).toSubmodule.obj U at hs
  rwa [SheafOfModules.Submodule.bot_obj] at hs

/-! ### Ideals under an isomorphism of schemes -/

private lemma isIso_unitToPushforward_of_isIso {Z X : Scheme.{u}} (e : Z ⟶ X) [IsIso e] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit e.toRingCatSheafHom) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  change IsIso (((forget₂ CommRingCat RingCat) ⋙ forget₂ RingCat Ab).map (e.app U))
  infer_instance

private lemma exists_ideal_pushforward_iso_of_isIso {Z X : Scheme.{u}} [IsLocallyNoetherian X]
    (e : Z ⟶ X) [IsIso e] (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    [H.toSheafOfModules.IsQuasicoherent] :
    ∃ K : (SheafOfModules.unit X.ringCatSheaf).Submodule, K.toSheafOfModules.IsQuasicoherent ∧
      Nonempty ((Scheme.Modules.pushforward e).obj H.toSheafOfModules ≅ K.toSheafOfModules) := by
  have hmono : Mono H.ι := SheafOfModules.Submodule.instMonoι H
  have hc := isCoherent_pushforward_ideal e H
  let α : (Scheme.Modules.pushforward e).obj (SheafOfModules.unit Z.ringCatSheaf) ≅
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    (@asIso _ _ _ _ (SheafOfModules.unitToPushforwardObjUnit e.toRingCatSheafHom)
      (isIso_unitToPushforward_of_isIso e)).symm
  have hαmono : Mono α.hom := mono_of_mono_fac α.hom_inv_id
  let f : (Scheme.Modules.pushforward e).obj H.toSheafOfModules ⟶
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    (Scheme.Modules.pushforward e).map H.ι ≫ α.hom
  have : Mono f := @mono_comp _ _ _ _ _ ((Scheme.Modules.pushforward e).map H.ι)
    inferInstance α.hom hαmono
  obtain ⟨K, ⟨α⟩⟩ := exists_submodule_iso_of_mono f
  have : _root_.SheafOfModules.IsCoherent K.toSheafOfModules := isCoherent_of_iso α.symm
  exact ⟨K, SheafOfModules.isQuasicoherent_of_isCoherent K.toSheafOfModules, ⟨α⟩⟩

/-! ### The steps of the dévissage -/

section Property

variable {X : Scheme.{u}} [IsNoetherian X] (P : X.Modules → Prop) (T : Set X)
  (hzero : P (⊤_ X.Modules))
  (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
    S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
  (hsum : ∀ F : X.Modules, F.IsCoherent → (∃ n : ℕ, P (∏ᶜ (fun _ : Fin (n + 1) => F))) → P F)
  (hideal : ∀ (I : X.IdealSheafData) [IsIntegral I.subscheme],
    (I.support : Set X) ⊆ T → (I.support : Set X) ≠ T →
    ∀ (H : (SheafOfModules.unit I.subscheme.ringCatSheaf).Submodule)
      [H.toSheafOfModules.IsQuasicoherent],
      P ((Scheme.Modules.pushforward I.subschemeι).obj H.toSheafOfModules))

include hext in
/-- Let `P` hold, for every ideal `J` with `J_ξ = 𝒪_ξ`, for a submodule `G' ⊆ J G` with `G'_ξ =
G_ξ`.  Then `P` holds for every coherent submodule of `G` with the same stalk at `ξ`. -/
private theorem property_of_mono_of_notMem_supp_cokernel (ξ : X)
    (hsmall : ∀ Q : X.Modules, Q.IsCoherent →
      SheafOfModules.supp Q ⊆ T → ξ ∉ SheafOfModules.supp Q → P Q)
    {G : X.Modules} (hGc : G.IsCoherent) (hGs : SheafOfModules.supp G ⊆ T)
    (hGJ : ∀ J : X.IdealSheafData, ξ ∉ J.support →
      ∃ G' : G.Submodule, G'.toSheafOfModules.IsQuasicoherent ∧
        (∀ (U : X.affineOpens) (s : Γ(G'.toSheafOfModules, U.1)),
          (Scheme.Modules.Hom.app G'.ι U.1 s : Γ(G, U.1)) ∈
            J.ideal U • (⊤ : Submodule Γ(X, U.1) Γ(G, U.1))) ∧
        Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab ξ).map
          (Scheme.Modules.Hom.mapPresheaf G'.ι)).hom) ∧
        P G'.toSheafOfModules)
    {M : X.Modules} (hMc : M.IsCoherent) (f : M ⟶ G) [Mono f]
    (hf : ξ ∉ SheafOfModules.supp (cokernel f)) : P M := by
  have hQc : (cokernel f).IsCoherent := DCAG.SheafOfModules.isCoherent_cokernel f
  let J := Scheme.IdealSheafData.vanishingIdeal
    ⟨SheafOfModules.supp (cokernel f), AlgebraicGeometry.Scheme.Modules.isClosed_supp_cokernel f
      _root_.SheafOfModules.IsCoherent.isFiniteType⟩
  have hJs : (J.support : Set X) = SheafOfModules.supp (cokernel f) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  obtain ⟨n, hn⟩ :=
    (AlgebraicGeometry.exists_idealPowerMultiple_eq_bot_iff_supp_subset (cokernel f) J).2
      hJs.symm.subset
  have hJn : ξ ∉ (J ^ n).support := by
    cases n with
    | zero => exact fun h => h
    | succ n => exact fun h => hf (hJs ▸ h)
  obtain ⟨H, hHq, hHJ, hHξ, hHP⟩ := hGJ (J ^ n) hJn
  have : Mono H.ι := SheafOfModules.Submodule.instMonoι H
  have hHc : H.toSheafOfModules.IsCoherent := CoherentSubquotients.isCoherent_of_mono H.ι
  have hw : H.ι ≫ cokernel.π f = 0 := comp_eq_zero_of_le_idealPowerMultiple J n (cokernel.π f) hn H
    (subsheaf_le_idealPowerMultiple J n H hHJ)
  let a : H.toSheafOfModules ⟶ M := Abelian.monoLift f H.ι hw
  have haf : a ≫ f = H.ι := Abelian.monoLift_comp f H.ι hw
  have ha : Mono a := mono_of_mono_fac haf
  exact property_of_mono_of_cokernel P hext a hHc hMc hHP (hsmall (cokernel a)
    (DCAG.SheafOfModules.isCoherent_cokernel a)
    ((supp_subset_of_epi (cokernel.π a)).trans ((supp_subset_of_mono f).trans hGs))
    (notMem_supp_cokernel_of_stalk_surjective a ξ (stalk_surjective_of_comp a f ξ (by rwa [haf]))))

include hzero hext hideal in
/-- The property `P` holds for the direct images of the quasi-coherent ideals of an integral closed
subscheme with image strictly contained in `T`. -/
private theorem property_pushforward_of_range_ne {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] (hi : Set.range i ⊆ T) (hi' : Set.range i ≠ T)
    (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule) [H.toSheafOfModules.IsQuasicoherent] :
    P ((Scheme.Modules.pushforward i).obj H.toSheafOfModules) := by
  have : IsLocallyNoetherian i.image := LocallyOfFiniteType.isLocallyNoetherian i.imageι
  have : IsIntegral i.image := IsIntegral.of_isIso i.toImage
  obtain ⟨K, hKq, ⟨e⟩⟩ := exists_ideal_pushforward_iso_of_isIso i.toImage H
  have hs : (i.ker.support : Set X) = Set.range i := by
    rw [i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  exact property_of_iso P hzero hext
    ((Scheme.Modules.pushforward i.imageι).mapIso e.symm ≪≫
      (Scheme.Modules.pushforwardComp i.toImage i.imageι).app H.toSheafOfModules ≪≫
      (Scheme.Modules.pushforwardCongr i.toImage_imageι).app H.toSheafOfModules)
    (isCoherent_pushforward_ideal i.imageι K) (hideal i.ker (by rwa [hs]) (by rwa [hs]) K)

include hzero hext hideal in
/-- The property `P` holds for the coherent modules with support in `T` whose support does not
contain `ξ`. -/
private theorem property_of_notMem_supp (ξ : X) (hξ : ξ ∈ T) (F : X.Modules) (hF : F.IsCoherent)
    (hFT : SheafOfModules.supp F ⊆ T) (hFξ : ξ ∉ SheafOfModules.supp F) : P F :=
  property_of_supp_subset P hzero hext (SheafOfModules.supp F)
    (fun i _ _ hi H _ _ => property_pushforward_of_range_ne P T hzero hext hideal i (hi.trans hFT)
      (fun h => hFξ (hi (h.symm ▸ hξ))) H) F hF le_rfl

omit [AlgebraicGeometry.IsNoetherian X] in
include hzero hext hsum in
private theorem property_of_coproduct (F : X.Modules) (m : ℕ) (hF : F.IsCoherent)
    (hP : P (∐ fun _ : Fin (m + 1) => F)) : P F := by
  have : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  exact hsum F hF ⟨m, property_of_iso P hzero hext
    ((biproduct.isoCoproduct fun _ : Fin (m + 1) => F).symm ≪≫ biproduct.isoProduct _)
    (DCAG.SheafOfModules.isCoherent_sigma _ fun _ => hF) hP⟩

section Coproduct

variable {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

omit [AlgebraicGeometry.IsNoetherian X] in
/-- Let `A ⟶ B` be a monomorphism which is an isomorphism on the stalks at `x`.  The direct image of
the homomorphism of the sums of `n` copies is an isomorphism on the stalks at the image of `x`. -/
private theorem isIso_stalk_pushforward_sigmaMap {A B : Z.Modules} (a : B ⟶ A) (x : Z) (n : ℕ)
    [IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map (Scheme.Modules.Hom.mapPresheaf a))] :
    IsIso ((TopCat.Presheaf.stalkFunctor Ab (i x)).map (Scheme.Modules.Hom.mapPresheaf
      ((Scheme.Modules.pushforward i).map (Limits.Sigma.map fun _ : Fin n => a)))) := by
  let S := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (i x)
  have : HasFiniteBiproducts (SheafOfModules.{u} Z.ringCatSheaf) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have : (Scheme.Modules.toPresheaf X).Additive := Functor.additive_of_preserves_binary_products _
  have : PreservesBinaryBiproducts (TopCat.Presheaf.stalkFunctor Ab.{u} (i x)) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (TopCat.Presheaf.stalkFunctor Ab.{u} (i x)).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  have : IsIso ((Scheme.Modules.pushforward i ⋙ S).map a) := isIso_stalk_pushforward_map i a x
  exact IrreducibleDevissage.isIso_map_sigmaMap (Scheme.Modules.pushforward i ⋙ S)
    (fun _ : Fin n => a) fun _ => this

include hzero hext hsum in
/-- Let `B ⊆ A` be ideals of an integral closed subscheme with the same stalk at the generic point,
such that the direct image of the sum of `n + 1` copies of `A` is a submodule of `G` with the same
stalk at `ξ`.  If `P` holds for these submodules of `G`, then it holds for the direct image of `B`.
-/
private theorem property_pushforward_of_mono_of_coproduct [IsIntegral Z] {G : X.Modules}
    (hmono : ∀ M : X.Modules, M.IsCoherent → ∀ (f : M ⟶ G) [Mono f],
      i (genericPoint Z) ∉ SheafOfModules.supp (cokernel f) → P M)
    (n : ℕ) {A B : Z.Modules} (hBc : B.IsCoherent)
    (ψ : (Scheme.Modules.pushforward i).obj (∐ fun _ : Fin (n + 1) => A) ⟶ G) [Mono ψ]
    [IsIso ((TopCat.Presheaf.stalkFunctor Ab (i (genericPoint Z))).map
      (Scheme.Modules.Hom.mapPresheaf ψ))] (a : B ⟶ A) [Mono a]
    [IsIso ((TopCat.Presheaf.stalkFunctor Ab (genericPoint Z)).map
      (Scheme.Modules.Hom.mapPresheaf a))] :
    P ((Scheme.Modules.pushforward i).obj B) := by
  let L := Scheme.Modules.pushforward i
  let S := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (i (genericPoint Z))
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have : HasFiniteBiproducts Z.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  let α := Limits.Sigma.map (fun _ : Fin (n + 1) => a)
  have hα : Mono α := by dsimp [α]; infer_instance
  let f := L.map α ≫ ψ
  have hf : Mono f := by dsimp [f]; infer_instance
  have hfst : IsIso (S.map f) := by
    have h₁ : IsIso (S.map (L.map α)) :=
      isIso_stalk_pushforward_sigmaMap i a (genericPoint Z) (n + 1)
    have h₂ : IsIso (S.map ψ) := inferInstanceAs (IsIso
      ((TopCat.Presheaf.stalkFunctor Ab (i (genericPoint Z))).map
        (Scheme.Modules.Hom.mapPresheaf ψ)))
    dsimp [f]
    rw [S.map_comp]
    infer_instance
  have hBs : (∐ fun _ : Fin (n + 1) => B).IsCoherent :=
    DCAG.SheafOfModules.isCoherent_sigma _ fun _ => hBc
  have hLBs : (L.obj (∐ fun _ : Fin (n + 1) => B)).IsCoherent :=
    FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i _
  have hP := hmono _ hLBs f (notMem_supp_cokernel_of_stalk_surjective f _
    ((AddCommGrpCat.epi_iff_surjective (S.map f)).mp inferInstance))
  exact property_of_coproduct P hzero hext hsum (L.obj B) n
    (FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i B)
    (property_of_iso P hzero hext (PreservesCoproduct.iso L fun _ : Fin (n + 1) => B) hLBs hP)

include hzero hext hsum in
/-- Let the direct image of a sum of copies of an ideal of `Z` be a submodule of `G` with the same
stalk at the image of the generic point.  Then `P` holds for the direct images of the nonzero ideals
of `Z`. -/
private theorem property_pushforward_of_generic_coproduct [IsIntegral Z] (hi : Set.range i ⊆ T)
    (hsmall : ∀ Q : X.Modules, Q.IsCoherent →
      SheafOfModules.supp Q ⊆ T → i (genericPoint Z) ∉ SheafOfModules.supp Q → P Q)
    {G : X.Modules} (hGξ : i (genericPoint Z) ∈ SheafOfModules.supp G)
    (hmono : ∀ M : X.Modules, M.IsCoherent → ∀ (f : M ⟶ G) [Mono f],
      i (genericPoint Z) ∉ SheafOfModules.supp (cokernel f) → P M)
    (r : ℕ) (A : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    (hAc : A.toSheafOfModules.IsCoherent)
    (ψ : (Scheme.Modules.pushforward i).obj (∐ fun _ : Fin r => A.toSheafOfModules) ⟶ G)
    [Mono ψ]
    [IsIso ((TopCat.Presheaf.stalkFunctor Ab (i (genericPoint Z))).map
      (Scheme.Modules.Hom.mapPresheaf ψ))]
    (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    [H.toSheafOfModules.IsQuasicoherent] (hH₀ : ¬ IsZero H.toSheafOfModules) :
    P ((Scheme.Modules.pushforward i).obj H.toSheafOfModules) := by
  let L := Scheme.Modules.pushforward i
  have hne : ¬ IsZero (∐ fun _ : Fin r => (A.toSheafOfModules : Z.Modules)) := fun h => by
    have hMξ := mem_supp_of_stalk_surjective ψ _
      ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance) hGξ
    rw [_root_.SheafOfModules.supp_eq_empty_of_isZero (L.map_isZero h)] at hMξ
    exact hMξ
  have hA₀ : ¬ IsZero A.toSheafOfModules := fun hz => hne (isZero_coproduct _ fun _ => hz)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (fun h => hne (isZero_coproduct _ fun j => Fin.elim0 (h ▸ j)) : r ≠ 0)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨B, hBc, a, b, ha, hb, haξ, hbξ⟩ :=
    exists_ideal_mono_isIso_stalk A H hAc (isCoherent_ideal i H) hA₀ hH₀
  have hPB := property_pushforward_of_mono_of_coproduct P hzero hext hsum i hmono n hBc ψ a
  have hLB : (L.obj B.toSheafOfModules).IsCoherent :=
    FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i _
  have hLH := isCoherent_pushforward_ideal i H
  have := isIso_stalk_pushforward_map i b (genericPoint Z)
  exact property_of_mono_of_cokernel P hext (L.map b) hLB hLH hPB (hsmall _
    (DCAG.SheafOfModules.isCoherent_cokernel (L.map b))
    ((supp_subset_of_epi (cokernel.π (L.map b))).trans
      ((supp_pushforward_subset_range i H.toSheafOfModules).trans hi))
    (notMem_supp_cokernel_of_stalk_surjective (L.map b) _
      ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance)))

end Coproduct

end Property

/-! ### The criterion -/

attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape in
/-- **Stacks 01YL.** Let `X` be a Noetherian scheme, `Z₀` an irreducible closed subset with generic
point `ξ`, and `P` a property of the coherent modules on `X` such that `P` holds for the zero module
and for the direct images of the quasi-coherent ideals of the integral closed subschemes strictly
contained in `Z₀`, is stable under extensions, and holds for `F` if it holds for a power `F^{n +
1}`.  Suppose that there is a coherent module `G` with support `Z₀` whose stalk at `ξ` is
annihilated by the maximal ideal, and for every ideal `J` with `J_ξ = 𝒪_ξ` a quasi-coherent
submodule `G' ⊆ J G` with `G'_ξ = G_ξ` and `P G'`.  Then `P` holds for the coherent modules with
support in `Z₀`. -/
@[stacks 01YL]
public theorem property_irreducible_higher_rank
    (X : Scheme.{u}) [IsNoetherian X]
    (Z₀ : Set X) (hZ₀ : IsClosed Z₀)
    (ξ : X) (hξ : IsGenericPoint ξ Z₀)
    (P : X.Modules → Prop)
    (hzero : P (⊤_ X.Modules))
    (hext : ∀ (S : ShortComplex X.Modules), S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      P S.X₁ → P S.X₃ → P S.X₂)
    (hsum : ∀ (F : X.Modules), F.IsCoherent →
      (∃ n : ℕ, P (∏ᶜ (fun _ : Fin (n + 1) => F))) → P F)
    (hproper : ∀ (I : X.IdealSheafData) [IsIntegral I.subscheme],
      (I.support : Set X) ⊆ Z₀ → (I.support : Set X) ≠ Z₀ →
      ∀ (H : (SheafOfModules.unit I.subscheme.ringCatSheaf).Submodule)
        [H.toSheafOfModules.IsQuasicoherent],
        P ((Scheme.Modules.pushforward I.subschemeι).obj H.toSheafOfModules))
    (hgeneric : ∃ (G : X.Modules), G.IsCoherent ∧
      (∀ x : X, x ∈ Z₀ ↔ Nontrivial (G.presheaf.stalk x)) ∧
      DCAG.ClosedImmersion.StalkKilledByMaximalIdeal G ξ ∧
      (∀ (J : X.IdealSheafData), ξ ∉ J.support →
        ∃ (G' : G.Submodule),
          G'.toSheafOfModules.IsQuasicoherent ∧
          (∀ (U : X.affineOpens) (s : Γ(G'.toSheafOfModules, U.1)),
            (Scheme.Modules.Hom.app G'.ι U.1 s : Γ(G, U.1)) ∈
              J.ideal U • (⊤ : Submodule Γ(X, U.1) Γ(G, U.1))) ∧
          Function.Surjective
            (((TopCat.Presheaf.stalkFunctor Ab ξ).map
              (Scheme.Modules.Hom.mapPresheaf G'.ι)).hom) ∧
          P G'.toSheafOfModules)) :
    ∀ (F : X.Modules), F.IsCoherent →
      (∀ x : X, Nontrivial (F.presheaf.stalk x) → x ∈ Z₀) → P F := by
  obtain ⟨G, hGc, hGsupport, hGann, hGJ⟩ := hgeneric
  have hGs : SheafOfModules.supp G ⊆ Z₀ := fun x hx =>
    (hGsupport x).mpr ((SheafOfModules.mem_supp_iff_nontrivial_stalk G x).mp hx)
  have hGξ : ξ ∈ SheafOfModules.supp G :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk G ξ).mpr ((hGsupport ξ).mp hξ.mem)
  have hsmall := property_of_notMem_supp P Z₀ hzero hext hproper ξ hξ.mem
  intro F hF hFs
  refine property_of_supp_subset P hzero hext Z₀ (fun {Z} i _ _ hi H _ hH₀ => ?_) F hF
    fun x hx => hFs x ((SheafOfModules.mem_supp_iff_nontrivial_stalk F x).mp hx)
  by_cases heq : Set.range i = Z₀
  · have hgen : IsGenericPoint (i (genericPoint Z)) Z₀ := by
      have h := (genericPoint_spec Z).image i.continuous
      rwa [Set.image_univ, heq, hZ₀.closure_eq] at h
    obtain rfl : i (genericPoint Z) = ξ := hgen.eq hξ
    obtain ⟨r, A, hAc, -, ψ, hψ, U, hU, hψU⟩ :=
      DCAG.ClosedImmersion.exists_idealCoproduct_pushforward_mono_isIso_near_genericPoint
        i (genericPoint Z) (genericPoint_spec Z) G hGann
    have hψst := isIso_stalk_of_isIso_restrict ψ U (i (genericPoint Z)) hU
    exact property_pushforward_of_generic_coproduct P Z₀ hzero hext hsum i hi hsmall hGξ
      (fun M hM f _ => property_of_mono_of_notMem_supp_cokernel P Z₀ hext _ hsmall hGc hGs hGJ hM f)
      r A hAc ψ H hH₀
  · exact property_pushforward_of_range_ne P Z₀ hzero hext hproper i hi heq H

end DCAG.AlgebraicGeometry.HigherRankIrreducibleDevissage

end

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.AlgebraSpectra
public import FourierMukai.DirectImageLocalization.PhantomCriterion
public import FourierMukai.ForStacks.RingTheory.Henselian.CompletionStrictHenselization
import FourierMukai.DirectImageLocalization.FiniteFlatBase
import FourierMukai.DirectImageLocalization.Limits.Factorization
import FourierMukai.ForStacks.Algebra.StagesColimitAbove
import FourierMukai.ForStacks.Algebra.StagesColimitTensor
import FourierMukai.Tags.Attribute

/-!
# Descent of full faithfulness along the strict henselization

Let `R` be a henselian Noetherian local ring with strict henselization `A`, and `f : Y ⟶ Spec R` a
proper morphism with `𝒪 ≅ Rf_*𝒪_Y`.  If the functor `Φ` of the base change of `f` to `A` is fully
faithful over the closed point, then so is the functor of `f`.

The ring `A` is the colimit of finite étale local `R`-algebras `C j`.  A morphism `α` killed by
`Rf_*` factors on the base change to `A` through an object killed by the direct image, hence it does
so on the base change to some `C j`.  As `C j` is finite and flat over `R`, the factorization
descends to `Y`.

## Main results

* `FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_isStagesColimit`: the
  descent along a directed colimit of finite flat local algebras.
* `FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_isHenselization`: the
  descent along the strict henselization.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 5.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00DV, 00U3, 05UT, 00HR, 05CK and 058L.

## Tags

strict henselization, derived direct image, Verdier quotient, fully faithful
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PullbackData
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing AlgebraicGeometry.BigFppfOver

universe u

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

section

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {R A : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [IsLocalRing A]
  [IsNoetherianRing A] [Algebra R A]
  {T T' : BigFppfOver B S hS} {c : T' ⟶ T} {e : (toScheme B S hS).obj T ≅ Spec (.of R)}
  {e' : (toScheme B S hS).obj T' ≅ Spec (.of A)} {Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ Space.yonedaSpace B S hS T}
  {x : Pts (Space.yonedaSpace B S hS T)} {x' : Pts (Space.yonedaSpace B S hS T')}

/-- The spectrum of a local ring has a closed point. -/
theorem exists_isClosedPt {R : Type u} [CommRing R] [IsLocalRing R] {T : BigFppfOver B S hS}
    (e : (toScheme B S hS).obj T ≅ Spec (.of R)) :
    ∃ x : Pts (Space.yonedaSpace B S hS T), IsClosedPt x := by
  let θ := (schemePointsHomeomorph B S hS T).trans e.schemeIsoToHomeo
  refine ⟨θ.symm (closedPoint R), ?_⟩
  have h := (isClosed_singleton_closedPoint R).preimage θ.continuous
  rw [← Homeomorph.image_symm] at h
  exact (congrArg IsClosed (Set.image_singleton (f := θ.symm))).mp h

section System

variable {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J] {C : J → Type u}
  [∀ j, CommRing (C j)] [∀ j, Algebra R (C j)] (hC : ∀ j, B.Contains (Spec (.of (C j))))
  (map : ∀ {i j}, i ≤ j → C i →ₐ[R] C j) (map_id : ∀ j, map (le_refl j) = AlgHom.id R (C j))
  (map_comp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (map h').comp (map h) = map (h.trans h'))
  (hflat : ∀ i j (h : i ≤ j), (map h : C i →+* C j).Flat)
  (φ : ∀ j, C j →ₐ[R] A) (hφ : Stacks.IsStagesColimit (fun _ _ h x ↦ map h x) (fun j x ↦ φ j x))

omit [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing A] [IsNoetherianRing A] [Nonempty J] in
include map_id map_comp hflat hφ in
/-- The colimit of a directed system of algebras with flat transition maps is flat over every
stage ([Stacks, Tag 05UT]). -/
private theorem flat_of_isStagesColimit (j : J) : (φ j : C j →+* A).Flat := by
  have := Stacks.isDirectedOrder_above j
  have : Nonempty {k // j ≤ k} := ⟨⟨j, le_rfl⟩⟩
  exact Stacks.IsStagesColimit.flat_ringHom
    (ρ := fun k : {k // j ≤ k} ↦ (map k.2 : C j →+* C k))
    (f := fun k l h ↦ (map h : C k →+* C l)) (φ := fun k ↦ (φ k : C k →+* A))
    (fun k l h x ↦ DFunLike.congr_fun (map_comp _ _ _ k.2 h) x)
    (fun k x ↦ hφ.ι_trans _ _ k.2 x) (fun k x ↦ DFunLike.congr_fun (map_id k) x)
    (fun _ _ _ h h' x ↦ DFunLike.congr_fun (map_comp _ _ _ h h') x) (hφ.above j)
    fun k ↦ hflat j k k.2

omit [IsLocalRing R] [IsLocalRing A] in
include map_id hflat in
/-- The case of the spectra of algebras `C j` over a Noetherian ring `R` of the descent of a
factorization to a stage. -/
private theorem exists_comp_eq_pull_toBase_map_spectraSystem [∀ j, Module.Finite R (C j)]
    (hc : (toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)))
    {Sys : LimitSystem T J} (hSys : Sys = spectraSystem e e' hc hC map map_comp φ
      fun i j h ↦ AlgHom.ext (hφ.ι_trans i j h))
    (hY : IsNoetherianSpace Y) (hf : IsFiniteType B S hS f.hom) {E F : D B S hS Y} (α : E ⟶ F)
    (hE : ∀ j, DbCoh _ ((pull ((baseChangeSystem f Sys).toBase j)).obj E))
    (hF : ∀ j, DbCoh _ ((pull ((baseChangeSystem f Sys).toBase j)).obj F))
    {C' : D B S hS (baseChangeSystem f Sys).limit} (hC' : DbCoh _ C')
    {γ' : (pull (baseChangeSystem f Sys).limitToBase).obj E ⟶ C'}
    {β' : C' ⟶ (pull (baseChangeSystem f Sys).limitToBase).obj F}
    (h : γ' ≫ β' = (pull (baseChangeSystem f Sys).limitToBase).map α) :
    ∃ (j : J) (D : D B S hS ((baseChangeSystem f Sys).stage j))
      (γ : (pull ((baseChangeSystem f Sys).toBase j)).obj E ⟶ D)
      (β : D ⟶ (pull ((baseChangeSystem f Sys).toBase j)).obj F),
      DbCoh _ D ∧ Nonempty ((pull ((baseChangeSystem f Sys).proj j)).obj D ≅ C') ∧
        γ ≫ β = (pull ((baseChangeSystem f Sys).toBase j)).map α := by
  subst hSys
  let Sys := spectraSystem e e' hc hC map map_comp φ fun i j h ↦ AlgHom.ext (hφ.ι_trans i j h)
  have : IsAffine ((toScheme B S hS).obj T) := .of_isIso e.hom
  have : IsLocallyNoetherian ((toScheme B S hS).obj T) :=
    isLocallyNoetherian_of_isOpenImmersion e.hom
  have (j : J) : IsNoetherianRing (C j) := IsNoetherianRing.of_finite R (C j)
  have (j : J) : IsAffine ((toScheme B S hS).obj (Sys.stage j)) :=
    inferInstanceAs (IsAffine (Spec (.of (C j))))
  have (j : J) : IsLocallyNoetherian ((toScheme B S hS).obj (Sys.stage j)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (C j))))
  have hA : IsAffine ((toScheme B S hS).obj T') := .of_isIso e'.hom
  have hA' : IsLocallyNoetherian ((toScheme B S hS).obj T') :=
    isLocallyNoetherian_of_isOpenImmersion e'.hom
  have : IsAffine ((toScheme B S hS).obj Sys.limit) := hA
  have : IsLocallyNoetherian ((toScheme B S hS).obj Sys.limit) := hA'
  exact exists_comp_eq_pull_toBase_map Sys
    (spectraSystem_transition_self e e' hc hC map map_comp φ _ map_id)
    (isStagesColimit_spectraSystem e e' hc hC map map_comp φ _ hφ)
    (fun i j h ↦ flat_representedAffineCommRingCatHom (specAlgIso e (hC i)) (specAlgIso e (hC j)) _
      (hflat i j h) (toScheme_map_specAlgLift e (hC i) _ (toScheme_map_specAlgHom e (hC j))
        (map h))) hY hf α hE hF hC' h

include hC map_id map_comp hflat hφ in
/-- Let the Noetherian local ring `A` be flat over the Noetherian local ring `R` with `𝔪_R A = 𝔪_A`,
and the colimit of a directed system of finite flat local `R`-algebras `C j` with `𝔪_R C j = 𝔪_{C
j}` and flat transition maps.  Let `f : Y ⟶ Spec R` be proper with `𝒪 ≅ Rf_*𝒪_Y`.  If `Φ` is fully
faithful for the base change of `f` to `A` over the closed point, then it is so for `f`. -/
theorem full_and_faithful_quotientPush_of_isStagesColimit [∀ j, IsLocalRing (C j)]
    [∀ j, Module.Finite R (C j)] [∀ j, Module.Flat R (C j)] [Module.Flat R A]
    (hm : ∀ j, (maximalIdeal R).map (algebraMap R (C j)) = maximalIdeal (C j))
    (hm' : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A)
    (hc : (toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (H : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hT hf
  rw [full_and_faithful_quotientPush_iff hT hf h hx]
  intro E F α hα
  have hq₀ := dbCohSupported_le_inverseImage_pull_fst (f := f) hc hm' hf hx hx'
  obtain ⟨K', hK', γ', β', h'⟩ := (full_and_faithful_quotientPush_iff hT' hp
    (h.pullback_snd_of_flat hc hf) hx').1 H ⟨_, hq₀ _ E.property⟩ ⟨_, hq₀ _ F.property⟩
    (ObjectProperty.homMk ((pull _).map α.hom))
    ((isZero_push_pull_and_map_eq_zero hc hf).2 _ _ α.hom E.property.1.1.2 F.property.1.1.2 hα)
  let Sys := spectraSystem e e' hc hC map map_comp φ fun i j h ↦ AlgHom.ext (hφ.ι_trans i j h)
  have (j : J) : IsNoetherianRing (C j) := IsNoetherianRing.of_finite R (C j)
  have hc' (j) := toScheme_map_specAlgHom e (hC j)
  obtain ⟨y, hy⟩ : ∃ y : ∀ j, Pts (Space.yonedaSpace B S hS (specAlg e (C j) (hC j))),
      ∀ j, IsClosedPt (y j) := ⟨_, fun j ↦ (exists_isClosedPt (specAlgIso e (hC j))).choose_spec⟩
  have hq (j) := dbCohSupported_le_inverseImage_pull_fst (f := f) (hc' j) (hm j) hf hx (hy j)
  obtain ⟨j, D, γ, β, hD, ⟨d⟩, hγβ⟩ := exists_comp_eq_pull_toBase_map_spectraSystem hC map map_id
    map_comp hflat φ hφ hc (Sys := Sys) rfl hY (IsProper.isFiniteType B S hS hf)
    α.hom (fun j ↦ (hq j _ E.property).1) (fun j ↦ (hq j _ F.property).1) K'.property.1
    (γ' := γ'.hom) (β' := β'.hom) (congrArg (·.hom) h')
  let := (φ j : C j →+* A).toAlgebra
  have : Module.Flat (C j) A := flat_of_isStagesColimit map map_id map_comp hflat φ hφ j
  have hmj : (maximalIdeal (C j)).map (algebraMap (C j) A) = maximalIdeal A := by
    rw [← hm j, Ideal.map_map, ← hm']
    exact congrArg (Ideal.map · _) (φ j).comp_algebraMap
  have hD' := supp_subset_and_isZero_push_of_isPullback (isPullback_baseChangeSystem_proj f Sys j)
    (toScheme_map_specAlgLift e (hC j) e' hc (φ j)) hmj
    (isProperHom_snd_and_preimage_eq (hc' j) (hm j) hf hx (hy j)).1 (hy j) hx' hD.1.2
    ((isClosedUnderIsomorphisms_dbCohSupported _ _).of_iso d.symm K'.property).2
    (IsZero.of_iso hK' ((push _).mapIso d))
  exact exists_comp_eq_of_pull_fst (hc' j) (hm j) hY hf hx (hy j) α ⟨hD, hD'.1⟩ hD'.2 hγβ

end System

end

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {T T' : BigFppfOver B S hS} {c : T' ⟶ T} {Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ Space.yonedaSpace B S hS T}
  {x : Pts (Space.yonedaSpace B S hS T)} {x' : Pts (Space.yonedaSpace B S hS T')}

/-- **Lemma 5.5** (`lem:completion-henselian`): let `R` be a henselian Noetherian local ring, `A` a
strict henselization of `R`, and `f : Y ⟶ Spec R` a proper morphism with `𝒪 ≅ Rf_*𝒪_Y`.  If `Φ` is
fully faithful for the base change of `f` to `A` over the closed point, then it is so for `f`.  Here
`T` and `T'` are the schemes `Spec R` and `Spec A` over the base `S`.

Source statement: "Let $(S,\mathfrak{n},k)$ be a henselian Noetherian local ring with closed point
$s$ and $S^{\textrm{sh}}$ be a strict Henselization of $S$ with closed point $s^{\textrm{sh}}$.
Suppose $f\colon Y \to \operatorname{Spec}(S)$ is a proper morphism of Noetherian algebraic spaces
satisfying $\mathcal{O}_{\operatorname{Spec}(S)} \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Denote by $p$
[...] the projection. If $\Phi^{\{s^{\textrm{sh}}\}}_p$ is fully faithful, then $\Phi^{\{s\}}_f$ is
fully faithful."

The space `Y` is Noetherian because it is proper over `Spec R`.  The separable closure `K` of the
residue field lies in the universe of `R`; every separable closure is isomorphic to one of this
kind. -/
@[paper Lan26m "lem:completion-henselian"]
theorem full_and_faithful_quotientPush_of_isHenselization {R A : Type u} [CommRing R]
    [HenselianLocalRing R] [IsNoetherianRing R] [CommRing A] [IsLocalRing A] [Algebra R A]
    (K : Type u) [Field K] [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K]
    [IsHenselization R K A]
    {e : (toScheme B S hS).obj T ≅ Spec (.of R)}
    {e' : (toScheme B S hS).obj T' ≅ Spec (.of A)}
    (hc : (toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (H : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful := by
  obtain ⟨F, map, ι, hét, -, hid, hcomp, hι, hinj, hsurj⟩ :=
    IsHenselization.exists_iUnion_finiteEtale_of_henselianLocalRing (R := R) (K := K) (A := A)
  have := IsHenselization.isNoetherianRing (R := R) (A := A) K
  have : Module.Flat R A := IsHenselization.flat (L := K)
  have hR : B.Contains (Spec (.of R)) := (Scheme.size_congr e).symm.trans_lt T.left.property
  refine full_and_faithful_quotientPush_of_isStagesColimit (C := fun L ↦ F L)
    (fun L ↦ Scheme.size_Spec_lt_of_finiteType B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit R _ hR)
    map hid (fun _ _ _ h h' ↦ hcomp _ _ _ h h') (fun L L' h ↦ ?_) ι
    ⟨hι, hsurj, fun L s s' h ↦ ⟨L, le_rfl, congrArg _ (hinj L h)⟩⟩
    (fun L ↦ Algebra.FormallyUnramified.map_maximalIdeal)
    (IsHenselization.map_maximalIdeal (L := K)) hc hf h hT hT' hp hx hx' H
  let := (map h).toRingHom.toAlgebra
  have : Algebra.Etale (F L) (F L') := hét L L' h
  exact RingHom.flat_algebraMap_iff.2 inferInstance

end FourierMukai.DirectImageLocalization

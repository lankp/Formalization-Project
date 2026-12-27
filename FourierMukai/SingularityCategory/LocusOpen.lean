/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Points.ClosedPoints
public import FourierMukai.BaseChange.Adjoints.Basic
public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.Generators
public import FourierMukai.Perfectness.Locality.FlatDescent
public import FourierMukai.Perfectness.Locus.IsOpen
public import FourierMukai.SingularityCategory.GermIndependence

/-!
# Openness of the singular Fourier–Mukai loci

Let `E` be a kernel on `Y₁ ×_{S'} Y₂` as in Setup 4.2 of [Lan26g], and let `U₁ ⊆ |Y₁|` be the set of
points at which the derived fibre of the cone of the unit `η_{G₁}` is bounded coherent, for a
classical generator `G₁` of `D^b_coh(Y₁)`. The complement of `fm_sg(E)` in `|S'|` is the image of
the complement of `U₁`. The set `U₁` is open and `f₁` is proper, so `fm_sg(E)` is open. With the
counit `ε_{G₂}` in addition, the same holds for `FM_sg(E)`.

## Main definitions

* `FourierMukai.SingularityCategory.boundedFibreLocus`: the points at which the derived fibre of a
  complex is bounded coherent.

## Main results

* `FourierMukai.SingularityCategory.perf_pull_fst_localHom_iff`: the pullback of a complex of
  `D^b_coh(Y)` to `Y ×_{S'} Spec 𝒪_{U,u}` is perfect if and only if the points over `p` lie in
  its bounded fibre locus.
* `FourierMukai.SingularityCategory.compl_fullyFaithfulLocus_eq`, `…compl_equivalenceLocus_eq`: the
  complements of the loci are the image of the complement of `U₁`, and its union with the image of
  the complement of `U₂`.
* `FourierMukai.SingularityCategory.isOpen_fullyFaithfulLocus`, `…isOpen_equivalenceLocus`:
  Theorem 6.1 for given classical generators.
* `FourierMukai.SingularityCategory.isOpen_fullyFaithfulLocus_of_isQuasiExcellentSpace`,
  `…isOpen_equivalenceLocus_of_isQuasiExcellentSpace`: Theorem 6.1.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Theorem 6.1.
* [GL26, Lemma 3.8, Proposition 3.12, Lemma 6.7].

## Tags

Fourier–Mukai locus, étale germ, singularity category, perfect complex
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.SingularityCategory

open AlgebraicSpace FourierMukai.BaseChange FourierMukai.RelativelyPerfect
open Pretriangulated (Triangle)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Fibres

variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- Let `(U, u)` be an étale germ of `(S', p)`.  Every closed point of `Spec 𝒪_{U,u}` lies over
`p`. -/
theorem ptsMap_localHom_of_isClosedPt {p : Pts S'} (s : EtaleGerm S' p) {q : Pts s.localSpace}
    (hq : IsClosedPt q) : ptsMap s.localHom q = p := by
  obtain ⟨q, rfl⟩ := Perfectness.mem_range_ptsMap_of_isClosedPt
    (R := ((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point) (Iso.refl _) (Iso.refl _)
    (residueFieldObjectHom s.U s.point) ((Category.comp_id _).trans (Category.id_comp _).symm) q hq
  exact (congrFun (pointsMap_comp B S hS _ _ _) q).symm.trans
    (ptsMap_residueFieldObjectHom_comp_localHom s q)

/-- `D^b_coh(X)` is closed under isomorphisms, for an algebraic space `X` to be found by
unification. -/
theorem dbCoh_of_iso {X : AlgebraicSpaces B S hS} {A A' : D B S hS X} (e : A ≅ A')
    (h : DbCoh X A) : DbCoh X A' :=
  (DbCoh X).prop_of_iso e h

/-- The derived fibre of `Lg^*C` at a representative `z` of a point of `Y'` is the derived fibre of
`C` at the representative `g ∘ z` of its image under `g : Y' ⟶ Y`. -/
def pullHomMapIso {Y' : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) (z : Representative Y')
    (C : D B S hS Y) :
    (pull (Representative.hom (z.map B S hS Y'.1 g.hom))).obj C ≅
      (pull (Representative.hom z)).obj ((pull g).obj C) :=
  eqToIso (congrArg (fun k ↦ (pull k).obj C) (FieldValuedPoint.toSpace_map (Y := Y) g z)) ≪≫
    (BaseChange.pullComp B S hS (Representative.hom z) g).app C

/-- The points `y` of `|Y|` such that `Lt^*C ∈ D^b_coh(Spec k)` for a representative
`t : Spec k ⟶ Y` of `y`. -/
def boundedFibreLocus (C : D B S hS Y) : Set (Pts Y) :=
  {y | ∃ t : Representative Y, t.Represents y ∧ DbCoh t.space ((pull t.hom).obj C)}

/-- A point `y` lies in `boundedFibreLocus C` if and only if `Lt^*C ∈ D^b_coh(Spec k)` for some
representative `t` of `y`. -/
theorem mem_boundedFibreLocus_iff_exists {Y : AlgebraicSpaces B S hS} {C : D B S hS Y} {y : Pts Y} :
    y ∈ boundedFibreLocus C ↔
      ∃ t : Representative Y, t.Represents y ∧ DbCoh t.space ((pull t.hom).obj C) :=
  Iff.rfl

/-- For `C` pseudo-coherent, `Lt^*C ∈ D^b_coh(Spec k)` for one representative `t` of a point if and
only if it is for every one ([GL26, Lemma 3.8]). -/
theorem mem_boundedFibreLocus_iff_forall {C : D B S hS Y} (hC : AlgebraicSpace.IsPseudoCoherent Y C)
    {y : Pts Y} :
    y ∈ boundedFibreLocus C ↔
      ∀ t : Representative Y, t.Represents y → DbCoh t.space ((pull t.hom).obj C) :=
  FourierMukai.Perfectness.exists_dbCoh_pull_iff_forall_dbCoh_pull y C hC

/-- The bounded fibre locus of an object of `D^b_coh(Y)` is open, for `Y` Noetherian
([GL26, Lemma 6.7]). -/
theorem isOpen_boundedFibreLocus (hY : IsNoetherianSpace Y) {C : D B S hS Y} (hC : DbCoh Y C) :
    IsOpen (boundedFibreLocus C) := by
  convert FourierMukai.Perfectness.isOpen_setOf_exists_represents_perf_pull hY hC
    using 1
  refine Set.ext fun y ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have ht := isPseudoCoherent_smallEtaleDerivedModulePullback t.hom C hC.isPseudoCoherent
  exact ⟨fun h ↦
      (FourierMukai.Perfectness.perf_iff_dbqc_of_representative t ht).2 h.1,
    fun h ↦
      ⟨(FourierMukai.Perfectness.perf_iff_dbqc_of_representative t ht).1 h, ht⟩⟩

/-- **Perfectness over an étale germ is a condition on the points over `p`.**  Let `f : Y ⟶ S'` be
proper with `S'` Noetherian, `C ∈ D^b_coh(Y)`, and `(U, u)` an étale germ of `(S', p)`. The pullback
of `C` to `Y ×_{S'} Spec 𝒪_{U,u}` is perfect if and only if every point of `Y` over `p` lies in the
bounded fibre locus of `C`. -/
theorem perf_pull_fst_localHom_iff (hS' : IsNoetherianSpace S') (hf : IsProperHom f) {p : Pts S'}
    (s : EtaleGerm S' p) {C : D B S hS Y} (hC : DbCoh Y C) :
    Perf _ ((pull (pullback.fst f s.localHom)).obj C) ↔
      ∀ y : Pts Y, ptsMap f y = p → y ∈ boundedFibreLocus C := by
  have hw := (IsPullback.of_hasPullback f s.localHom).w
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · -- `y` and the closed point of `Spec 𝒪_{U,u}` lift to the fibre product
    obtain ⟨w, hw', -⟩ := exists_points_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS
      (IsPullback.of_hasPullback f s.localHom)) y ((pointsEquivScheme B S hS _).symm
        (IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point)))
      (hy.trans (s.ptsMap_representedSpaceMap_comp_hom _ _ Scheme.fromSpecStalk_closedPoint).symm)
    obtain ⟨z, rfl⟩ := Quot.exists_rep w
    have hz := FourierMukai.Perfectness.perf_pull (Representative.hom z) h
    exact ⟨z.map B S hS _ (pullback.fst f s.localHom).hom, hw',
      dbCoh_of_iso (pullHomMapIso _ z C).symm
        (dbCoh_iff.2 ⟨Perfectness.dbqc_of_perf (isNoetherianSpace_space z).1 hz,
          isPseudoCoherent_smallEtaleDerivedModulePullback _ _
            (dbCoh_pull_fst_localHom f s hC).isPseudoCoherent⟩)⟩
  · have hsnd : IsProperHom (pullback.snd f s.localHom) := isProperHom_snd hf
    have hY := isNoetherianSpace_of_isProperHom _ (s.isNoetherianSpace_localSpace hS') hsnd
    have hCs := dbCoh_pull_fst_localHom f s hC
    refine FourierMukai.Perfectness.perf_of_fibreBoundedSomeClosed hY.1 hY.2.1 hCs.1
      hCs.2 (FourierMukai.Perfectness.fibreBoundedSomeClosed_iff.2 fun q hq ↦ ?_)
    -- a closed point `q` lies over the closed point of `Spec 𝒪_{U,u}`, hence over `p`
    have hq' : IsClosedPt (ptsMap (pullback.snd f s.localHom) q) := by
      simpa [IsClosedPt] using isClosedMap_ptsMap_of_isProperHom _ hsnd _ hq
    have hp : ptsMap f (ptsMap (pullback.fst f s.localHom) q) = p :=
      (congrFun (pointsMap_comp B S hS _ _ _) q).symm.trans
        ((congrArg (fun k ↦ ptsMap k q) hw).trans
          ((congrFun (pointsMap_comp B S hS _ _ _) q).trans (ptsMap_localHom_of_isClosedPt s hq')))
    obtain ⟨z, rfl⟩ := Quot.exists_rep q
    have hx := (mem_boundedFibreLocus_iff_forall hC.2).1 (h _ hp)
      (z.map B S hS _ (pullback.fst f s.localHom).hom) rfl
    exact ⟨z, rfl, (dbCoh_of_iso (pullHomMapIso _ z C) hx).1⟩

/-- Let `f : Y ⟶ S'` be proper with `S'` Noetherian, `A ⟶ A' ⟶ C ⟶ A[1]` a distinguished triangle
with `A` and `A'` in `D^b_coh(Y)`, and `(U, u)` an étale germ of `(S', p)`. The pullback of the cone
of `A ⟶ A'` to `Y ×_{S'} Spec 𝒪_{U,u}` is perfect if and only if every point of `Y` over `p` lies in
the bounded fibre locus of `C`. -/
theorem trW_pull_fst_localHom_iff (hS' : IsNoetherianSpace S') (hf : IsProperHom f) {p : Pts S'}
    (s : EtaleGerm S' p) {T : Triangle (D B S hS Y)} (hT : T ∈ distTriang (D B S hS Y))
    (h₁ : DbCoh Y T.obj₁) (h₂ : DbCoh Y T.obj₂) :
    (Perf _).trW ((pull (pullback.fst f s.localHom)).map T.mor₁) ↔
      ∀ y : Pts Y, ptsMap f y = p → y ∈ boundedFibreLocus T.obj₃ :=
  ((Perf _).trW_iff_of_distinguished _
    ((pull (pullback.fst f s.localHom)).map_distinguished _ hT)).trans
    (perf_pull_fst_localHom_iff f hS' hf s
      ((DbCoh Y).ext_of_isTriangulatedClosed₃ _ hT h₁ h₂))

end Fibres

section Openness

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₁ : IsRelPerfOverFst f₁ f₂ E.obj) (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)

section Complement

variable (adj : qcTransform f₁ f₂ hS' hf₁ hf₂ E ⊣
    qcSymmTransform f₁ f₂ hS' hf₁ hf₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E))
  {G₁ : D B S hS Y₁} (hG₁ : DbCoh Y₁ G₁)
  (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁)
  {C₁ : D B S hS Y₁} {g₁ : _ ⟶ C₁} {k₁ : C₁ ⟶ _}
  (hT₁ : Triangle.mk (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom g₁ k₁ ∈ distTriang (D B S hS Y₁))
  {G₂ : D B S hS Y₂} (hG₂ : DbCoh Y₂ G₂)
  (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂)
  {C₂ : D B S hS Y₂} {g₂ : _ ⟶ C₂} {k₂ : C₂ ⟶ _}
  (hT₂ : Triangle.mk (adj.counit.app ⟨G₂, dbCoh_le_dqc _ hG₂⟩).hom g₂ k₂ ∈
    distTriang (D B S hS Y₂))

include hR₁ hR₂ hgen₁ hT₁ in
/-- In Setup 4.2 let `C₁` be the cone of the unit `η_{G₁}`, for a classical generator `G₁` of
`D^b_coh(Y₁)`, and `s` an étale germ of `(S', p)`.  Then `Φ_{E_s}^sg` is fully faithful if and only
if every point of `Y₁` over `p` lies in the bounded fibre locus of `C₁`. -/
theorem full_and_faithful_germTransformSg_iff_forall_mem {p : Pts S'} (s : EtaleGerm S' p) :
    (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Full ∧
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Faithful ↔
      ∀ y : Pts Y₁, ptsMap f₁ y = p → y ∈ boundedFibreLocus C₁ :=
  (full_and_faithful_germTransformSg_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj
      hG₁ hgen₁ s).trans
    (trW_pull_fst_localHom_iff f₁ hS' hf₁ s hT₁ hG₁
      ((dbCoh_qcTransform_comp f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂).1
        ⟨_, dbCoh_le_dqc _ hG₁⟩ hG₁))

include hE₁ hgen₂ hT₂ in
/-- In Setup 4.2 let `C₂` be the cone of the counit `ε_{G₂}`, for a classical generator `G₂` of
`D^b_coh(Y₂)`, and `s` an étale germ of `(S', p)`.  Then `Φ_{(E_R)_s}^sg` is fully faithful if and
only if every point of `Y₂` over `p` lies in the bounded fibre locus of `C₂`. -/
theorem full_and_faithful_symmGermTransformSg_iff_forall_mem {p : Pts S'} (s : EtaleGerm S' p) :
    (symmGermTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ) hR₁ hR₂ s).Full ∧
        (symmGermTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ) hR₁ hR₂ s).Faithful ↔
      ∀ y : Pts Y₂, ptsMap f₂ y = p → y ∈ boundedFibreLocus C₂ :=
  (full_and_faithful_symmGermTransformSg_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
      adj hG₂ hgen₂ s).trans
    (trW_pull_fst_localHom_iff f₂ hS' hf₂ s hT₂
      ((dbCoh_qcTransform_comp f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂).2
        ⟨_, dbCoh_le_dqc _ hG₂⟩ hG₂) hG₂)

include hfl₁ hfl₂ hE hE₁ hE₂ hR₁ hR₂ hgen₁ hT₁ in
/-- **The complement of `fm_sg(E)`.**  In Setup 4.2 let `C₁` be the cone of the unit `η_{G₁}`, for a
classical generator `G₁` of `D^b_coh(Y₁)`, and `U₁` its bounded fibre locus.  Then
`|S'| ∖ fm_sg(E) = |f₁|(|Y₁| ∖ U₁)`. -/
theorem compl_fullyFaithfulLocus_eq :
    (fullyFaithfulLocus f₁ f₂ E.obj)ᶜ =
      ptsMap f₁ '' (boundedFibreLocus C₁)ᶜ := by
  have key {p : Pts S'} (s : EtaleGerm S' p) := full_and_faithful_germTransformSg_iff_forall_mem f₁
    f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj hG₁ hgen₁ hT₁ s
  refine Set.Subset.antisymm (fun p hp ↦ ?_) ?_
  · obtain ⟨s⟩ := EtaleGerm.nonempty S' p
    have hs := (key s).not.1 fun h ↦ hp <|
      (mem_fullyFaithfulLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).2 ⟨s, h⟩
    push Not at hs
    obtain ⟨y, hy, hy'⟩ := hs
    exact ⟨y, hy', hy⟩
  · rintro _ ⟨y, hy, rfl⟩ hp
    obtain ⟨s⟩ := EtaleGerm.nonempty S' (ptsMap f₁ y)
    exact hy ((key s).1 ((mem_fullyFaithfulLocus_iff_forall f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂
      adjZ hR₁ hR₂ hgen₁).1 hp s) y rfl)

include hE₁ hgen₂ hT₂ in
/-- In Setup 4.2 let `C₂` be the cone of the counit `ε_{G₂}`, for a classical generator `G₂` of
`D^b_coh(Y₂)`, and `U₂` its bounded fibre locus. For an étale germ `s` of `(S', p)`, the functor
`Φ_{(E_R)_s}^sg` is not fully faithful if and only if `p ∈ |f₂|(|Y₂| ∖ U₂)`. In particular this does
not depend on `s`. -/
theorem mem_image_compl_boundedFibreLocus_iff {p : Pts S'} (s : EtaleGerm S' p) :
    p ∈ ptsMap f₂ '' (boundedFibreLocus C₂)ᶜ ↔
      ¬((symmGermTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
            (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ) hR₁ hR₂ s).Full ∧
          (symmGermTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
            (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ) hR₁ hR₂ s).Faithful) := by
  rw [full_and_faithful_symmGermTransformSg_iff_forall_mem f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂
    adjZ hR₁ hR₂ adj hG₂ hgen₂ hT₂ s]
  push Not
  exact exists_congr fun y ↦ and_comm

include hfl₁ hfl₂ hE hE₁ hE₂ hR₁ hR₂ hgen₁ hT₁ hgen₂ hT₂ in
/-- **The complement of `FM_sg(E)`.**  In Setup 4.2 let `C₁` and `C₂` be the cones of the unit
`η_{G₁}` and of the counit `ε_{G₂}`, for classical generators `G_i` of `D^b_coh(Y_i)`, and `U_i` the
bounded fibre locus of `C_i`.  Then `|S'| ∖ FM_sg(E) = |f₁|(|Y₁| ∖ U₁) ∪ |f₂|(|Y₂| ∖ U₂)`. -/
theorem compl_equivalenceLocus_eq :
    (equivalenceLocus f₁ f₂ E.obj)ᶜ =
      ptsMap f₁ '' (boundedFibreLocus C₁)ᶜ ∪ ptsMap f₂ '' (boundedFibreLocus C₂)ᶜ := by
  rw [← compl_fullyFaithfulLocus_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj hG₁
    hgen₁ hT₁]
  refine Set.ext fun p ↦ ?_
  obtain ⟨s⟩ := EtaleGerm.nonempty S' p
  rw [Set.mem_union, mem_image_compl_boundedFibreLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂
    adjZ hR₁ hR₂ adj hG₂ hgen₂ hT₂ s, Set.mem_compl_iff, Set.mem_compl_iff, ← not_and_or,
    mem_equivalenceLocus_iff_forall f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ hgen₁
      hgen₂, mem_fullyFaithfulLocus_iff_forall f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
      hgen₁]
  have e (t : EtaleGerm S' p) := isEquivalence_germTransformSg_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE
    hE₁ hE₂ adjZ hR₁ hR₂ adj hG₁ hgen₁ hG₂ hgen₂ t
  have a (t : EtaleGerm S' p) := full_and_faithful_germTransformSg_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
    E hE hE₁ hE₂ adjZ hR₁ hR₂ adj hG₁ hgen₁ t
  have b := full_and_faithful_symmGermTransformSg_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ
    hR₁ hR₂ adj hG₂ hgen₂ s
  refine not_congr ⟨fun h ↦ ⟨fun t ↦ (a t).2 ((e t).1 (h t)).1, b.2 ((e s).1 (h s)).2⟩,
    fun h t ↦ ?_⟩
  exact isEquivalence_germTransformSg_of_germ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
    hgen₁ hgen₂ s t ((e s).2 ⟨(a s).1 (h.1 s), b.1 h.2⟩)

end Complement

include hfl₁ hfl₂ hE hE₁ hE₂ hR₁ hR₂ in
/-- **Theorem 6.1** for a given classical generator `G₁` of `D^b_coh(Y₁)`, full faithfulness: in
Setup 4.2 the locus `fm_sg(E)` is open in `|S'|`. -/
theorem isOpen_fullyFaithfulLocus {G₁ : D B S hS Y₁}
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁) :
    IsOpen (fullyFaithfulLocus f₁ f₂ E.obj) := by
  have hG₁ : DbCoh Y₁ G₁ := ObjectProperty.prop_of_triangEnvelope_singleton_eq hgen₁
  obtain ⟨adj⟩ := nonempty_transform_adjunction f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  obtain ⟨C₁, g₁, k₁, hT₁⟩ := Pretriangulated.distinguished_cocone_triangle
    (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom
  have hd := dbCoh_qcTransform_comp f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
  have hC₁ : DbCoh Y₁ C₁ := (DbCoh Y₁).ext_of_isTriangulatedClosed₃ _ hT₁ hG₁
    (hd.1 ⟨_, dbCoh_le_dqc _ hG₁⟩ hG₁)
  rw [← isClosed_compl_iff, compl_fullyFaithfulLocus_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂
    adjZ hR₁ hR₂ adj hG₁ hgen₁ hT₁]
  exact isClosedMap_ptsMap_of_isProperHom f₁ hf₁ _
    (isOpen_boundedFibreLocus (isNoetherianSpace_of_isProperHom f₁ hS' hf₁) hC₁).isClosed_compl

include hfl₁ hfl₂ hE hE₁ hE₂ hR₁ hR₂ in
/-- **Theorem 6.1** for given classical generators `G_i` of `D^b_coh(Y_i)`, equivalences: in Setup
4.2 the locus `FM_sg(E)` is open in `|S'|`. -/
theorem isOpen_equivalenceLocus {G₁ : D B S hS Y₁} {G₂ : D B S hS Y₂}
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁)
    (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂) :
    IsOpen (equivalenceLocus f₁ f₂ E.obj) := by
  have hG₁ : DbCoh Y₁ G₁ := ObjectProperty.prop_of_triangEnvelope_singleton_eq hgen₁
  have hG₂ : DbCoh Y₂ G₂ := ObjectProperty.prop_of_triangEnvelope_singleton_eq hgen₂
  obtain ⟨adj⟩ := nonempty_transform_adjunction f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  obtain ⟨C₁, g₁, k₁, hT₁⟩ := Pretriangulated.distinguished_cocone_triangle
    (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom
  obtain ⟨C₂, g₂, k₂, hT₂⟩ := Pretriangulated.distinguished_cocone_triangle
    (adj.counit.app ⟨G₂, dbCoh_le_dqc _ hG₂⟩).hom
  have hd := dbCoh_qcTransform_comp f₁ f₂ hS' hf₁ hf₂ E hE hE₁ hE₂ adjZ hR₁ hR₂
  have hC₁ : DbCoh Y₁ C₁ := (DbCoh Y₁).ext_of_isTriangulatedClosed₃ _ hT₁ hG₁
    (hd.1 ⟨_, dbCoh_le_dqc _ hG₁⟩ hG₁)
  have hC₂ : DbCoh Y₂ C₂ := (DbCoh Y₂).ext_of_isTriangulatedClosed₃ _ hT₂
    (hd.2 ⟨_, dbCoh_le_dqc _ hG₂⟩ hG₂) hG₂
  rw [← isClosed_compl_iff, compl_equivalenceLocus_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ
    hR₁ hR₂ adj hG₁ hgen₁ hT₁ hG₂ hgen₂ hT₂]
  exact (isClosedMap_ptsMap_of_isProperHom f₁ hf₁ _ (isOpen_boundedFibreLocus
      (isNoetherianSpace_of_isProperHom f₁ hS' hf₁) hC₁).isClosed_compl).union
    (isClosedMap_ptsMap_of_isProperHom f₂ hf₂ _ (isOpen_boundedFibreLocus
      (isNoetherianSpace_of_isProperHom f₂ hS' hf₂) hC₂).isClosed_compl)

variable (hqe : IsQuasiExcellentSpace S')

include hfl₁ hfl₂ hE hE₁ hE₂ hR₁ hR₂ hqe in
/-- **Theorem 6.1** (`thm:openness_singular_fm`), full faithfulness: in Setup 4.2 the locus
`fm_sg(E)` is open in `|S'|`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. Then
$\operatorname{fm}_{\operatorname{sg}}(E)$ and $\operatorname{FM}_{\operatorname{sg}}(E)$ are open
subsets of $|S|$."  Here `S'` is Noetherian, which follows from the printed hypotheses
(`IsQuasiExcellentSpace.isNoetherianSpace`), and `adjZ` is a choice of the coherator.  Theorem 1.5
(`introthm:openness_singular_fm`) of the introduction is the same statement. -/
@[paper Lan26g "thm:openness_singular_fm" "(fully faithful)",
  paper Lan26g "introthm:openness_singular_fm" "(fully faithful)"]
theorem isOpen_fullyFaithfulLocus_of_isQuasiExcellentSpace :
    IsOpen (fullyFaithfulLocus f₁ f₂ E.obj) := by
  obtain ⟨G₁, hgen₁⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₁ hf₁
  exact isOpen_fullyFaithfulLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ hgen₁

include hfl₁ hfl₂ hE hE₁ hE₂ hR₁ hR₂ hqe in
/-- **Theorem 6.1** (`thm:openness_singular_fm`), equivalences: in Setup 4.2 the locus `FM_sg(E)` is
open in `|S'|`.  The source statement is quoted at
`isOpen_fullyFaithfulLocus_of_isQuasiExcellentSpace`. -/
@[paper Lan26g "thm:openness_singular_fm" "(equivalence)",
  paper Lan26g "introthm:openness_singular_fm" "(equivalence)"]
theorem isOpen_equivalenceLocus_of_isQuasiExcellentSpace :
    IsOpen (equivalenceLocus f₁ f₂ E.obj) := by
  obtain ⟨G₁, hgen₁⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₁ hf₁
  obtain ⟨G₂, hgen₂⟩ := exists_triangEnvelope_singleton_eq_of_isProperHom hS' hqe f₂ hf₂
  exact isOpen_equivalenceLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ hgen₁ hgen₂

end Openness

end FourierMukai.SingularityCategory

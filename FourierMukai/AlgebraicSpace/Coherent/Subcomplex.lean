/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Coherent.SerreClass
import FourierMukai.ForMathlib.Algebra.Homology.Subcomplex
import FourierMukai.ForMathlib.CategoryTheory.Subobject.Colimit
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.FiniteTypeQuotient
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentSubmoduleColimitNoetherian
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackFlatExact

/-!
# Coherent subcomplexes with a given flat pullback

Let `g : Y' ⟶ Y` be a flat morphism from a quasi-compact to a Noetherian algebraic space, and `M` a
bounded complex of quasi-coherent `𝒪_Y`-modules such that `g^*M` is a complex of coherent modules.
Then `M` has a subcomplex `K` of coherent modules with `g^*K = g^*M`.

## Main results

* `FourierMukai.AlgebraicSpace.exists_mono_isCoherent_isIso_modulePullback_map`: the statement
  above.

## References

* [Lan26g], proof of Lemma 4.8
* [Stacks Project, Tag 07V9](https://stacks.math.columbia.edu/tag/07V9)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y' Y : AlgebraicSpaces B S hS}

section CoherentFamily

variable [Fact (HasEtaleLocalProperty B S hS Y.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V)]

/-- The sum of two coherent submodules of a quasi-coherent module is coherent. -/
theorem isCoherent_sup {F : Space.Modules.{u, u} B S hS Y.1 Y.2} (hF : F.IsQuasicoherentOnSite)
    {P Q : Subobject F} (hP : coherentSubobjectProperty B S hS Y.1 Y.2 F P)
    (hQ : coherentSubobjectProperty B S hS Y.1 Y.2 F Q) :
    coherentSubobjectProperty B S hS Y.1 Y.2 F (P ⊔ Q) := by
  have h : P ⊔ Q = imageSubobject (biprod.desc P.arrow Q.arrow) := by
    refine le_antisymm (sup_le (Subobject.le_of_comm (biprod.inl ≫ factorThruImageSubobject _) ?_)
      (Subobject.le_of_comm (biprod.inr ≫ factorThruImageSubobject _) ?_))
      (imageSubobject_le _ (biprod.desc (Subobject.ofLE _ _ le_sup_left)
        (Subobject.ofLE _ _ le_sup_right)) ?_)
    · simp
    · simp
    · ext; simp
  rw [h]
  exact isCoherent_imageSubobject B S hS Y.1 Y.2 _
    ((isCoherent.{u, u} B S hS Y.1 Y.2).prop_biprod hP hQ) hF

variable (M : CochainComplex (Space.Modules.{u, u} B S hS Y.1 Y.2) ℤ)

/-- For coherent submodules `Nⁿ ⊆ Mⁿ` of the terms of a complex of quasi-coherent modules, the
submodules `Nⁿ + d(Nⁿ⁻¹)` are coherent. -/
theorem isCoherent_subobjectSpan (hM : ∀ n, (M.X n).IsQuasicoherentOnSite)
    {N : ∀ n, Subobject (M.X n)}
    (hN : ∀ n, coherentSubobjectProperty B S hS Y.1 Y.2 (M.X n) (N n)) (n : ℤ) :
    coherentSubobjectProperty B S hS Y.1 Y.2 (M.X n) (M.subobjectSpan N n) :=
  isCoherent_sup (hM n) (hN n) (isCoherent_imageSubobject B S hS Y.1 Y.2 _ (hN _) (hM n))

end CoherentFamily

section Pullback

variable (g : Y' ⟶ Y)

/-- Let `g : Y' ⟶ Y` be flat with `Y'` quasi-compact, and let `F` be a module on `Y` which is the
colimit of its coherent submodules, with `g^*F` of finite type.  A nonempty directed family of
submodules `P i` of `F`, such that every coherent submodule lies in some `P i`, has a member with
`g^*(P i) = g^*F`: the `g^*(P i)` are a directed family of submodules of `g^*F` with union
`g^*F`. -/
theorem exists_isIso_modulePullback_map_arrow (hY' : IsQuasiCompactSpace B S hS Y'.1)
    (hg : IsFlat B S hS g.hom) {F : Space.Modules.{u, u} B S hS Y.1 Y.2}
    (hcol : Nonempty (IsColimit (coherentSubobjectCocone B S hS Y.1 Y.2 F)))
    (hF : ((modulePullback B S hS g).obj F).IsFiniteType) {ι : Type*} [Nonempty ι]
    {P : ι → Subobject F} (hP : Directed (· ≤ ·) P)
    (hle : ∀ N : Subobject F, coherentSubobjectProperty B S hS Y.1 Y.2 F N → ∃ i, N ≤ P i) :
    ∃ i, IsIso ((modulePullback B S hS g).map (P i).arrow) := by
  obtain ⟨hcol⟩ := hcol
  have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g hg
  have := (modulePullbackAdjunction B S hS g).leftAdjoint_preservesColimits
  have hmono (N : Subobject F) : Mono ((modulePullback B S hS g).map N.arrow) :=
    Functor.map_mono _ _
  have hQ {N N' : Subobject F} (h : N ≤ N') :
      Subobject.mk ((modulePullback B S hS g).map N.arrow) ≤
        Subobject.mk ((modulePullback B S hS g).map N'.arrow) :=
    Subobject.mk_le_mk_of_comm ((modulePullback B S hS g).map (Subobject.ofLE _ _ h)) (by
      rw [← Functor.map_comp, Subobject.ofLE_arrow])
  obtain ⟨i, hi⟩ := exists_eq_top_of_forall_le_imp_eq_top_of_directed
    (Q := fun i ↦ Subobject.mk ((modulePullback B S hS g).map (P i).arrow))
    (fun i j ↦ (hP i j).imp fun _ h ↦ ⟨hQ h.1, hQ h.2⟩) hY' hF fun N hN ↦
      Subobject.eq_top_of_forall_imageSubobject_comp_le
        (isColimitOfPreserves (modulePullback B S hS g) hcol) (𝟙 _) N fun T ↦ by
          obtain ⟨i, hi⟩ := hle T.obj T.property
          have h : imageSubobject ((modulePullback B S hS g).map T.obj.arrow ≫ 𝟙 _) ≤ N :=
            (imageSubobject_le_mk ((modulePullback B S hS g).map T.obj.arrow) _ (𝟙 _)
              (by simp)).trans ((hQ hi).trans (hN i))
          exact h
  exact ⟨i, (Subobject.isIso_iff_mk_eq_top _).2 hi⟩

/-- **A complex whose flat pullback is coherent has a coherent subcomplex with the same pullback.**
Let `g : Y' ⟶ Y` be a flat morphism of algebraic spaces, with `Y` Noetherian and `Y'` quasi-compact,
and `M` a bounded complex of quasi-coherent `𝒪_Y`-modules such that `g^*M` is a complex of coherent
`𝒪_{Y'}`-modules.  Then there is a subcomplex `K ⊆ M` of coherent `𝒪_Y`-modules with
`g^*K = g^*M`.

`M` is the filtered union of the subcomplexes with terms `Nⁿ + d(Nⁿ⁻¹)`, for coherent submodules
`Nⁿ ⊆ Mⁿ` ([Stacks, Tag 07V9]; AxiomMath's
`isFiltered_and_nonempty_isColimit_coherentSubobjectCocone`), and `g^*` is exact and commutes with
filtered colimits. -/
theorem exists_mono_isCoherent_isIso_modulePullback_map {hZ : B.Contains (⊤_ Scheme.{u})}
    (hY : Space.IsNoetherian B S hS hZ Y.1) (hY' : IsQuasiCompactSpace B S hS Y'.1)
    (hg : IsFlat B S hS g.hom)
    (M : CochainComplex (Space.Modules.{u, u} B S hS Y.1 Y.2) ℤ) (a b : ℤ)
    [M.IsStrictlyGE a] [M.IsStrictlyLE b] (hM : ∀ n, (M.X n).IsQuasicoherentOnSite)
    (hgM : ∀ n, isCoherent.{u, u} B S hS Y'.1 Y'.2 ((modulePullback B S hS g).obj (M.X n))) :
    ∃ (K : CochainComplex (Space.Modules.{u, u} B S hS Y.1 Y.2) ℤ) (i : K ⟶ M),
      (∀ n, Mono (i.f n)) ∧ (∀ n, isCoherent.{u, u} B S hS Y.1 Y.2 (K.X n)) ∧
        ∀ n, IsIso ((modulePullback B S hS g).map (i.f n)) := by
  classical
  have : Fact (HasEtaleLocalProperty B S hS Y.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hY.2.2⟩
  let I := ∀ n, {N : Subobject (M.X n) // coherentSubobjectProperty B S hS Y.1 Y.2 (M.X n) N}
  have hcol (n : ℤ) := have := hM n
    isFiltered_and_nonempty_isColimit_coherentSubobjectCocone hZ hY (M.X n)
  let N₀ : I := fun n ↦ ⟨_, (hcol n).1.nonempty.some.property⟩
  have : Nonempty I := ⟨N₀⟩
  have : IsDirectedOrder I := ⟨fun N N' ↦ ⟨fun n ↦ ⟨(N n).1 ⊔ (N' n).1,
    isCoherent_sup (hM n) (N n).2 (N' n).2⟩, fun n ↦ (le_sup_left : (N n).1 ≤ _),
    fun n ↦ (le_sup_right : (N' n).1 ≤ _)⟩⟩
  let P (N : I) : ∀ n, Subobject (M.X n) := M.subobjectSpan fun n ↦ (N n).1
  have hP : Monotone P := fun _ _ h ↦ M.subobjectSpan_mono h
  have hstage (n : ℤ) : ∃ N : I, IsIso ((modulePullback B S hS g).map (P N n).arrow) :=
    exists_isIso_modulePullback_map_arrow g hY' hg (hcol n).2
      (Stacks.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite _
        ((SheafOfModules.isFiniteTypeOnSite_iff_isFiniteType_val _).2
          (hgM n).toIsCoherentOnSite.isFiniteType)) (fun N N' ↦ (exists_ge_ge N N').imp fun _ h ↦
        ⟨hP h.1 n, hP h.2 n⟩) fun N hN ↦ ⟨Function.update N₀ n ⟨N, hN⟩, by
          simpa using M.le_subobjectSpan (fun n' ↦ (Function.update N₀ n ⟨N, hN⟩ n').1) n⟩
  have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g hg
  choose N hN using hstage
  obtain ⟨N', hN'⟩ := ((Finset.Icc a b).image N).exists_le
  refine ⟨M.ofSubobject (P N') (M.factors_subobjectSpan _), M.ofSubobjectι _ _, inferInstance,
    isCoherent_subobjectSpan M hM fun n ↦ (N' n).2, fun n ↦ ?_⟩
  have : IsIso ((modulePullback B S hS g).map (P N' n).arrow) := by
    by_cases hn : n ∈ Finset.Icc a b
    · have hle := hP (hN' _ (Finset.mem_image_of_mem N hn)) n
      have h : (modulePullback B S hS g).map (Subobject.ofLE _ _ hle) ≫
          (modulePullback B S hS g).map (P N' n).arrow =
            (modulePullback B S hS g).map (P (N n) n).arrow := by
        rw [← Functor.map_comp, Subobject.ofLE_arrow]
      have := @IsIso.epi_of_iso _ _ _ _ _ (hN n)
      have := epi_of_epi_fac h
      have : Mono ((modulePullback B S hS g).map (P N' n).arrow) := Functor.map_mono _ _
      exact isIso_of_mono_of_epi _
    · have hz : IsZero (M.X n) := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        exact hn.elim (fun h ↦ M.isZero_of_isStrictlyGE a n h)
          (fun h ↦ M.isZero_of_isStrictlyLE b n h)
      have : IsIso (P N' n).arrow := (hz.of_mono (P N' n).arrow).isIso hz _
      exact Functor.map_isIso _ _
  exact this

end Pullback

end FourierMukai.AlgebraicSpace

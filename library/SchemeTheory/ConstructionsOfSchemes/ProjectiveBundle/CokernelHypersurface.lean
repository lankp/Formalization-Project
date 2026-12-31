/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CokernelZeroScheme
public import SchemeTheory.Divisors.ZeroLocus
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChange
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.EpiClosedImmersionTwist
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.InvertibleToBaseIso

/-!
# The hypersurface of a section as the projective bundle of its cokernel

Let $q \colon A \to X$ be a morphism, $E$ a quasi-coherent module on $X$ and
$s \colon N \to q^*E$ a morphism with cokernel $C$. The pullback of $s$ to
$P = A \times_X \mathbf{P}(E)$, followed by the universal quotient, has as its zero locus the
projective bundle $\mathbf{P}_A(C)$.

## Main results

* `DCAG.RelativeProj.isZeroLocus_projectiveBundleMapOfEpi`: the projective bundle of a cokernel in
  the projective bundle of the target.
* `DCAG.RelativeProj.exists_iso_projectiveBundle_of_isZeroLocus`: the hypersurface as a projective
  bundle.

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

/-- The projective bundle of a cokernel is the zero locus of the hyperplane section. -/
theorem isZeroLocus_projectiveBundleMapOfEpi {X : Scheme.{u}} {N M C : X.Modules}
    [M.IsQuasicoherent] [C.IsQuasicoherent] (σ : N ⟶ M) (u : M ⟶ C) [Epi u] (w : σ ≫ u = 0)
    (hu : IsColimit (CokernelCofork.ofπ u w)) :
    IsZeroLocus ((Scheme.Modules.pullback (projectiveBundleToBase X M)).map σ ≫
      tautologicalDatumUniv M) (projectiveBundleMapOfEpi u) := fun _ f ↦
  ⟨exists_comp_projectiveBundleMapOfEpi_of_isColimit u w hu f, by
    rintro ⟨h, rfl⟩
    exact pullback_map_eq_zero_of_comp_projectiveBundleMapOfEpi u σ w h⟩

section Square

variable {T P A B X : Scheme.{u}} {q : A ⟶ X} {r : B ⟶ X}

/-- The identification of the two pullbacks along a commutative square. -/
@[expose] def pullbackSquareIso {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r) (M : X.Modules) :
    (Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback q).obj M) ≅
      (Scheme.Modules.pullback p₂).obj ((Scheme.Modules.pullback r).obj M) :=
  (Scheme.Modules.pullbackComp p₁ q).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M ≪≫
    ((Scheme.Modules.pullbackComp p₂ r).app M).symm

/-- The pullback of the identification along a morphism. -/
theorem pullback_map_pullbackSquareIso {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r)
    (f : T ⟶ P) (h' : (f ≫ p₁) ≫ q = (f ≫ p₂) ≫ r) (M : X.Modules) :
    (Scheme.Modules.pullback f).map (pullbackSquareIso h M).hom ≫
        (Scheme.Modules.pullbackComp f p₂).hom.app _ =
      (Scheme.Modules.pullbackComp f p₁).hom.app _ ≫ (pullbackSquareIso h' M).hom := by
  have k₁ := DCAG.Modules.pullbackComp_congr_assoc f p₁ q _ rfl _ h _ h' M
  have k₂ := DCAG.Modules.pullbackComp_congr_assoc f p₂ r _ rfl _ rfl ((f ≫ p₂) ≫ r) rfl M
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id] at k₁ k₂
  refine (Iso.cancel_iso_hom_right _ _ ((Scheme.Modules.pullbackComp (f ≫ p₂) r).app M)).1 ?_
  refine (Category.assoc _ _ _).trans ((whisker_eq _ k₂.symm).trans ?_)
  simp only [pullbackSquareIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Scheme.Modules.pullbackCongr]
  rw [← k₁, ← Functor.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The morphism on $P$ given by $s \colon N \to q^*M$ and $v \colon r^*M \to L$. -/
@[expose] def pullbackPairing {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r) {M : X.Modules}
    {N : A.Modules} {L : B.Modules} (s : N ⟶ (Scheme.Modules.pullback q).obj M)
    (v : (Scheme.Modules.pullback r).obj M ⟶ L) :
    (Scheme.Modules.pullback p₁).obj N ⟶ (Scheme.Modules.pullback p₂).obj L :=
  (Scheme.Modules.pullback p₁).map s ≫ (pullbackSquareIso h M).hom ≫
    (Scheme.Modules.pullback p₂).map v

/-- The pairing is zero after a pullback if and only if the pairing on the source is. -/
theorem pullback_map_pullbackPairing_eq_zero_iff {p₁ : P ⟶ A} {p₂ : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r)
    {M : X.Modules} {N : A.Modules} {L : B.Modules} (s : N ⟶ (Scheme.Modules.pullback q).obj M)
    (v : (Scheme.Modules.pullback r).obj M ⟶ L) (f : T ⟶ P)
    (h' : (f ≫ p₁) ≫ q = (f ≫ p₂) ≫ r) :
    (Scheme.Modules.pullback f).map (pullbackPairing h s v) = 0 ↔ pullbackPairing h' s v = 0 := by
  have e : (Scheme.Modules.pullback f).map (pullbackPairing h s v) ≫
      (Scheme.Modules.pullbackComp f p₂).hom.app L =
        (Scheme.Modules.pullbackComp f p₁).hom.app N ≫ pullbackPairing h' s v := by
    have n₁ := (Scheme.Modules.pullbackComp f p₁).hom.naturality s
    have n₂ := (Scheme.Modules.pullbackComp f p₂).hom.naturality v
    rw [Functor.comp_map] at n₁ n₂
    rw [pullbackPairing, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, n₂,
      reassoc_of% pullback_map_pullbackSquareIso h f h' M, reassoc_of% n₁, pullbackPairing]
  rw [← Preadditive.IsIso.comp_right_eq_zero _ ((Scheme.Modules.pullbackComp f p₂).hom.app L), e,
    Preadditive.IsIso.comp_left_eq_zero]

/-- The vanishing of the pairing depends only on the two morphisms. -/
theorem pullbackPairing_eq_zero_congr {p₁ p₁' : P ⟶ A} {p₂ p₂' : P ⟶ B} (h : p₁ ≫ q = p₂ ≫ r)
    (h' : p₁' ≫ q = p₂' ≫ r) (e₁ : p₁ = p₁') (e₂ : p₂ = p₂') {M : X.Modules} {N : A.Modules}
    {L : B.Modules} (s : N ⟶ (Scheme.Modules.pullback q).obj M)
    (v : (Scheme.Modules.pullback r).obj M ⟶ L) :
    pullbackPairing h s v = 0 ↔ pullbackPairing h' s v = 0 := by
  subst e₁ e₂
  rfl

end Square

variable {A X : Scheme.{u}} (q : A ⟶ X) (E : X.Modules) [E.IsQuasicoherent]

/-- On the projective bundle of $q^*E$ the pairing of $s$ with the universal quotient of $E$ is, up
to an isomorphism, the pullback of $s$ followed by the universal quotient of $q^*E$. -/
theorem exists_iso_pullbackPairing_tautologicalDatumUniv {N : A.Modules}
    (s : N ⟶ (Scheme.Modules.pullback q).obj E) :
    ∃ e : (Scheme.Modules.pullback (projectiveBundleBaseChange q E _ (Iso.refl _))).obj
        (tautologicalDatumTwist E) ≅ tautologicalDatumTwist ((Scheme.Modules.pullback q).obj E),
      pullbackPairing (projectiveBundleBaseChange_comp_projectiveBundleToBase q E _ _).symm s
        (tautologicalDatumUniv E) ≫ e.hom =
      (Scheme.Modules.pullback (projectiveBundleToBase A _)).map s ≫ tautologicalDatumUniv _ := by
  have hk := tautologicalDatumTwistTransportIso_spec q E ((Scheme.Modules.pullback q).obj E)
    (Iso.refl _).inv _ (DCAG.ProjectiveBundle.baseChangeHom_toBase q E _ _ _ _) _
    (projectiveBundleBaseChange_comp_bundlePresentationIso_inv q E _ _)
    (projectiveBundleBaseChange_comp_projectiveBundleToBase q E _ (Iso.refl _))
    (symTwistBaseChangeIso q E _ _) (symTwistBaseChangeIso_spec q E _ _)
  refine ⟨tautologicalDatumTwistTransportIso E ((Scheme.Modules.pullback q).obj E) _ _
    (projectiveBundleBaseChange_comp_bundlePresentationIso_inv q E _ _)
    (symTwistBaseChangeIso q E _ _), ?_⟩
  rw [pullbackPairing, Category.assoc, Category.assoc, hk, Iso.refl_inv,
    CategoryTheory.Functor.map_id]
  simp [pullbackSquareIso, Scheme.Modules.pullbackCongr]

variable {q E}

/-- **The hypersurface of a section is the projective bundle of its cokernel**: for
$s \colon N \to q^*E$ with cokernel $C$, the zero locus in $A \times_X \mathbf{P}(E)$ of the pairing
of $s$ with the universal quotient is $\mathbf{P}_A(C)$ ([JL22, Theorem 3.1]). -/
theorem exists_iso_projectiveBundle_of_isZeroLocus {N C : A.Modules} [C.IsQuasicoherent]
    {s : N ⟶ (Scheme.Modules.pullback q).obj E} {u : (Scheme.Modules.pullback q).obj E ⟶ C} [Epi u]
    (w : s ≫ u = 0) (hu : IsColimit (CokernelCofork.ofπ u w)) {P H : Scheme.{u}} {pr₁ : P ⟶ A}
    {pr₂ : P ⟶ projectiveBundle X E} (sq : IsPullback pr₁ pr₂ q (projectiveBundleToBase X E))
    {ι : H ⟶ P} [Mono ι] (hι : IsZeroLocus (pullbackPairing sq.w s (tautologicalDatumUniv E)) ι) :
    ∃ e : H ≅ projectiveBundle A C, e.hom ≫ projectiveBundleToBase A C = ι ≫ pr₁ := by
  let b := projectiveBundleBaseChange q E _ (Iso.refl ((Scheme.Modules.pullback q).obj E))
  let π := projectiveBundleToBase A ((Scheme.Modules.pullback q).obj E)
  let e := sq.isoIsPullback _ _ (isPullback_projectiveBundleBaseChange q E _ (Iso.refl _)).flip
  have e₁ : e.hom ≫ π = pr₁ := sq.isoIsPullback_hom_fst _ _ _
  have e₂ : e.hom ≫ b = pr₂ := sq.isoIsPullback_hom_snd _ _ _
  have hb : π ≫ q = b ≫ projectiveBundleToBase X E :=
    (projectiveBundleBaseChange_comp_projectiveBundleToBase q E _ _).symm
  obtain ⟨t, ht⟩ := exists_iso_pullbackPairing_tautologicalDatumUniv q E s
  have z := isZeroLocus_projectiveBundleMapOfEpi s u w hu
  have key {T : Scheme.{u}} (f : T ⟶ P) :
      (∃ g, g ≫ projectiveBundleMapOfEpi u = f ≫ e.hom) ↔ ∃ g, g ≫ ι = f := by
    rw [← z, ← hι, ← ht, Functor.map_comp, Preadditive.IsIso.comp_right_eq_zero]
    rw [pullback_map_pullbackPairing_eq_zero_iff _ _ _ f (by simp [sq.w]),
      pullback_map_pullbackPairing_eq_zero_iff _ _ _ (f ≫ e.hom) (by
        simp only [Category.assoc]
        exact whisker_eq _ (whisker_eq _ hb))]
    exact pullbackPairing_eq_zero_congr _ _ (by rw [Category.assoc, e₁])
      (by rw [Category.assoc, e₂]) _ _
  obtain ⟨g, hg⟩ := (key ι).2 ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨g', hg'⟩ := (key (projectiveBundleMapOfEpi u ≫ e.inv)).1 ⟨𝟙 _, by simp⟩
  refine ⟨⟨g, g', ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono ι, Category.assoc, hg', ← Category.assoc, hg, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (projectiveBundleMapOfEpi u), Category.assoc, hg, ← Category.assoc, hg',
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [← projectiveBundleMapOfEpi_comp_toBase u, ← Category.assoc, hg, Category.assoc, e₁]

/-- The projective bundle of a module is isomorphic to the base over an open subset on which the
module is locally free of rank one. -/
theorem isIso_projectiveBundleToBase_morphismRestrict (C : A.Modules) [C.IsQuasicoherent]
    (U : A.Opens) (h : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback U.ι).obj C) 1) : IsIso (projectiveBundleToBase A C ∣_ U) := by
  have := isIso_projectiveBundleToBase_of_isInvertible ((Scheme.Modules.pullback U.ι).obj C)
    ((SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one _).2 h)
  have sq := isPullback_projectiveBundleBaseChange U.ι C _ (Iso.refl _)
  have e := (isPullback_morphismRestrict (projectiveBundleToBase A C) U).flip.isoIsPullback_hom_snd
    _ _ sq
  rw [← e]
  infer_instance

end DCAG.RelativeProj

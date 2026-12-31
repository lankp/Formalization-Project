/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.TorIndependence
public import SchemeTheory.Divisors.CohenMacaulayDivisor
public import SchemeTheory.Divisors.StrictTransformChartBlowUp
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence

/-!
# Divisors that stay divisors after base change

Let $D$ be an effective Cartier divisor on a scheme $X$ and $g \colon Y \to X$ a morphism such that
$D \times_X Y$ is an effective Cartier divisor on $Y$. Then $D$ and $Y$ are Tor-independent over
$X$.

## Main results

* `AlgebraicGeometry.torIndependent_of_isEffectiveCartierDivisor`

## References

* [Stacks Project, Tag 08IA](https://stacks.math.columbia.edu/tag/08IA)
-/

public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

variable {W X Y D : Scheme.{u}}

/-- The stalk of the inverse image of an ideal. -/
theorem stalk_comap (I : X.IdealSheafData) (g : Y ⟶ X) (y : Y) :
    IdealSheafData.stalk (I.comap g) y =
      (IdealSheafData.stalk I (g y)).map (g.stalkMap y).hom := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := g y) trivial
  obtain ⟨U, hU, hyU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (U := g ⁻¹ᵁ V) (x := y) hyV
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hyU, IdealSheafData.stalk_eq_map_germ _ _ ⟨V, hV⟩
    hyV, DCAG.IdealSheaf.ideal_comap_appLE I g ⟨V, hV⟩ ⟨U, hU⟩ hUV, Ideal.map_map, Ideal.map_map,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  congr 2
  simp [Scheme.Hom.appLE]

/-- The algebraic form: a quotient by a regular element $t$ is Tor-independent of an algebra, if the
image of $t$ is regular. The homomorphism to the algebra is composed with an equality. -/
private theorem torIndependent_quotient {R R' C S : CommRingCat.{u}} (h : R = R') (φ : R ⟶ C)
    (ψ : R' ⟶ S) (hφ : Function.Surjective φ.hom) {t : R'} (ht : _root_.IsRegular t)
    (hk : (RingHom.ker φ.hom) = (Ideal.span {t}).comap (eqToHom h).hom)
    (hS : _root_.IsRegular (ψ.hom t)) :
    letI := φ.hom.toAlgebra
    letI := (eqToHom h ≫ ψ).hom.toAlgebra
    Algebra.TorIndependent R C S := by
  subst h
  let := φ.hom.toAlgebra
  let := (eqToHom rfl ≫ ψ).hom.toAlgebra
  have key {A : Type u} [CommRing A] {a : A} (ha : _root_.IsRegular a) :
      Koszul.IsKoszulRegular (fun _ : Fin 1 ↦ a) := by
    refine (Koszul.isKoszulRegularOn_self_iff _).mp
      (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1 ?_)
    rw [List.ofFn_const, List.replicate_one, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ha.left
  rw [Algebra.torIndependent_iff, ← RingTheory.TorIndependence.torIndependent_iff_isZero_tor]
  have hk' : RingHom.ker (algebraMap R C) = Ideal.span {t} := by
    change RingHom.ker φ.hom = _
    simpa [Ideal.comap_id] using hk
  have hS' : algebraMap R S t = ψ.hom t := by
    change (eqToHom rfl ≫ ψ).hom t = _
    simp
  exact Koszul.torIndependent_of_isKoszulRegular_map hφ (fun _ : Fin 1 ↦ t) (key ht)
    (by rw [hk', Set.range_const]) (key (hS' ▸ hS))

/-- **A divisor that stays a divisor is Tor-independent.**  Let $j \colon D \to X$ be an effective
Cartier divisor whose base change along $g \colon Y \to X$ is an effective Cartier divisor on $Y$.
Then $j$ and $g$ are Tor-independent. -/
theorem torIndependent_of_isEffectiveCartierDivisor {p : W ⟶ D} {q : W ⟶ Y} {j : D ⟶ X}
    {g : Y ⟶ X} [IsClosedImmersion j] (sq : IsPullback p q j g)
    (hj : IsEffectiveCartierDivisor j.ker) (hq : IsEffectiveCartierDivisor q.ker) :
    TorIndependent j g := by
  intro x y h
  have hk : q.ker = j.ker.comap g := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j g,
      ← sq.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  obtain ⟨t, ht, htk⟩ := exists_isRegular_stalk_eq_span hj (g y)
  obtain ⟨s, hs, hsk⟩ := exists_isRegular_stalk_eq_span hq y
  rw [hk, stalk_comap, htk, Ideal.map_span, Set.image_singleton] at hsk
  refine torIndependent_quotient _ _ _ (j.stalkMap_surjective x) ht ?_ ?_
  · rw [← htk, ← IdealSheafData.stalk_ker_of_isClosedImmersion]
    have (z : X) (hz : j x = z) : IdealSheafData.stalk j.ker (j x) =
        (IdealSheafData.stalk j.ker z).comap
          (eqToHom (congrArg (fun z ↦ X.presheaf.stalk z) hz)).hom := by
      subst hz
      simp [Ideal.comap_id]
    exact this _ h
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hsk ▸ Ideal.mem_span_singleton_self s)
    exact (isRegular_mul_iff.1 (hc ▸ hs)).2

end AlgebraicGeometry

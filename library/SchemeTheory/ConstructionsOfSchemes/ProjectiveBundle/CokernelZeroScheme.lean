/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.EpiClosedImmersionFactorization

/-!
# The projective bundle of a cokernel as a scheme of zeros

Let $N \xrightarrow{\sigma} F \xrightarrow{u} G \to 0$ be an exact sequence of modules on a scheme
$X$, with $F$ and $G$ quasi-coherent.  The closed immersion $\mathbf{P}(G) \to \mathbf{P}(F)$ of `u`
is the scheme of zeros of the composition of the pullback of `σ` with the universal quotient
$\pi^*F \to \mathcal{O}(1)$.

## Main results

* `DCAG.RelativeProj.exists_comp_projectiveBundleMapOfEpi_of_isColimit`: a morphism along which
  this composition pulls back to zero factors through $\mathbf{P}(G)$.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F G : X.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]
  (u : F ⟶ G) [Epi u]

/-- If the hyperplane section of `σ : N ⟶ F` pulls back to zero along `f`, the composition of the
pullback of `σ` with the quotient of the pullback of `F` that `f` classifies is zero. -/
private theorem pullback_map_comp_overQuotientMap_eq_zero {N : X.Modules} (σ : N ⟶ F)
    {T : Scheme.{u}} (f : T ⟶ projectiveBundle X F) {g : T ⟶ X}
    (hg : f ≫ projectiveBundleToBase X F = g)
    (H : (Scheme.Modules.pullback f).map
      ((Scheme.Modules.pullback (projectiveBundleToBase X F)).map σ ≫
        tautologicalDatumUniv F) = 0) :
    (Scheme.Modules.pullback g).map σ ≫ (tautologicalDatum F).overQuotientMap f hg = 0 := by
  have n₁ := (Scheme.Modules.pullbackCongr hg).inv.naturality σ
  have n₂ := (Scheme.Modules.pullbackComp f (projectiveBundleToBase X F)).inv.naturality σ
  simp only [Functor.comp_map] at n₁ n₂
  have H' : (Scheme.Modules.pullback f).map
      ((Scheme.Modules.pullback (projectiveBundleToBase X F)).map σ ≫
        (tautologicalDatum F).univ) = 0 := H
  rw [TautologicalDatum.overQuotientMap, reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp, H',
    comp_zero, comp_zero]

/-- A morphism `f` to $\mathbf{P}(F)$ factors through the closed immersion of $\mathbf{P}(G)$, if
the quotient of the pullback of `F` that it classifies factors through the pullback of `G`. -/
private theorem exists_comp_projectiveBundleMapOfEpi_of_comp_eq {T : Scheme.{u}}
    (f : T ⟶ projectiveBundle X F) {g : T ⟶ X} (hg : f ≫ projectiveBundleToBase X F = g)
    (q : (Scheme.Modules.pullback g).obj G ⟶ (Scheme.Modules.pullback f).obj
      (tautologicalDatum F).twist)
    (hq : (Scheme.Modules.pullback g).map u ≫ q = (tautologicalDatum F).overQuotientMap f hg) :
    ∃ h : T ⟶ projectiveBundle X G, h ≫ projectiveBundleMapOfEpi u = f := by
  have hepi : Epi ((Scheme.Modules.pullback g).map u ≫ q) :=
    hq ▸ (tautologicalDatum F).epi_overQuotientMap f hg
  let Q : DCAG.Divisors.InvertibleQuotient T ((Scheme.Modules.pullback g).obj G) :=
    ⟨_, ((tautologicalDatum F).overQuotient ((Scheme.Modules.pullback g).obj F) (Iso.refl _) f
      hg).invertible, q, epi_of_epi ((Scheme.Modules.pullback g).map u) q⟩
  have hγ₀ := (tautologicalDatum G).overQuotient_classifyingMorphismOver_isEquivalent
    ((Scheme.Modules.pullback g).obj G) (Iso.refl _) Q
  generalize (tautologicalDatum G).classifyingMorphismOver ((Scheme.Modules.pullback g).obj G)
    (Iso.refl _) Q = c at hγ₀
  obtain ⟨m, hm⟩ := c
  have hm' : (m ≫ projectiveBundleMapOfEpi u) ≫ projectiveBundleToBase X F = g := by
    rw [Category.assoc, projectiveBundleMapOfEpi_comp_toBase]
    exact hm
  refine ⟨m, (tautologicalDatum F).eq_of_overQuotient_isEquivalent
    ((Scheme.Modules.pullback g).obj F) (Iso.refl _) _ _ hm' hg ?_⟩
  obtain ⟨β, hβ⟩ := exists_overQuotientMap_comp_projectiveBundleMapOfEpi u m hm hm'
  obtain ⟨γ, hγ⟩ := hγ₀
  simp only [TautologicalDatum.overQuotient_q, Iso.refl_hom, Category.id_comp] at hγ
  refine ⟨β ≪≫ γ, ?_⟩
  simp only [TautologicalDatum.overQuotient_q, Iso.refl_hom, Category.id_comp]
  exact (Category.assoc _ β.hom γ.hom).symm.trans ((congrArg (· ≫ γ.hom) hβ).trans
    ((Category.assoc _ _ _).trans
      ((congrArg ((Scheme.Modules.pullback g).map u ≫ ·) hγ).trans hq)))

/-- Let `u` be the cokernel of `σ : N ⟶ F`.  A morphism to $\mathbf{P}(F)$ along which the
hyperplane section of `σ` pulls back to zero factors through the closed immersion of
$\mathbf{P}(G)$. -/
theorem exists_comp_projectiveBundleMapOfEpi_of_isColimit {N : X.Modules} {σ : N ⟶ F}
    (w : σ ≫ u = 0) (hu : IsColimit (CokernelCofork.ofπ u w)) {T : Scheme.{u}}
    (f : T ⟶ projectiveBundle X F)
    (H : (Scheme.Modules.pullback f).map
      ((Scheme.Modules.pullback (projectiveBundleToBase X F)).map σ ≫
        tautologicalDatumUniv F) = 0) :
    ∃ h : T ⟶ projectiveBundle X G, h ≫ projectiveBundleMapOfEpi u = f := by
  let g := f ≫ projectiveBundleToBase X F
  have hc := CokernelCofork.mapIsColimit _ hu (Scheme.Modules.pullback g)
  exact exists_comp_projectiveBundleMapOfEpi_of_comp_eq u f rfl _ (CokernelCofork.IsColimit.desc' hc
    _ (pullback_map_comp_overQuotientMap_eq_zero σ f rfl H)).2

end DCAG.RelativeProj

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/LocalRingProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Germ.Local
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs

/-!
# Properties of germs of schemes given by their local rings

## Main results

* `AlgebraicGeometry.GermOfScheme.isEtaleLocal_stalk_property`: a property of local rings that is
  invariant under isomorphisms and under étale localization gives an étale-local property of germs
  of schemes.

## References

* [Stacks Project, Tag 04N1](https://stacks.math.columbia.edu/tag/04N1)
* [Stacks Project, Tag 0BBL](https://stacks.math.columbia.edu/tag/0BBL)
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

/-- Let `P` be a property of local rings that is invariant under isomorphisms and that holds at a
prime $p$ of $A$ if and only if it holds at a prime $q$ of $B$ above $p$, for each étale ring map $A
→ B$. Then `P` of the local ring at the marked point is an étale-local property of germs of schemes
(Tags 04N1 and 0BBL). -/
@[stacks 0BBL "germ_criterion"]
theorem GermOfScheme.isEtaleLocal_stalk_property (P : (R : Type u) → [CommRing R] → Prop)
    (hP : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
      (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime],
      q.comap (algebraMap A B) = p →
        (P (Localization.AtPrime p) ↔ P (Localization.AtPrime q)))
    (hP_iso : ∀ {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S],
      (R ≃+* S) → (P R ↔ P S)) :
    GermOfScheme.IsEtaleLocal (fun g ↦ P (g.scheme.presheaf.stalk g.point)) := by
  intro X S f hf
  obtain ⟨r, hr, hEtale⟩ := hf
  subst f
  change P (S.scheme.presheaf.stalk S.point) ↔ P (X.scheme.presheaf.stalk X.point)
  let xR : r.source := ⟨X.point, r.mem_source⟩
  obtain ⟨U, hU, hxU, V, hV, hUV, hAffineEtale⟩ :=
    (etale_iff_forall_etaleAt r.hom).mp hEtale xR
  let x : U := ⟨xR, hxU⟩
  have hxV : r.hom xR ∈ V := (Scheme.Hom.mem_preimage (f := r.hom)).mp (hUV hxU)
  let y : V := ⟨S.point, r.map_point ▸ hxV⟩
  let p : Ideal Γ(S.scheme, V) := (hV.primeIdealOf y).asIdeal
  let q : Ideal Γ(r.source.toScheme, U) := (hU.primeIdealOf x).asIdeal
  have hpq : q.comap (r.hom.appLE V U hUV).hom = p := by
    change ((hU.primeIdealOf x).asIdeal).comap (r.hom.appLE V U hUV).hom =
      (hV.primeIdealOf y).asIdeal
    simpa [xR, x, y, p, q, r.map_point] using congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV hxU)
  let : Algebra Γ(S.scheme, V) Γ(r.source.toScheme, U) :=
    (r.hom.appLE V U hUV).hom.toAlgebra
  let : Algebra.Etale Γ(S.scheme, V) Γ(r.source.toScheme, U) := hAffineEtale
  have hLoc := hP p q hpq
  have key {Y : Scheme.{u}} {W : Y.Opens} (hW : IsAffineOpen W) (y : W) :
      P (Y.presheaf.stalk y) ↔ P (Localization.AtPrime (hW.primeIdealOf y).asIdeal) := by
    let : Algebra Γ(Y, W) (Y.presheaf.stalk y) :=
      TopCat.Presheaf.algebra_section_stalk Y.presheaf y
    let : IsLocalization.AtPrime (Y.presheaf.stalk y) (hW.primeIdealOf y).asIdeal :=
      hW.isLocalization_stalk y
    exact hP_iso (IsLocalization.algEquiv (hW.primeIdealOf y).asIdeal.primeCompl _ _).toRingEquiv
  exact (key hV y).trans (hLoc.trans
    ((key hU x).symm.trans (hP_iso (r.source.stalkIso xR).commRingCatIsoToRingEquiv)))

end AlgebraicGeometry

end

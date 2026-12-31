/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/SpecTranslation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.CompleteDevissageSpecTransport
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothLocusAffine
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.SitesAndSheaves.Density
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraTranslationAt
public import SchemeTheory.MoreOnFlatness.Flat.DevissageProjectiveStages
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.ModuleIsoFlatness
public import SchemeTheory.MorphismsOfSchemes.Flat.AffineComparison
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationExtension
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage

/-!
# From a geometric to an algebraic complete dévissage

Let $A → B$ be a ring map of finite type, let $N$ be a finite $B$-module and let $\mathfrak q$ be a
prime of $B$. A complete dévissage of $\widetilde N/\operatorname{Spec} B/\operatorname{Spec} A$ at
$\mathfrak q$ gives a complete dévissage of $N/B/A$ at $\mathfrak q$.

## Main results

* `Module.nonempty_completeDevissageAt_of_tilde`
* `AlgebraicGeometry.asIdeal_isoSpec_hom_spec`: the prime of `Γ(Spec B, ⊤)` at a point of `Spec B`

## References

* [Stacks Project, Tag 05I0](https://stacks.math.columbia.edu/tag/05I0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The prime of `Γ(Spec B, ⊤)` at a point of `Spec B` is the inverse image of the prime of `B`
under the isomorphism `Γ(Spec B, ⊤) ≅ B`. -/
theorem asIdeal_isoSpec_hom_spec {B : Type u} [CommRing B] (q : PrimeSpectrum B) :
    ((Spec (CommRingCat.of B)).isoSpec.hom q).asIdeal
      = Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.toRingHom
        q.asIdeal := by
  exact congrArg (fun φ : Spec (.of B) ⟶ Spec _ ↦ (φ q).asIdeal) (Scheme.isoSpec_Spec_hom (.of B))

/-- The canonical isomorphism `Γ(Ñ, ⊤) ≅ N` is linear over `Γ(Spec B, ⊤) ≅ B`. -/
private lemma isoTop_symm_smul {B : CommRingCat.{u}} (M : ModuleCat.{u} B) (s : Γ(Spec B, ⊤))
    (n : Γ(tilde M, (⊤ : (Spec B).Opens))) :
    (tilde.isoTop M).toLinearEquiv.symm (s • n) =
      (Scheme.ΓSpecIso B).hom.hom s • (tilde.isoTop M).toLinearEquiv.symm n := by
  have hs : (Scheme.ΓSpecIso B).inv.hom ((Scheme.ΓSpecIso B).hom.hom s) = s :=
    congr($((Scheme.ΓSpecIso B).hom_inv_id).hom s)
  refine .trans (congrArg _ ?_) ((tilde.isoTop M).toLinearEquiv.symm.map_smul _ n)
  exact congrArg (· • n) hs.symm

end AlgebraicGeometry

open AlgebraicGeometry in
/-- Let `A → B` be of finite type, let `N` be a finite `B`-module and let `q` be a prime of `B`. If
`Ñ/Spec B/Spec A` has a complete dévissage at `q`, then so has `N/B/A`. -/
@[stacks 05I0 "(2), the direction from left to right"]
theorem Module.nonempty_completeDevissageAt_of_tilde (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] (N : Type u) [AddCommGroup N] [Module B N]
    [Module.Finite B N] (q : PrimeSpectrum B)
    (hD : Nonempty (@AlgebraicGeometry.CompleteDevissageAt (Spec (.of B)) (Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (tilde (R := .of B) (ModuleCat.of B N)) q
      (locallyOfFiniteType_specMap (R := A) (A := B)) inferInstance
      ((tilde_isFiniteType_iff (R := .of B) (ModuleCat.of B N)).2 inferInstance))) :
    Nonempty (@Module.CompleteDevissageAt A B N _ _ _ _ _ _ _ q.asIdeal q.isPrime) := by
  obtain ⟨D⟩ := hD
  have := q.isPrime
  let X : Scheme.{u} := Spec (.of B)
  let S : Scheme.{u} := Spec (.of A)
  let M : ModuleCat.{u} (CommRingCat.of B) := ModuleCat.of B N
  let f : X ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hl : LocallyOfFiniteType f := locallyOfFiniteType_specMap (R := A) (A := B)
  have ht : (tilde M).IsFiniteType := (tilde_isFiniteType_iff M).2 inferInstance
  have hq : ((X.isoSpec.hom q).asIdeal).IsPrime := (X.isoSpec.hom q).isPrime
  let : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  have : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f hl
  have : Module.Finite Γ(X, ⊤) Γ(tilde M, (⊤ : X.Opens)) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections _ (isAffineOpen_top X)
  exact Module.nonempty_completeDevissageAt_ofRingEquiv (N := Γ(tilde M, (⊤ : X.Opens)))
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
    (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv
    (tilde.isoTop M).toLinearEquiv.symm.toAddEquiv
    (fun x ↦ congr($((Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A B))).symm).hom x))
    (isoTop_symm_smul M) (asIdeal_isoSpec_hom_spec q)
    (Module.nonempty_completeDevissageAt_of_completeDevissageAt (f := f) (F := tilde M)
      (X.isoSpec.hom q).asIdeal hq rfl D)

end

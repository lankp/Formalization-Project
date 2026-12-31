/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/EtaleLocalization/PullbackOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.AffineSections

/-!
# Weakly associated points and open immersions

## Main results

* `AlgebraicGeometry.isWeaklyAssociatedPoint_iff_of_iso`: invariance under isomorphisms of modules
* `AlgebraicGeometry.isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion`: for an open immersion
  $j : X → Y$, a point $x$ is weakly associated to $j^*G$ if and only if $j(x)$ is weakly associated
  to $G$
* `AlgebraicGeometry.isWeaklyAssociatedPoint_Spec_iff`: on an affine scheme, a point is weakly
  associated to a quasi-coherent module if and only if its prime is weakly associated to the module
  of global sections
* `AlgebraicGeometry.isWeaklyAssociatedPrime_iff_of_semilinearEquiv`: invariance of weakly
  associated primes under semilinear isomorphisms

## References

* [Stacks Project, Tag 056L](https://stacks.math.columbia.edu/tag/056L)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A semilinear isomorphism of modules maps weakly associated primes to weakly associated primes.
-/
private theorem IsWeaklyAssociatedPrime.map_of_semilinearEquiv {R S M N : Type*} [CommRing R]
    [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (e : R ≃+* S)
    (f : M ≃+ N) (hf : ∀ r m, f (r • m) = e r • f m) {p : Ideal R}
    (hp : IsWeaklyAssociatedPrime R M p) :
    IsWeaklyAssociatedPrime S N (p.map e.toRingHom) := by
  obtain ⟨m, hm⟩ := hp
  refine ⟨f m, ?_⟩
  have hann : (S ∙ f m).annihilator.comap e.toRingHom = (R ∙ m).annihilator := by
    ext r
    simp only [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton]
    change e r • f m = 0 ↔ r • m = 0
    rw [← hf]
    simpa only [map_zero] using (f.injective.eq_iff (a := r • m) (b := 0))
  rw [← hann] at hm
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_comap_eq e.toRingHom p hm
  rwa [← hqp, Ideal.map_comap_of_surjective e.toRingHom e.surjective q]

/-- Let `f : M ≃+ N` be semilinear over a ring isomorphism `e : R ≃+* S`. A prime of `R` is weakly
associated to `M` if and only if its image in `S` is weakly associated to `N`. -/
theorem isWeaklyAssociatedPrime_iff_of_semilinearEquiv {R S M N : Type*} [CommRing R]
    [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (e : R ≃+* S)
    (f : M ≃+ N) (hf : ∀ r m, f (r • m) = e r • f m) (p : Ideal R) :
    IsWeaklyAssociatedPrime R M p ↔ IsWeaklyAssociatedPrime S N (p.map e.toRingHom) := by
  refine ⟨IsWeaklyAssociatedPrime.map_of_semilinearEquiv e f hf, fun hp => ?_⟩
  have hf' : ∀ s n, f.symm (s • n) = e.symm s • f.symm n := fun s n =>
    f.injective (by simp only [f.apply_symm_apply, hf, e.apply_symm_apply])
  have h := IsWeaklyAssociatedPrime.map_of_semilinearEquiv e.symm f.symm hf' hp
  rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, Ideal.map_of_equiv] at h

/-- The weakly associated points of a module are invariant under isomorphisms. -/
theorem isWeaklyAssociatedPoint_iff_of_iso {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G)
    (x : X) :
    DCAG.Divisors.IsWeaklyAssociatedPoint F x ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint G x := by
  have forward {F G : X.Modules} (e : F ≅ G) (hx : DCAG.Divisors.IsWeaklyAssociatedPoint F x) :
      DCAG.Divisors.IsWeaklyAssociatedPoint G x := by
    let g : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x →ₗ[X.presheaf.stalk x]
        TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x :=
      DCAG.Modules.stalkLinearMap (O := X.presheaf) e.hom.val
    exact Module.weaklyAssociatedPrimes_subset_of_injective (f := g)
      ((SheafOfModules.mono_iff_injective_stalkMap e.hom).1 (inferInstance : Mono e.hom) x) hx
  exact ⟨forward e, forward e.symm⟩

/-- The inverse of the stalk map of an open immersion `j` maps the germ of a function on `U` to the
germ of the same function on `j ''ᵁ U`. -/
private theorem commRingCatIsoToRingEquiv_asIso_stalkMap_symm_germ {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] {x : X} (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) :
    (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv (X.presheaf.germ U x hx a) =
      Y.presheaf.germ (j ''ᵁ U) (j.base x) (by simpa) ((j.appIso U).inv a) := by
  apply (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv.symm.injective
  simp only [RingEquiv.symm_apply_apply]
  change X.presheaf.germ U x hx a =
    j.stalkMap x (Y.presheaf.germ (j ''ᵁ U) (j.base x) (by simpa) ((j.appIso U).inv a))
  rw [j.germ_stalkMap_apply, Scheme.Hom.appIso_inv_app_apply]
  exact (X.presheaf.germ_res_apply _ _ _ _).symm

/-- A germ of a function and a germ of a section of a module at a point come from a common open. -/
private theorem exists_germ_eq_and_germ_eq {X : Scheme.{u}} (M : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (m : M.presheaf.stalk x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) (t : Γ(M, U)),
      X.presheaf.germ U x hx a = r ∧ M.presheaf.germ U x hx t = m := by
  obtain ⟨U₁, hx₁, a, ha⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
  obtain ⟨U₂, hx₂, t, ht⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  let i₁ : U₁ ⊓ U₂ ⟶ U₁ := homOfLE inf_le_left
  let i₂ : U₁ ⊓ U₂ ⟶ U₂ := homOfLE inf_le_right
  exact ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, X.presheaf.map i₁.op a, M.presheaf.map i₂.op t,
    (TopCat.Presheaf.germ_res_apply X.presheaf i₁ x ⟨hx₁, hx₂⟩ a).trans ha,
    (TopCat.Presheaf.germ_res_apply M.presheaf i₂ x ⟨hx₁, hx₂⟩ t).trans ht⟩

/-- The isomorphism of the stalk of the restriction of a module along an open immersion with the
stalk of the module is semilinear over the isomorphism of the local rings. -/
private theorem restrictStalkNatIso_smul {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (G : Y.Modules) (x : X) (r : X.presheaf.stalk x)
    (m : (Scheme.Modules.restrict G j).presheaf.stalk x) :
    letI f : (Scheme.Modules.restrict G j).presheaf.stalk x ≃+ G.presheaf.stalk (j.base x) :=
      ((Scheme.Modules.restrictStalkNatIso j x).app G).addCommGroupIsoToAddEquiv
    f (r • m) = (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv r • f m := by
  let f : (Scheme.Modules.restrict G j).presheaf.stalk x ≃+ G.presheaf.stalk (j.base x) :=
    ((Scheme.Modules.restrictStalkNatIso j x).app G).addCommGroupIsoToAddEquiv
  obtain ⟨U, hx, a', t', ha', ht'⟩ := exists_germ_eq_and_germ_eq (Scheme.Modules.restrict G j) x r m
  have hfm (s : Γ(Scheme.Modules.restrict G j, U)) :
      f ((Scheme.Modules.restrict G j).presheaf.germ U x hx s) =
        G.presheaf.germ (j ''ᵁ U) (j.base x) (by simpa) s :=
    ConcreteCategory.congr_hom
      (Scheme.Modules.germ_restrictStalkNatIso_hom_app j x G hx) s
  rw [← ha', ← ht']
  refine (congrArg f
    (PresheafOfModules.germ_smul (Scheme.Modules.restrict G j).val x U hx a' t').symm).trans ?_
  refine (hfm (a' • t')).trans ?_
  rw [commRingCatIsoToRingEquiv_asIso_stalkMap_symm_germ j U hx, hfm]
  have hs := Scheme.Modules.smul_restrictAppIso_hom_apply j G U a' t'
  change a' • t' = (G.smul ((j.appIso U).inv a')).asHom.hom t' at hs
  rw [hs]
  let z : Γ(G, j ''ᵁ U) := t'
  change G.presheaf.germ (j ''ᵁ U) (j.base x) (by simpa)
    ((G.smul ((j.appIso U).inv a')).asHom.hom z) = _
  rw [G.smul_apply ((j.appIso U).inv a') z]
  change TopCat.Presheaf.germ G.val.presheaf (j ''ᵁ U) (j.base x) (by simpa)
    (((j.appIso U).inv a') • z) = _
  exact PresheafOfModules.germ_smul G.val (j.base x) (j ''ᵁ U) (by simpa)
    ((j.appIso U).inv a') z

/-- Let `j : X ⟶ Y` be an open immersion. A point `x` is weakly associated to the restriction of a
module to `X` if and only if `j x` is weakly associated to the module. -/
theorem isWeaklyAssociatedPoint_restrict_iff {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (G : Y.Modules) (x : X) :
    DCAG.Divisors.IsWeaklyAssociatedPoint (Scheme.Modules.restrict G j) x ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint G (j.base x) := by
  let e : (X.presheaf.stalk x) ≃+* (Y.presheaf.stalk (j.base x)) :=
    (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv
  let f : (Scheme.Modules.restrict G j).presheaf.stalk x ≃+ G.presheaf.stalk (j.base x) :=
    ((Scheme.Modules.restrictStalkNatIso j x).app G).addCommGroupIsoToAddEquiv
  change IsWeaklyAssociatedPrime _ ((Scheme.Modules.restrict G j).presheaf.stalk x) _ ↔
    IsWeaklyAssociatedPrime _ (G.presheaf.stalk (j.base x)) _
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal e]
  exact isWeaklyAssociatedPrime_iff_of_semilinearEquiv e f (restrictStalkNatIso_smul j G x) _

/-- Let `j : X ⟶ Y` be an open immersion. A point `x` is weakly associated to the inverse image of a
module on `X` if and only if `j x` is weakly associated to the module. -/
theorem isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (G : Y.Modules) (x : X) :
    DCAG.Divisors.IsWeaklyAssociatedPoint ((Scheme.Modules.pullback j).obj G) x ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint G (j.base x) :=
  (isWeaklyAssociatedPoint_iff_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback j).app G) x).symm.trans
    (isWeaklyAssociatedPoint_restrict_iff j G x)

/-- A point of an affine scheme is weakly associated to a quasi-coherent module if and only if its
prime is weakly associated to the module of global sections. -/
theorem isWeaklyAssociatedPoint_Spec_iff (R : Type u) [CommRing R]
    (G : (Spec (.of R)).Modules) [G.IsQuasicoherent] (x : Spec (.of R)) :
    DCAG.Divisors.IsWeaklyAssociatedPoint G x ↔
      IsWeaklyAssociatedPrime R ((moduleSpecΓFunctor (R := .of R)).obj G) x.asIdeal := by
  let hU := isAffineOpen_top (Spec (.of R))
  let q : Ideal Γ(Spec (.of R), ⊤) := (hU.primeIdealOf ⟨x, trivial⟩).asIdeal
  let e : Γ(Spec (.of R), ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let f : Γ(G, ⊤) ≃+ ↑((moduleSpecΓFunctor (R := .of R)).obj G) := AddEquiv.refl _
  have hf : ∀ r m, f (r • m) = e r • f m := by
    intro r m
    have he : (Scheme.ΓSpecIso (.of R)).inv.hom (e r) = r := e.symm_apply_apply r
    change r • m = (Scheme.ΓSpecIso (.of R)).inv.hom (e r) • m
    rw [he]
  have hqeq : q = PrimeSpectrum.comap e.toRingHom x := by
    dsimp [q]
    apply congrArg PrimeSpectrum.asIdeal
    change hU.isoSpec.hom ⟨x, trivial⟩ = PrimeSpectrum.comap e.toRingHom x
    have h := hU.isoSpec_hom
    rw [Scheme.Opens.toSpecΓ_top, ← SpecMap_ΓSpecIso_hom] at h
    exact congr($h ⟨x, trivial⟩)
  have hmap : q.map e.toRingHom = x.asIdeal := by
    rw [hqeq]
    exact Ideal.map_comap_of_surjective e.toRingHom e.surjective x.asIdeal
  rw [← hmap, ← isWeaklyAssociatedPrime_iff_of_semilinearEquiv e f hf q]
  exact (isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint G ⊤ hU x trivial).symm

end AlgebraicGeometry

end

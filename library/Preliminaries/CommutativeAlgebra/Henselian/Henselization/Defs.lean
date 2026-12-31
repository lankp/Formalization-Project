/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/Henselization/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.CoconeOfRingCocone
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Henselizations of a local ring

Let `R` be a local ring with residue field `κ` and let `κ ⊆ L` be an extension.

## Main definitions

* `IsLocalRing.IsHenselization R L Rh`: the local `R`-algebra `Rh` is henselian, a filtered colimit
  of étale `R`-algebras, and has the residue field `L` over `κ`. For `L = κ` it is the henselization
  of `R`, for a separable algebraic closure `L` of `κ` a strict henselization.
* `DCAG.Henselization.Shared.commAlgCatRestrictScalarsEquivalence`: the equivalence of
  `CommAlgCat S` and `CommAlgCat R` for `R ≃+* S`.

## Main results

* `IsLocalRing.IsHenselization.isLocalHom`, `IsLocalRing.IsHenselization.faithfullyFlat`: `R → Rh`
  is local and faithfully flat.
* `IsLocalRing.IsHenselization.map_maximalIdeal`: `𝔪_R` generates the maximal ideal of `Rh`.

## Implementation notes

The colimit is one of `ULift.{u} Rh` in `CommAlgCat.{max u w} R`, so `R`, `L` and `Rh` have
independent universes. The isomorphism of `L` with the residue field of `Rh` is not part of the
data; it is unique only up to automorphisms of `L/κ`.

## References

* [StacksProject 04GQ](https://stacks.math.columbia.edu/tag/04GQ), Definition 10.155.3
* [StacksProject 04GN](https://stacks.math.columbia.edu/tag/04GN), existence of `R → R^h`
* [StacksProject 04GP](https://stacks.math.columbia.edu/tag/04GP), existence of `R → R^{sh}`
* [StacksProject 08HT](https://stacks.math.columbia.edu/tag/08HT), uniqueness up to unique
  isomorphism, which is what makes the definite article and item (3) legitimate
* [StacksProject 0BSL](https://stacks.math.columbia.edu/tag/0BSL), the intermediate residue
  extensions

## Tags

henselization, strict henselization, henselian local ring, strictly henselian, separable algebraic
closure, ind-étale, étale algebra, filtered colimit, residue field
-/

@[expose] public section

universe u v w

open IsLocalRing in
/-- A local `R`-algebra `Rh` is a henselization of the local ring `R` with residue field `L ⊇ κ(R)`
if it is henselian, a filtered colimit of étale `R`-algebras, and has the residue field `L` over
`κ(R)`. For `L = κ(R)` this is the henselization of `R`, for a separable algebraic closure `L` of
`κ(R)` a strict henselization. -/
@[stacks 04GQ,
  ega "IV 18.8.7"]
class IsLocalRing.IsHenselization (R : Type u) [CommRing R] [IsLocalRing R]
    (L : Type v) [Field L] [Algebra (ResidueField R) L]
    (Rh : Type w) [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh] : Prop where
  /-- A henselization is a henselian local ring. -/
  henselian : HenselianLocalRing Rh
  /-- A henselization of `R` is a filtered colimit of étale `R`-algebras, i.e. an ind-étale
  `R`-algebra. -/
  ind_etale : (CommAlgCat.etale.{max u w} R).ind.{max u w}
    (CommAlgCat.of R (ULift.{u} Rh))
  /-- The residue field of a henselization of `R` with residue field `L` is `L`, compatibly with
  the given extension `κ ⊆ L` of the residue field of `R`. -/
  exists_residueFieldEquiv : ∃ e : L ≃+* ResidueField Rh, ∀ x : R,
    e (algebraMap (ResidueField R) L (residue R x)) = residue Rh (algebraMap R Rh x)

namespace IsLocalRing.IsHenselization

open CategoryTheory CategoryTheory.Limits IsLocalRing

/-- In a common universe, the lifted colimit condition is the usual ind-étale condition. -/
theorem ind_etale_of_universe_le {R : Type u} [CommRing R] [IsLocalRing R]
    (L : Type v) [Field L] [Algebra (ResidueField R) L]
    {Rh : Type (max u w)} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R L Rh] :
    (CommAlgCat.etale.{max u w} R).ind.{max u w} (CommAlgCat.of R Rh) :=
  (CommAlgCat.etale R).ind.prop_of_iso (CommAlgCat.isoMk (ULift.algEquiv : ULift.{u} Rh ≃ₐ[R] Rh))
    (ind_etale (R := R) (L := L) (Rh := Rh))

/-- Construct a henselization from an unlifted presentation in a common universe. -/
theorem of_ind_etale {R : Type u} [CommRing R] [IsLocalRing R]
    {L : Type v} [Field L] [Algebra (ResidueField R) L]
    {Rh : Type (max u w)} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    (hh : HenselianLocalRing Rh)
    (hi : (CommAlgCat.etale.{max u w} R).ind.{max u w} (CommAlgCat.of R Rh))
    (he : ∃ e : L ≃+* ResidueField Rh, ∀ x : R,
      e (algebraMap (ResidueField R) L (residue R x)) = residue Rh (algebraMap R Rh x)) :
    IsHenselization R L Rh :=
  ⟨hh, (CommAlgCat.etale R).ind.prop_of_iso
    (CommAlgCat.isoMk (ULift.algEquiv : ULift.{u} Rh ≃ₐ[R] Rh).symm) hi, he⟩

/-- The structure map of a henselization is local. This follows from the compatible
identification of its residue field with the prescribed extension of the residue field of `R`. -/
theorem isLocalHom {R : Type u} [CommRing R] [IsLocalRing R]
    {L : Type v} [Field L] [Algebra (ResidueField R) L]
    {Rh : Type w} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R L Rh] : IsLocalHom (algebraMap R Rh) := by
  obtain ⟨e, he⟩ := exists_residueFieldEquiv (R := R) (L := L) (Rh := Rh)
  apply ((local_hom_TFAE (algebraMap R Rh)).out 4 1).mp
  intro x hx
  apply (residue_eq_zero_iff _).mp
  rw [← he x, (residue_eq_zero_iff _).mpr hx, map_zero, map_zero]

private theorem exists_rep_fin {R : Type u} [CommRing R]
    {J : Type w} [Category J] [IsFiltered J] {F : J ⥤ CommAlgCat.{w} R}
    (c : Cocone F) (hc : IsColimit c) {l : ℕ} (x : Fin l → (c.pt : Type w)) :
    ∃ j : J, ∃ y : Fin l → (F.obj j : Type w), ∀ i, (c.ι.app j).hom (y i) = x i := by
  classical
  have : Nonempty J := IsFiltered.nonempty
  choose j y hy using fun i ↦ CommAlgCat.exists_app_eq hc (x i)
  obtain ⟨k, hk⟩ := (CommAlgCat.directed_range c).finset_le (Finset.univ.image j)
  choose z hz using fun i ↦ hk (j i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) ⟨y i, hy i⟩
  exact ⟨k, z, hz⟩

/-- A filtered colimit of étale algebras is flat (Stacks 00U2 and 05UT). -/
theorem _root_.CommAlgCat.flat_of_ind_etale {R : Type u} {S : Type w}
    [CommRing R] [CommRing S] [Algebra R S]
    (hind : (CommAlgCat.etale.{w} R).ind.{w} (CommAlgCat.of R S)) : Module.Flat R S := by
  classical
  obtain ⟨J, _, _, pres, hpres⟩ := hind
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l f x hx
  obtain ⟨j, y, hy⟩ := exists_rep_fin pres.cocone pres.isColimit x
  have hz : (pres.ι.app j).hom (∑ i, f i • y i) = (pres.ι.app j).hom 0 := by
    simpa only [map_sum, map_smul, map_zero, hy] using hx
  obtain ⟨k, a, b, hab⟩ := Concrete.isColimit_exists_of_rep_eq
    (pres.diag ⋙ forget₂ (CommAlgCat.{w} R) CommRingCat)
    (DCAG.CommAlgCat.isColimitForgetToCommRing pres.isColimit) (∑ i, f i • y i) 0 hz
  have hrel : ∑ i, f i • (pres.diag.map a).hom (y i) = 0 := by
    change (pres.diag.map a).hom (∑ i, f i • y i) = (pres.diag.map b).hom 0 at hab
    simpa only [map_sum, map_smul, map_zero] using hab
  have : Algebra.Etale R (pres.diag.obj k : Type w) := hpres k
  obtain ⟨m, coeff, z, hzrep, hcoeff⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation.mp (inferInstance : Module.Flat R
      (pres.diag.obj k : Type w))) hrel
  refine ⟨m, coeff, fun q ↦ (pres.ι.app k).hom (z q), ?_, hcoeff⟩
  intro i
  rw [← hy i]
  calc
    (pres.ι.app j).hom (y i) = (pres.ι.app k).hom ((pres.diag.map a).hom (y i)) :=
      (ConcreteCategory.congr_hom (pres.w a) (y i)).symm
    _ = _ := by simp only [hzrep i, map_sum, map_smul]

/-- Flatness over the base implies flatness over an ind-étale algebra. Every finite
relation has its coefficients in one étale stage, where this is the unramified case. -/
theorem _root_.CommAlgCat.flat_of_ind_etale_restrictScalars
    {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.Flat R B]
    (hind : (CommAlgCat.etale.{v} R).ind.{v} (CommAlgCat.of R A)) :
    Module.Flat A B := by
  classical
  obtain ⟨J, _, _, pres, hpres⟩ := hind
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l f x hx
  obtain ⟨j, g, hg⟩ := exists_rep_fin pres.cocone pres.isColimit f
  let T := (pres.diag.obj j : Type v)
  let φ : T →ₐ[R] A := (pres.ι.app j).hom
  let : Algebra T B := ((algebraMap A B).comp φ.toRingHom).toAlgebra
  have : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R B r = algebraMap A B (φ (algebraMap R T r))
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply R A B]
  have : Algebra.Etale R T := hpres j
  have : Module.Flat T B := Algebra.FormallyUnramified.flat_of_restrictScalars R T B
  have hs (c : T) (b : B) : c • b = φ c • b := by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  have hrel : ∑ i, g i • x i = 0 := by simpa only [hs, φ, hg] using hx
  obtain ⟨m, coeff, z, hz, hcoeff⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation.mp (inferInstance : Module.Flat T B)) hrel
  refine ⟨m, fun i k ↦ φ (coeff i k), z, ?_, ?_⟩
  · intro i
    simpa only [hs] using hz i
  · intro k
    simpa only [map_sum, map_mul, φ, hg, map_zero] using congrArg φ (hcoeff k)

private theorem exists_mul_mem_map_maximalIdeal {R : Type u} {A : Type w}
    [CommRing R] [IsLocalRing R]
    [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime]
    [q.LiesOver (maximalIdeal R)] {y : A} (hy : y ∈ q) :
    ∃ g ∉ q, g * y ∈ (maximalIdeal R).map (algebraMap R A) := by
  have hlocal : IsLocalHom (algebraMap R (Localization.AtPrime q)) := by
    refine ((local_hom_TFAE (algebraMap R (Localization.AtPrime q))).out 4 1).1 fun r hr ↦ ?_
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R A (Localization.AtPrime q)]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2
      ((Ideal.mem_of_liesOver q (maximalIdeal R) r).1 hr)
  have h : algebraMap A (Localization.AtPrime q) y ∈ maximalIdeal (Localization.AtPrime q) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q y).2 hy
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R),
    IsScalarTower.algebraMap_eq R A (Localization.AtPrime q), ← Ideal.map_map] at h
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := q.primeCompl)
    (S := Localization.AtPrime q) _ _).1 h

/-- The maximal ideal of a local ind-étale algebra is extended from the base. -/
theorem _root_.CommAlgCat.map_maximalIdeal_of_ind_etale {R : Type u} {S : Type w}
    [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hind : (CommAlgCat.etale.{w} R).ind.{w} (CommAlgCat.of R S)) :
    (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
  classical
  obtain ⟨J, _, _, pres, hpres⟩ := hind
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.2 (maximalIdeal_comap (algebraMap R S)).ge
  · intro x hx
    obtain ⟨j, y, hy⟩ := CommAlgCat.exists_app_eq pres.isColimit x
    let q := (maximalIdeal S).comap (pres.ι.app j).hom
    have : (maximalIdeal S).IsPrime := (maximalIdeal.isMaximal S).isPrime
    have : q.IsPrime := Ideal.IsPrime.comap (pres.ι.app j).hom
    have hq : q.LiesOver (maximalIdeal R) := ⟨by
      ext r
      rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
      exact ((SetLike.ext_iff.1 (maximalIdeal_comap (algebraMap R S))) r).symm⟩
    have : Algebra.Etale R (pres.diag.obj j : Type w) := hpres j
    have hyq : y ∈ q := by
      change (pres.ι.app j).hom y ∈ maximalIdeal S
      rwa [hy]
    obtain ⟨g, hg, hgy⟩ := exists_mul_mem_map_maximalIdeal (R := R) q hyq
    let gs : S := (pres.ι.app j).hom g
    have hgu : IsUnit gs := notMem_maximalIdeal.mp (by simpa [gs, q] using hg)
    rw [← hy]
    have hprod := DCAG.Henselization.EtaleColimit.mem_map_of_algHom
      (R := R) (A := (pres.diag.obj j : Type w)) (B := S) (pres.ι.app j).hom hgy
    simp only [map_mul] at hprod
    exact (Ideal.unit_mul_mem_iff_mem _ hgu).mp hprod

/-- A henselization is flat over its base ring, since it is a filtered colimit of étale
algebras. -/
theorem flat {R : Type u} [CommRing R] [IsLocalRing R]
    {L : Type v} [Field L] [Algebra (ResidueField R) L]
    {Rh : Type w} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R L Rh] : Module.Flat R Rh := by
  have : Module.Flat R (ULift.{u} Rh) :=
    CommAlgCat.flat_of_ind_etale (ind_etale (R := R) (L := L) (Rh := Rh))
  exact Module.Flat.of_linearEquiv (ULift.algEquiv : ULift.{u} Rh ≃ₐ[R] Rh).symm.toLinearEquiv

/-- A henselization of a local ring is faithfully flat. -/
theorem faithfullyFlat {R : Type u} [CommRing R] [IsLocalRing R]
    {L : Type v} [Field L] [Algebra (ResidueField R) L]
    {Rh : Type w} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R L Rh] : Module.FaithfullyFlat R Rh :=
  have : Module.Flat R Rh := flat (L := L)
  have : IsLocalHom (algebraMap R Rh) := isLocalHom (L := L)
  Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- The maximal ideal of a henselization is generated by the maximal ideal of its base. See also
[EGA, IV 18.6.6]. -/
theorem map_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R]
    {L : Type v} [Field L] [Algebra (ResidueField R) L]
    {Rh : Type w} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R L Rh] :
    (maximalIdeal R).map (algebraMap R Rh) = maximalIdeal Rh := by
  have : IsLocalHom (algebraMap R Rh) := isLocalHom (L := L)
  let e : ULift.{u} Rh ≃ₐ[R] Rh := ULift.algEquiv
  have : IsLocalRing (ULift.{u} Rh) := e.symm.toRingEquiv.isLocalRing
  have he : e.toRingHom.comp (algebraMap R (ULift.{u} Rh)) = algebraMap R Rh :=
    e.toAlgHom.comp_algebraMap
  have : IsLocalHom (algebraMap R (ULift.{u} Rh)) := by
    rw [← e.symm.toAlgHom.comp_algebraMap]
    infer_instance
  have h := CommAlgCat.map_maximalIdeal_of_ind_etale
    (ind_etale (R := R) (L := L) (Rh := Rh))
  have h' := congrArg (Ideal.map e.toRingHom) h
  simpa only [Ideal.map_map, he,
    map_maximalIdeal_of_surjective e.toRingHom e.surjective] using h'

end IsLocalRing.IsHenselization

namespace DCAG.Henselization.Shared

open CategoryTheory CategoryTheory.Limits IsLocalRing

/-- Restriction of scalars along a ring equivalence `e : R ≃+* S`, as a functor from
commutative `S`-algebras to commutative `R`-algebras. -/
def commAlgCatRestrictScalars {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : CommAlgCat.{w} S ⥤ CommAlgCat.{w} R where
  obj A := by
    letI : Algebra R A := ((algebraMap S A).comp e.toRingHom).toAlgebra
    exact CommAlgCat.of R A
  map {A B} f := by
    letI : Algebra R A := ((algebraMap S A).comp e.toRingHom).toAlgebra
    letI : Algebra R B := ((algebraMap S B).comp e.toRingHom).toAlgebra
    exact CommAlgCat.ofHom
      { f.hom.toRingHom with commutes' := fun r ↦ f.hom.commutes (e r) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction of scalars along a ring equivalence is an equivalence of categories of
commutative algebras. -/
def commAlgCatRestrictScalarsEquivalence {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] (e : R ≃+* S) : CommAlgCat.{w} S ≌ CommAlgCat.{w} R where
  functor := commAlgCatRestrictScalars e
  inverse := commAlgCatRestrictScalars e.symm
  unitIso := NatIso.ofComponents (fun A ↦ CommAlgCat.isoMk <|
    @AlgEquiv.ofRingEquiv (f := RingEquiv.refl _) _ _ _ _ _ _ A.algebra
      ((commAlgCatRestrictScalars e.symm).obj ((commAlgCatRestrictScalars e).obj A)).algebra
      (fun s ↦ by
        change algebraMap S A s = algebraMap S A (e (e.symm s))
        rw [e.apply_symm_apply]))
  counitIso := NatIso.ofComponents (fun A ↦ CommAlgCat.isoMk <|
    @AlgEquiv.ofRingEquiv (f := RingEquiv.refl _) _ _ _ _ _ _
      ((commAlgCatRestrictScalars e).obj
        ((commAlgCatRestrictScalars e.symm).obj A)).algebra A.algebra
      (fun r ↦ by
        change algebraMap R A (e.symm (e r)) = algebraMap R A r
        rw [e.symm_apply_apply]))

/-- An ind-étale algebra stays ind-étale after restricting scalars along an isomorphism of base
rings: the isomorphism is itself étale, so the étale stages remain étale. -/
theorem ind_etale_restrictScalars {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (A : CommAlgCat.{w} S) (h : (CommAlgCat.etale S).ind.{w} A) :
    (CommAlgCat.etale R).ind.{w} ((commAlgCatRestrictScalars e).obj A) := by
  obtain ⟨J, _, _, pres, het⟩ := h
  refine ⟨J, inferInstance, inferInstance,
    pres.map (commAlgCatRestrictScalarsEquivalence e).functor, fun j ↦ ?_⟩
  let : Algebra R S := e.toRingHom.toAlgebra
  let : Algebra R (pres.diag.obj j) :=
    ((algebraMap S (pres.diag.obj j)).comp e.toRingHom).toAlgebra
  have : IsScalarTower R S (pres.diag.obj j) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale R S :=
    Algebra.Etale.of_equiv (show R ≃ₐ[R] S from { e with commutes' := fun _ ↦ rfl })
  have : Algebra.Etale S (pres.diag.obj j) := het j
  exact Algebra.Etale.comp R S (pres.diag.obj j)

end DCAG.Henselization.Shared

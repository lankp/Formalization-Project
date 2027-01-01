/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/SpreadingOut/ColimitSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.EssentialFiniteness.ColimitFinitePresentation.BaseChangeLocalization
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Colimit.Ring
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.Algebra.Category.Grp.Colimits

public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Composition
public import Preliminaries.CommutativeAlgebra.Module.DirectLimit.FinitePresentation
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A module of finite presentation as a colimit over local rings

## Main definitions

* `DCAG.SpreadingOut.LocalModuleSystem.sysFunctor`: a directed system of rings as a functor.
* `DCAG.SpreadingOut.LocalModuleSystem.sysIsColimit`: its direct limit is a colimit.
* `DCAG.SpreadingOut.LocalModuleSystem.tensorSystem`: the system `B_i ⊗ P` of a module `P` over one
  stage.
* `DCAG.SpreadingOut.LocalModuleSystem.isColimitTensorCocone`: its colimit is `S ⊗ P`.

## Main results

* `RingHom.EssentiallyOfFinitePresentation.exists_isColimit_essFiniteType_module`: a local
  homomorphism `R → S` of local rings, essentially of finite presentation, with a finitely presented
  `S`-module `M`, is a directed colimit of local homomorphisms `R_λ → S_λ` of rings essentially of
  finite type over `ℤ`, with finite modules `M_λ`; the transition maps come from base change and
  localization.

## References

* [Stacks Project, Tag 00QX](https://stacks.math.columbia.edu/tag/00QX)
-/

@[expose] public section

universe u

namespace DCAG.SpreadingOut.LocalModuleSystem

open CategoryTheory Limits
open scoped TensorProduct

/-- A localization of `P` which is a local ring is the localization of `P` at the
contraction of its maximal ideal: every element of `P` outside that contraction already
maps to a unit, so inverting it changes nothing. -/
lemma isLocalization_primeCompl_comap_maximalIdeal
    {P S : Type*} [CommRing P] [CommRing S] [Algebra P S] (T : Submonoid P)
    [IsLocalization T S] [IsLocalRing S] :
    IsLocalization ((IsLocalRing.maximalIdeal S).comap (algebraMap P S)).primeCompl S := by
  refine IsLocalization.of_le T _ (fun t ht ↦ ?_) (fun n hn ↦ ?_)
  · simpa [Ideal.primeCompl, IsLocalRing.notMem_maximalIdeal] using
      IsLocalization.map_units S ⟨t, ht⟩
  · exact IsLocalRing.notMem_maximalIdeal.mp hn

/-- A local ring `S` which is essentially of finite presentation over `R` is the localization at a
prime of a finitely presented `R`-algebra. -/
@[ega "IV 1.3.10" "special case"]
private theorem exists_finitePresentation_isLocalization_atPrime
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing S]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra R P) (_ : Algebra.FinitePresentation R P)
      (_ : Algebra P S) (q : Ideal P) (_ : q.IsPrime) (_ : IsLocalization q.primeCompl S),
      ∀ x : R, algebraMap P S (algebraMap R P x) = algebraMap R S x := by
  let _ : Algebra R S := (algebraMap R S).toAlgebra
  obtain ⟨P, hcr, halgRP, halgPS, hst, hfp, T, hT⟩ := hS
  let _ := hcr
  let _ := halgRP
  let _ := halgPS
  let _ := hst
  let _ := hfp
  let _ := hT
  exact ⟨P, hcr, halgRP, hfp, halgPS,
    (IsLocalRing.maximalIdeal S).comap (algebraMap P S), Ideal.IsPrime.comap _,
    isLocalization_primeCompl_comap_maximalIdeal T,
    fun x ↦ (IsScalarTower.algebraMap_apply R P S x).symm⟩

/-! ### Directed systems of rings as functors -/

section System

variable {Λ : Type u} [Preorder Λ]
  (Robj : Λ → Type u) [∀ i, CommRing (Robj i)]
  (fR : ∀ i j, i ≤ j → Robj i →+* Robj j)
  (hdir : DirectedSystem Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)))

/-- A directed system of commutative rings over a preorder `Λ`, read as a functor
`Λ ⥤ CommRingCat`. The functoriality is exactly the `DirectedSystem` laws. -/
abbrev sysFunctor : Λ ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (Robj i)
  map {i j} h := CommRingCat.ofHom (fR i j (leOfHom h))
  map_id i := by ext x; exact hdir.map_self x
  map_comp {i j k} h h' := by ext x; exact (hdir.map_map (leOfHom h) (leOfHom h') x).symm

/-- Compatibility of the legs of a cocone on `sysFunctor` with the transition maps, read
on elements. -/
lemma sysFunctor_leg_comp (s : Cocone (sysFunctor Robj fR hdir)) (i j : Λ)
    (hij : i ≤ j) (x : Robj i) :
    (s.ι.app j).hom (fR i j hij x) = (s.ι.app i).hom x :=
  congrArg (fun g ↦ CommRingCat.Hom.hom g x) (s.w (homOfLE hij))

/-- The ring homomorphism out of the direct limit induced by a cocone on `sysFunctor`. -/
noncomputable def sysLift (s : Cocone (sysFunctor Robj fR hdir)) :
    Ring.DirectLimit Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)) →+* s.pt :=
  Ring.DirectLimit.lift Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)) s.pt
    (fun i ↦ (s.ι.app i).hom) (fun i j hij x ↦ sysFunctor_leg_comp Robj fR hdir s i j hij x)

private lemma sysLift_of (s : Cocone (sysFunctor Robj fR hdir)) (i : Λ) (x : Robj i) :
    sysLift Robj fR hdir s (Ring.DirectLimit.of Robj _ i x) = (s.ι.app i).hom x :=
  Ring.DirectLimit.lift_of _ _ _ i x

variable (R : Type u) [CommRing R]
  (eR : Ring.DirectLimit Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)) ≃+* R)

/-- The cocone on `sysFunctor` with apex `R` whose legs are the structure maps of the direct
limit, read through an isomorphism of the direct limit with `R`. -/
@[ega "0 1.4.5" "more general"]
noncomputable def sysCocone :
    sysFunctor Robj fR hdir ⟶ (Functor.const Λ).obj (CommRingCat.of R) where
  app i := CommRingCat.ofHom (eR.toRingHom.comp (Ring.DirectLimit.of Robj _ i))
  naturality {i j} h := by
    ext x
    exact congrArg eR (Ring.DirectLimit.of_f (i := i) (j := j) (leOfHom h) x)

/-- `R` together with the structure maps of the direct limit is the colimit of `sysFunctor`
in `CommRingCat`: the legs are jointly surjective, and a map out of the direct limit is
determined by its restrictions. -/
@[ega "0 1.4.5" "more general"]
noncomputable def sysIsColimit [Nonempty Λ] [IsDirected Λ (· ≤ ·)] :
    IsColimit (Cocone.mk (CommRingCat.of R) (sysCocone Robj fR hdir R eR)) where
  desc s := CommRingCat.ofHom ((sysLift Robj fR hdir s).comp eR.symm.toRingHom)
  fac s i := by
    ext x
    change sysLift Robj fR hdir s (eR.symm (eR (Ring.DirectLimit.of Robj _ i x))) = _
    rw [eR.symm_apply_apply]
    exact sysLift_of Robj fR hdir s i x
  uniq s m hm := by
    ext y
    obtain ⟨i, x, hx⟩ := Ring.DirectLimit.exists_of (eR.symm y)
    have hy : eR (Ring.DirectLimit.of Robj _ i x) = y := by
      rw [hx, eR.apply_symm_apply]
    have h1 : m.hom (eR (Ring.DirectLimit.of Robj _ i x)) = (s.ι.app i).hom x :=
      congrArg (fun g ↦ CommRingCat.Hom.hom g x) (hm i)
    rw [← hy, h1]
    change _ = sysLift Robj fR hdir s (eR.symm (eR (Ring.DirectLimit.of Robj _ i x)))
    rw [eR.symm_apply_apply]
    exact (sysLift_of Robj fR hdir s i x).symm

include hdir in
/-- In a directed system of local rings and local homomorphisms, the maps to the colimit are local
homomorphisms. -/
private lemma isLocalHom_directLimit_of [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    (hloc : ∀ i j (hij : i ≤ j), IsLocalHom (fR i j hij)) (i : Λ) :
    IsLocalHom (eR.toRingHom.comp (Ring.DirectLimit.of Robj _ i)) := by
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨b, hb0⟩ := ha.exists_right_inv
  have hb : eR (Ring.DirectLimit.of Robj _ i a) * b = 1 := hb0
  obtain ⟨j, y, hy⟩ := Ring.DirectLimit.exists_of (eR.symm b)
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  have hb' : eR (Ring.DirectLimit.of Robj _ k (fR i k hik a * fR j k hjk y)) = 1 := by
    rw [map_mul, Ring.DirectLimit.of_f, Ring.DirectLimit.of_f, map_mul, hy,
      eR.apply_symm_apply, hb]
  have hz : Ring.DirectLimit.of Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)) k
      (fR i k hik a * fR j k hjk y - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact eR.injective (by rw [hb', map_one])
  obtain ⟨l, hkl, hl⟩ := Ring.DirectLimit.of.zero_exact hz
  rw [map_sub, map_one, map_mul, sub_eq_zero] at hl
  have hunit : IsUnit (fR i l (hik.trans hkl) a) := by
    refine IsUnit.of_mul_eq_one (fR k l hkl (fR j k hjk y)) ?_
    rwa [← hdir.map_map hik hkl a]
  exact (hloc i l (hik.trans hkl)).1 _ hunit

/-- The legs of the colimit cocone `sysCocone` are local homomorphisms. -/
lemma isLocalHom_sysCocone_app [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    (hloc : ∀ i j (hij : i ≤ j), IsLocalHom (fR i j hij)) (i : Λ) :
    IsLocalHom ((sysCocone Robj fR hdir R eR).app i).hom :=
  isLocalHom_directLimit_of Robj fR hdir R eR hloc i

end System

section NatTrans

variable {Λ : Type u} [Preorder Λ]
  (Robj Sobj : Λ → Type u) [∀ i, CommRing (Robj i)] [∀ i, CommRing (Sobj i)]
  (fR : ∀ i j, i ≤ j → Robj i →+* Robj j) (fS : ∀ i j, i ≤ j → Sobj i →+* Sobj j)
  (hRdir : DirectedSystem Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)))
  (hSdir : DirectedSystem Sobj (fun i j h ↦ (fS i j h : Sobj i → Sobj j)))
  (ψ : ∀ i, Robj i →+* Sobj i)
  (comm : ∀ i j (hij : i ≤ j), (ψ j).comp (fR i j hij) = (fS i j hij).comp (ψ i))

/-- A morphism of directed systems of rings, read as a natural transformation of the
associated functors: the commuting squares of the system are its naturality. -/
def sysNatTrans : sysFunctor Robj fR hRdir ⟶ sysFunctor Sobj fS hSdir where
  app i := CommRingCat.ofHom (ψ i)
  naturality {i j} h := by
    ext x
    exact DFunLike.congr_fun (comm i j (leOfHom h)) x

/-- The two colimit cocones intertwine the morphism of systems with the map of colimits. -/
lemma directLimit_of_intertwine {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (eR : Ring.DirectLimit Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)) ≃+* R)
    (eS : Ring.DirectLimit Sobj (fun i j h ↦ (fS i j h : Sobj i → Sobj j)) ≃+* S)
    (hcomm : (algebraMap R S).comp eR.toRingHom
      = eS.toRingHom.comp (Ring.DirectLimit.map ψ comm))
    (i : Λ) (x : Robj i) :
    eS (Ring.DirectLimit.of Sobj (fun i j h ↦ (fS i j h : Sobj i → Sobj j)) i (ψ i x))
      = algebraMap R S
        (eR (Ring.DirectLimit.of Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)) i x)) := by
  have h2 := DFunLike.congr_fun hcomm
    (Ring.DirectLimit.of Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)) i x)
  rw [RingHom.comp_apply, RingHom.comp_apply, Ring.DirectLimit.map_apply_of] at h2
  exact h2.symm

end NatTrans

/-- If `Z` is the localization of `Q` at a prime and `e : P ≃+* Q` is compatible with the two
algebra structures on `Z`, then `Z` is the localization of `P` at the contracted prime. -/
theorem exists_isLocalization_primeCompl_of_ringEquiv
    {P Q Z : Type u} [CommRing P] [CommRing Q] [CommRing Z]
    [Algebra P Z] [Algebra Q Z] (e : P ≃+* Q)
    (he : ∀ x, algebraMap P Z x = algebraMap Q Z (e x))
    (H : ∃ (p : Ideal Q) (_ : p.IsPrime), IsLocalization p.primeCompl Z) :
    ∃ (p : Ideal P) (_ : p.IsPrime), IsLocalization p.primeCompl Z := by
  obtain ⟨p, hp, hloc⟩ := H
  refine ⟨p.comap (e : P →+* Q), hp.comap _, ?_⟩
  have hM : Submonoid.map (e : P →+* Q) (p.comap (e : P →+* Q)).primeCompl = p.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk,
      Set.mem_compl_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨e.symm x, by simpa using hx, by simp⟩⟩
  exact IsLocalization.of_ringEquiv_left e hM he

/-- If `S ⊗[R] T → Z` is a localization at a prime, so is the map to `Z` from the pushout in
`CommRingCat`. -/
theorem exists_isLocalization_primeCompl_pushout_of_tensorProduct
    {Ri Si Rj Sj : Type u} [CommRing Ri] [CommRing Si] [CommRing Rj] [CommRing Sj]
    [Algebra Ri Si] [Algebra Ri Rj] [Algebra Si Sj] [Algebra Rj Sj] [Algebra Ri Sj]
    [IsScalarTower Ri Si Sj] [IsScalarTower Ri Rj Sj]
    (sq : CommRingCat.ofHom (algebraMap Ri Si) ≫ CommRingCat.ofHom (algebraMap Si Sj)
      = CommRingCat.ofHom (algebraMap Ri Rj) ≫ CommRingCat.ofHom (algebraMap Rj Sj))
    (H : letI := (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom Ri Si Sj)
          (IsScalarTower.toAlgHom Ri Rj Sj)).toRingHom.toAlgebra
      ∃ (p : Ideal (Si ⊗[Ri] Rj)) (_ : p.IsPrime), IsLocalization p.primeCompl Sj) :
    letI := (pushout.desc (CommRingCat.ofHom (algebraMap Si Sj))
        (CommRingCat.ofHom (algebraMap Rj Sj)) sq).hom.toAlgebra
    ∃ (p : Ideal ↑(pushout (CommRingCat.ofHom (algebraMap Ri Si))
        (CommRingCat.ofHom (algebraMap Ri Rj)))) (_ : p.IsPrime),
      IsLocalization p.primeCompl Sj := by
  have hpo := CommRingCat.isPushout_tensorProduct Ri Si Rj
  set can : (Si ⊗[Ri] Rj) →ₐ[Ri] Sj := Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom Ri Si Sj) (IsScalarTower.toAlgHom Ri Rj Sj) with hcan
  have key : hpo.isoPushout.inv ≫ CommRingCat.ofHom can.toRingHom
      = pushout.desc (CommRingCat.ofHom (algebraMap Si Sj))
          (CommRingCat.ofHom (algebraMap Rj Sj)) sq := by
    apply pushout.hom_ext
    · rw [← Category.assoc, hpo.inl_isoPushout_inv, pushout.inl_desc]
      ext x
      simp [hcan]
    · rw [← Category.assoc, hpo.inr_isoPushout_inv, pushout.inr_desc]
      ext x
      simp [hcan]
  let instT : Algebra (Si ⊗[Ri] Rj) Sj := can.toRingHom.toAlgebra
  let instP := (pushout.desc (CommRingCat.ofHom (algebraMap Si Sj))
        (CommRingCat.ofHom (algebraMap Rj Sj)) sq).hom.toAlgebra
  exact exists_isLocalization_primeCompl_of_ringEquiv
    hpo.isoPushout.symm.commRingCatIsoToRingEquiv
    (fun x ↦ congrArg (fun g ↦ CommRingCat.Hom.hom g x) key.symm) H

/-- A localization of the tensor product at a prime is a localization of the pushout in
`CommRingCat` at a prime. -/
private theorem isLocalization_primeCompl_pushout_of_isLocalizationAtPrimeOfBaseChange
    {Λ : Type u} [Preorder Λ]
    (Robj Sobj : Λ → Type u) [∀ i, CommRing (Robj i)] [∀ i, CommRing (Sobj i)]
    (fR : ∀ i j, i ≤ j → Robj i →+* Robj j) (fS : ∀ i j, i ≤ j → Sobj i →+* Sobj j)
    (hRdir : DirectedSystem Robj (fun i j h ↦ (fR i j h : Robj i → Robj j)))
    (hSdir : DirectedSystem Sobj (fun i j h ↦ (fS i j h : Sobj i → Sobj j)))
    (ψ : ∀ i, Robj i →+* Sobj i)
    (comm : ∀ i j (hij : i ≤ j), (ψ j).comp (fR i j hij) = (fS i j hij).comp (ψ i))
    {i j : Λ} (h : i ⟶ j)
    (hbc : IsLocalizationAtPrimeOfBaseChange fR fS ψ comm i j (leOfHom h)) :
    letI A := sysFunctor Robj fR hRdir
    letI B := sysFunctor Sobj fS hSdir
    letI φ := sysNatTrans Robj Sobj fR fS hRdir hSdir ψ comm
    letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
    ∃ (p : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : p.IsPrime),
      IsLocalization p.primeCompl ↑(B.obj j) := by
  let _ : Algebra (Robj i) (Sobj i) := (ψ i).toAlgebra
  let _ : Algebra (Robj i) (Robj j) := (fR i j (leOfHom h)).toAlgebra
  let _ : Algebra (Robj i) (Sobj j) := ((ψ j).comp (fR i j (leOfHom h))).toAlgebra
  let _ : Algebra (Sobj i) (Sobj j) := (fS i j (leOfHom h)).toAlgebra
  let _ : Algebra (Robj j) (Sobj j) := (ψ j).toAlgebra
  have _ : IsScalarTower (Robj i) (Sobj i) (Sobj j) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ DFunLike.congr_fun (comm i j (leOfHom h)) x
  have _ : IsScalarTower (Robj i) (Robj j) (Sobj j) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact exists_isLocalization_primeCompl_pushout_of_tensorProduct _ hbc

/-! ### Tails of the index -/

/-- The tail `{x // l ≤ x}` of a preorder, included into it. -/
def tailFunctor {Λ : Type u} [Preorder Λ] (l : Λ) : {x : Λ // l ≤ x} ⥤ Λ :=
  Monotone.functor (f := (Subtype.val : {x : Λ // l ≤ x} → Λ)) fun _ _ h ↦ h

private lemma tailFunctor_full {Λ : Type u} [Preorder Λ] (l : Λ) : (tailFunctor l).Full where
  map_surjective h := ⟨homOfLE (leOfHom h), rfl⟩

private lemma tailFunctor_faithful {Λ : Type u} [Preorder Λ] (l : Λ) :
    (tailFunctor l).Faithful where
  map_injective _ := Subsingleton.elim _ _

attribute [local instance] tailFunctor_full tailFunctor_faithful

/-- A tail of a directed preorder is final in it. -/
lemma tailFunctor_final {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)] (l : Λ) :
    (tailFunctor l).Final :=
  Functor.final_of_exists_of_isFiltered_of_fullyFaithful _ fun d ↦ by
    obtain ⟨c, hlc, hdc⟩ := directed_of (· ≤ ·) l d
    exact ⟨⟨c, hlc⟩, ⟨homOfLE hdc⟩⟩

attribute [local instance] tailFunctor_final

/-- A tail of a directed preorder is directed. -/
lemma isDirected_tail {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)] (l : Λ) :
    IsDirected {x : Λ // l ≤ x} (· ≤ ·) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.1 b.1
  exact ⟨⟨c, a.2.trans hac⟩, hac, hbc⟩

/-! ### Colimits of groups and rings, read on elements -/

/-- A cocone of abelian groups over a filtered category is a colimit if its legs are jointly
surjective and an element killed by a leg is killed at a later stage. -/
noncomputable def isColimitAddCommGrpCatOf {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ AddCommGrpCat.{u}) (c : Cocone F)
    (hsurj : ∀ x : c.pt, ∃ (j : J) (y : F.obj j), (c.ι.app j) y = x)
    (hzero : ∀ (j : J) (y : F.obj j), (c.ι.app j) y = 0 →
      ∃ (k : J) (f : j ⟶ k), (F.map f) y = 0) :
    IsColimit c := by
  have := reflectsColimitsOfShape_of_reflectsIsomorphisms (J := J)
    (G := forget AddCommGrpCat.{u})
  refine isColimitOfReflects (forget AddCommGrpCat) (Types.FilteredColimit.isColimitOf' _ _
    (fun x ↦ ?_) fun i (x y : F.obj i) (h : c.ι.app i x = c.ι.app i y) ↦ ?_)
  · obtain ⟨j, y, hy⟩ := hsurj x
    exact ⟨j, y, hy.symm⟩
  · obtain ⟨k, f, hf⟩ := hzero i (x - y) (by rw [map_sub, h, sub_self])
    exact ⟨k, f, sub_eq_zero.1 ((map_sub (F.map f).hom x y).symm.trans hf)⟩

/-- A cocone of commutative rings over a filtered category is a colimit if its legs are jointly
surjective and an element killed by a leg is killed at a later stage. -/
noncomputable def isColimitCommRingCatOf {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{u}) (c : Cocone F)
    (hsurj : ∀ x : c.pt, ∃ (j : J) (y : F.obj j), (c.ι.app j) y = x)
    (hzero : ∀ (j : J) (y : F.obj j), (c.ι.app j) y = 0 →
      ∃ (k : J) (f : j ⟶ k), (F.map f) y = 0) :
    IsColimit c := by
  have := reflectsColimitsOfShape_of_reflectsIsomorphisms (J := J)
    (G := forget CommRingCat.{u})
  refine isColimitOfReflects (forget CommRingCat) (Types.FilteredColimit.isColimitOf' _ _
    (fun x ↦ ?_) fun i (x y : F.obj i) (h : c.ι.app i x = c.ι.app i y) ↦ ?_)
  · obtain ⟨j, y, hy⟩ := hsurj x
    exact ⟨j, y, hy.symm⟩
  · obtain ⟨k, f, hf⟩ := hzero i (x - y)
      ((map_sub (c.ι.app i).hom x y).trans (sub_eq_zero.2 h))
    exact ⟨k, f, sub_eq_zero.1 ((map_sub (F.map f).hom x y).symm.trans hf)⟩

/-- The leg `B_i → S` of a cocone of rings, as a ring homomorphism. -/
def legHom {J : Type u} [Preorder J] {S : Type u} [CommRing S]
    {B : J ⥤ CommRingCat.{u}} (σ : B ⟶ (Functor.const J).obj (CommRingCat.of S)) (i : J) :
    ↑(B.obj i) →+* S :=
  (σ.app i).hom

/-! ### The system `B_i ⊗ P` of a module `P` over one stage -/

section TensorSystem

open DCAG.FinitePresentation.ColimitDescent

variable {Λ : Type u} [Preorder Λ] (B : Λ ⥤ CommRingCat.{u}) (l : Λ)

/-- A later stage is an algebra over the stage `l`. -/
abbrev algebraStage (i : {x : Λ // l ≤ x}) : Algebra (B.obj l) (B.obj i.1) :=
  (B.map (homOfLE i.2)).hom.toAlgebra

attribute [local instance] algebraStage

/-- The transition maps above the stage `l` are maps of algebras over it. -/
def stageMap ⦃i j : {x : Λ // l ≤ x}⦄ (h : i ≤ j) : B.obj i.1 →ₐ[B.obj l] B.obj j.1 where
  __ := (B.map (homOfLE (show i.1 ≤ j.1 from h))).hom
  commutes' x := (ConcreteCategory.congr_hom
    (B.map_comp (homOfLE i.2) (homOfLE (show i.1 ≤ j.1 from h))) x).symm

/-- The transition map from a stage to itself is the identity. -/
theorem stageMap_self (i : {x : Λ // l ≤ x}) (x : B.obj i.1) : stageMap B l le_rfl x = x :=
  ConcreteCategory.congr_hom (B.map_id i.1) x

/-- The transition maps are compatible with composition. -/
theorem stageMap_stageMap {i j k : {x : Λ // l ≤ x}} (h : i ≤ j) (h' : j ≤ k) (x : B.obj i.1) :
    stageMap B l h' (stageMap B l h x) = stageMap B l (h.trans h') x :=
  (ConcreteCategory.congr_hom (B.map_comp (homOfLE (show i.1 ≤ j.1 from h))
    (homOfLE (show j.1 ≤ k.1 from h'))) x).symm

variable (P : Type u) [AddCommGroup P] [Module (B.obj l) P]

/-- If `f : P → N` is a base change along `A → D`, then so is `C ⊗ P → N` along `C → D`. -/
theorem _root_.IsBaseChange.of_one_tmul {A C D P N : Type*} [CommRing A] [CommRing C]
    [CommRing D] [Algebra A C] [Algebra A D] (φ : C →ₐ[A] D) [AddCommGroup P] [Module A P]
    [AddCommGroup N] [Module A N] [Module D N] [IsScalarTower A D N] {f : P →ₗ[A] N}
    (hf : IsBaseChange D f) (g : C ⊗[A] P →+ N) (hg : ∀ p, g (1 ⊗ₜ p) = f p)
    (hsmul : ∀ (c : C) x, g (c • x) = φ c • g x) :
    letI := φ.toRingHom.toAlgebra
    letI : Module C N := Module.compHom N φ.toRingHom
    letI : IsScalarTower C D N := .of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange D (⟨g.toAddHom, hsmul⟩ : C ⊗[A] P →ₗ[C] N) := by
  let := φ.toRingHom.toAlgebra
  let : Module C N := Module.compHom N φ.toRingHom
  have : IsScalarTower C D N := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A C D := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : IsScalarTower A C N := .to₁₂₄ _ _ D _
  refine IsBaseChange.of_comp (TensorProduct.isBaseChange A P C) ?_
  convert hf using 1
  exact LinearMap.ext hg

/-- The system `i ↦ B_i ⊗ P` above the stage `l`, for a `B_l`-module `P`. -/
noncomputable def tensorSystem : {x : Λ // l ≤ x} ⥤ AddCommGrpCat.{u} where
  obj i := .of (B.obj i.1 ⊗[B.obj l] P)
  map h := AddCommGrpCat.ofHom
    (LinearMap.rTensor P (stageMap B l (leOfHom h)).toLinearMap).toAddMonoidHom
  map_id i := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul b p => exact congrArg (· ⊗ₜ p) (stageMap_self B l i b)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_comp h h' := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul b p => exact congrArg (· ⊗ₜ p) (stageMap_stageMap B l (leOfHom h) (leOfHom h') b).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `B_i ⊗ P` is a `B_i`-module. -/
noncomputable instance (i : {x : Λ // l ≤ x}) :
    Module ((tailFunctor l ⋙ B).obj i) ((tensorSystem B l P).obj i) :=
  inferInstanceAs (Module (B.obj i.1) (B.obj i.1 ⊗[B.obj l] P))

/-- The transition maps of `tensorSystem` are semilinear over those of the rings. -/
theorem tensorSystem_map_smul ⦃i j : {x : Λ // l ≤ x}⦄ (h : i ⟶ j)
    (b : (tailFunctor l ⋙ B).obj i) (m : (tensorSystem B l P).obj i) :
    (tensorSystem B l P).map h (b • m) =
      (tailFunctor l ⋙ B).map h b • (tensorSystem B l P).map h m :=
  LinearMap.rTensor_toLinearMap_smul (stageMap B l (leOfHom h)) b m

instance finite_tensorSystem [Module.Finite (B.obj l) P] (i : {x : Λ // l ≤ x}) :
    Module.Finite ((tailFunctor l ⋙ B).obj i) ((tensorSystem B l P).obj i) :=
  inferInstanceAs (Module.Finite (B.obj i.1) (B.obj i.1 ⊗[B.obj l] P))

/-- `B_j ⊗ P` is the base change of `B_i ⊗ P`. -/
theorem isBaseChange_tensorSystem ⦃i j : {x : Λ // l ≤ x}⦄ (h : i ⟶ j) :
    letI := ((tailFunctor l ⋙ B).map h).hom.toAlgebra
    letI : Module ((tailFunctor l ⋙ B).obj i) ((tensorSystem B l P).obj j) :=
      Module.compHom _ ((tailFunctor l ⋙ B).map h).hom
    letI : IsScalarTower ((tailFunctor l ⋙ B).obj i) ((tailFunctor l ⋙ B).obj j)
        ((tensorSystem B l P).obj j) := .of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange ((tailFunctor l ⋙ B).obj j)
      (⟨((tensorSystem B l P).map h).hom.toAddHom, tensorSystem_map_smul B l P h⟩ :
        (tensorSystem B l P).obj i →ₗ[(tailFunctor l ⋙ B).obj i] (tensorSystem B l P).obj j) :=
  IsBaseChange.of_one_tmul (stageMap B l (leOfHom h))
    (TensorProduct.isBaseChange (B.obj l) P (B.obj j.1)) ((tensorSystem B l P).map h).hom
    (fun p ↦ (congrArg (· ⊗ₜ[B.obj l] p) (map_one (stageMap B l (leOfHom h))) :))
    (tensorSystem_map_smul B l P h)

variable {B} {S : Type u} [CommRing S] (σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))

/-- The colimit is an algebra over the stage `l`. -/
abbrev algebraColimit : Algebra (B.obj l) S := (legHom σ l).toAlgebra

/-- The maps from the stages above `l` to the colimit are maps of algebras over it. -/
def stageLeg (i : {x : Λ // l ≤ x}) :
    letI := algebraColimit l σ
    B.obj i.1 →ₐ[B.obj l] S :=
  letI := algebraColimit l σ
  { legHom σ i.1 with
    commutes' := fun x ↦ ConcreteCategory.congr_hom (σ.naturality (homOfLE i.2)) x }

/-- The maps from the stages to the colimit are compatible with the transition maps. -/
theorem stageLeg_stageMap ⦃i j : {x : Λ // l ≤ x}⦄ (h : i ≤ j) (x : B.obj i.1) :
    letI := algebraColimit l σ
    stageLeg l σ j (stageMap B l h x) = stageLeg l σ i x :=
  ConcreteCategory.congr_hom (σ.naturality (homOfLE (show i.1 ≤ j.1 from h))) x

variable (hσ : IsColimit (Cocone.mk (CommRingCat.of S) σ))

include hσ in
/-- `S ⊗ P` is the colimit of the `B_i ⊗ P`. -/
theorem isModuleColimit_stage [IsDirected Λ (· ≤ ·)] :
    letI := algebraColimit l σ
    IsModuleColimit (stageMap B l) (stageLeg l σ) P := by
  let := algebraColimit l σ
  have : Nonempty Λ := ⟨l⟩
  have : Nonempty {x : Λ // l ≤ x} := ⟨⟨l, le_rfl⟩⟩
  have : IsDirected {x : Λ // l ≤ x} (· ≤ ·) := isDirected_tail l
  let (i : {x : Λ // l ≤ x}) : Algebra (B.obj i.1) S := (stageLeg l σ i).toRingHom.toAlgebra
  have (i : {x : Λ // l ≤ x}) : IsScalarTower (B.obj l) (B.obj i.1) S :=
    .of_algebraMap_eq fun x ↦ ((stageLeg l σ i).commutes x).symm
  have : DirectedSystem (fun i : {x : Λ // l ≤ x} ↦ B.obj i.1) fun i j h ↦ stageMap B l h :=
    ⟨fun i x ↦ stageMap_self B l i x, fun _ _ _ h h' x ↦ stageMap_stageMap B l h h' x⟩
  refine DCAG.ColimitPresentation.FPModules.isModuleColimit (fun i j h ↦ stageMap B l h)
    (fun i j h x ↦ stageLeg_stageMap l σ h x) (fun r ↦ ?_) (fun i x hx ↦ ?_) P
  · obtain ⟨i, x, hx⟩ := Concrete.isColimit_exists_rep B hσ r
    obtain ⟨k, hik, hlk⟩ := directed_of (· ≤ ·) i l
    exact ⟨⟨k, hlk⟩, B.map (homOfLE hik) x,
      (ConcreteCategory.congr_hom (σ.naturality (homOfLE hik)) x).trans hx⟩
  · obtain ⟨k, f, g, hfg⟩ := (IsColimit.eq_iff B hσ (xi := x) (xj := 0)).1
      (hx.trans (map_zero (legHom σ i.1)).symm)
    exact ⟨⟨k, i.2.trans (leOfHom f)⟩, leOfHom f, hfg.trans (map_zero (B.map g).hom)⟩

variable {P} {M : Type u} [AddCommGroup M] [Module S M]
  (e : letI := algebraColimit l σ; S ⊗[B.obj l] P ≃ₗ[S] M)

/-- The cocone of the `B_i ⊗ P` with vertex `M = S ⊗ P`. -/
noncomputable def tensorCocone :
    tensorSystem B l P ⟶ (Functor.const {x : Λ // l ≤ x}).obj (AddCommGrpCat.of M) :=
  letI := algebraColimit l σ
  { app := fun i ↦ AddCommGrpCat.ofHom
      (e.toAddMonoidHom.comp (canonMod (stageLeg l σ) P i).toAddMonoidHom)
    naturality := fun i j h ↦ by
      ext x
      refine congrArg e ((LinearMap.rTensor_comp_apply P (stageLeg l σ j).toLinearMap
        (stageMap B l (leOfHom h)).toLinearMap x).symm.trans ?_)
      exact congrArg (fun f ↦ LinearMap.rTensor P f x)
        (LinearMap.ext (stageLeg_stageMap l σ (leOfHom h))) }

/-- The leg of `tensorCocone` at `i` is `e` after the base change of the leg of the rings. -/
theorem tensorCocone_app_apply (i : {x : Λ // l ≤ x}) (x : B.obj i.1 ⊗[B.obj l] P) :
    letI := algebraColimit l σ
    ((tensorCocone l σ e).app i x : M) = e (canonMod (stageLeg l σ) P i x) :=
  rfl

/-- The legs of `tensorCocone` are semilinear over those of the rings. -/
theorem tensorCocone_app_smul (i : {x : Λ // l ≤ x}) (b : (tailFunctor l ⋙ B).obj i)
    (m : (tensorSystem B l P).obj i) :
    ((tensorCocone l σ e).app i (b • m) : M) =
      HSMul.hSMul (α := S) (β := M) ((Functor.whiskerLeft (tailFunctor l) σ).app i b)
        ((tensorCocone l σ e).app i m) := by
  let := algebraColimit l σ
  exact (congrArg e (LinearMap.rTensor_toLinearMap_smul (stageLeg l σ i) b m)).trans
    (e.map_smul (legHom σ i.1 b) (canonMod (stageLeg l σ) P i m))

/-- `tensorCocone` is a colimit. -/
noncomputable def isColimitTensorCocone [IsDirected Λ (· ≤ ·)] :
    IsColimit (Cocone.mk (AddCommGrpCat.of M) (tensorCocone l σ e)) := by
  let := algebraColimit l σ
  have : Nonempty {x : Λ // l ≤ x} := ⟨⟨l, le_rfl⟩⟩
  have : IsDirected {x : Λ // l ≤ x} (· ≤ ·) := isDirected_tail l
  have hP := isModuleColimit_stage l P σ hσ
  refine isColimitAddCommGrpCatOf _ _ (fun x ↦ ?_) (fun i y hy ↦ ?_)
  · obtain ⟨i, y, hy⟩ := hP.jointly_surjective (e.symm x)
    exact ⟨i, y, (congrArg e hy).trans (e.apply_symm_apply x)⟩
  · obtain ⟨j, hij, hj⟩ := hP.exists_eq_of_canonMod_eq i y 0
      ((e.map_eq_zero_iff.1 hy).trans (map_zero _).symm)
    exact ⟨j, homOfLE hij, hj.trans (map_zero _)⟩

include hσ in
/-- A finitely presented `S`-module is `S ⊗ P` for a finitely presented module `P` over some
stage. -/
theorem exists_stage_tensorProduct_equiv [Nonempty Λ] [IsDirected Λ (· ≤ ·)] (M : Type u)
    [AddCommGroup M] [Module S M] [Module.FinitePresentation S M] :
    ∃ (l : Λ) (P : Type u) (_ : AddCommGroup P) (_ : Module (B.obj l) P),
      Module.FinitePresentation (B.obj l) P ∧
        letI := algebraColimit l σ
        Nonempty (S ⊗[B.obj l] P ≃ₗ[S] M) := by
  let (i : Λ) : Algebra (B.obj i) S := algebraColimit i σ
  exact DCAG.ColimitPresentation.FPModules.exists_finitePresentation
    (fun i j h ↦ (B.map (homOfLE h)).hom.toIntAlgHom)
    (fun i j h x ↦ ConcreteCategory.congr_hom (σ.naturality (homOfLE h)) x)
    (fun r ↦ (Concrete.isColimit_exists_rep B hσ r :)) M

end TensorSystem

/-- A local homomorphism `R → S` of local rings, essentially of finite presentation, is a directed
colimit of local homomorphisms `A_λ → B_λ` of local rings essentially of finite type over `ℤ`, with
`B_λ` essentially of finite type over `A_λ` and `B_μ` a localization of `B_λ ⊗_{A_λ} A_μ` at a prime
for `λ ≤ μ`. -/
@[stacks 00QV]
theorem exists_ringSystem_of_essentiallyOfFinitePresentation
    {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirected Λ (· ≤ ·))
      (A B : Λ ⥤ CommRingCat.{u}) (φ : A ⟶ B)
      (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R))
      (σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))
      (_ : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
      (_ : IsColimit (Cocone.mk (CommRingCat.of S) σ)),
      (∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S)) ∧
      (∀ i, IsLocalRing (A.obj i)) ∧ (∀ i, IsLocalRing (B.obj i)) ∧
      (∀ i, IsLocalHom (φ.app i).hom) ∧
      (∀ i, IsLocalHom (ρ.app i).hom) ∧
      (∀ i, IsLocalHom (σ.app i).hom) ∧
      (∀ i, Algebra.EssFiniteType ℤ (A.obj i)) ∧
      (∀ i, (φ.app i).hom.EssFiniteType) ∧
      (∀ ⦃i j : Λ⦄ (h : i ⟶ j),
        letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
        ∃ (q : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : q.IsPrime),
          IsLocalization q.primeCompl ↑(B.obj j)) := by
  -- Step 1: replace `S` by the localization of a finitely presented `R`-algebra at a prime.
  obtain ⟨P, _, _, _, _, q, hq, hqS, hcomp⟩ := exists_finitePresentation_isLocalization_atPrime hS
  have : IsScalarTower R P S := IsScalarTower.of_algebraMap_eq fun x ↦ (hcomp x).symm
  have := hq
  have := hqS
  -- Step 2: the ring-side system of 00QV.
  obtain ⟨Λ, instP, instNe, instDir, Robj, Sobj, instRC, instSC, instRL, instSL,
      fR, fS, ψ, comm, hRdir, hSdir, hRloc, hSloc, hψloc, ⟨eR, eS, hcomm⟩,
      hRess, hψess, hbc⟩ :=
    IsLocalRing.exists_directedSystem_of_isLocalization R S (algebraMap R S) inferInstance P
      inferInstance q.primeCompl hqS rfl
  let _ : Preorder Λ := instP
  let _ : Nonempty Λ := instNe
  let _ : IsDirected Λ (· ≤ ·) := instDir
  let _ : ∀ i, CommRing (Robj i) := instRC
  let _ : ∀ i, CommRing (Sobj i) := instSC
  -- Step 3: read the system as a pair of functors with colimit cocones.
  refine ⟨Λ, instP, instNe, instDir,
    sysFunctor Robj fR hRdir, sysFunctor Sobj fS hSdir,
    sysNatTrans Robj Sobj fR fS hRdir hSdir ψ comm,
    sysCocone Robj fR hRdir R eR, sysCocone Sobj fS hSdir S eS,
    sysIsColimit Robj fR hRdir R eR, sysIsColimit Sobj fS hSdir S eS,
    fun i ↦ ?_, instRL, instSL, hψloc,
    isLocalHom_sysCocone_app Robj fR hRdir R eR hRloc,
    isLocalHom_sysCocone_app Sobj fS hSdir S eS hSloc, hRess, hψess,
    fun {i j} h ↦ isLocalization_primeCompl_pushout_of_isLocalizationAtPrimeOfBaseChange
      Robj Sobj fR fS hRdir hSdir ψ comm h (hbc i j (leOfHom h))⟩
  -- the colimit cocones intertwine `ψ` with `algebraMap R S`
  ext x
  exact directLimit_of_intertwine Robj Sobj fR fS ψ comm eR eS hcomm i x

open CategoryTheory Limits in
/-- **Stacks 00QX.** Let `R → S` be a local homomorphism of local rings, essentially of finite
presentation, and `M` a finitely presented `S`-module. There is a directed system of local
homomorphisms `A_λ → B_λ` of local rings with `B_λ`-modules `N_λ` such that:

1. the colimits of `A_λ`, `B_λ` and `N_λ` are `R`, `S` and `M`;
2. each `A_λ` is essentially of finite type over `ℤ`;
3. each `B_λ` is essentially of finite type over `A_λ`;
4. each `N_λ` is a finite `B_λ`-module;
5. for `λ ≤ μ`, `B_μ` is a localization of `B_λ ⊗_{A_λ} A_μ` at a prime;
6. for `λ ≤ μ`, `N_μ = N_λ ⊗_{B_λ} B_μ`.

The maps `A_λ → R` are local homomorphisms. -/
@[stacks 00QX]
theorem _root_.RingHom.EssentiallyOfFinitePresentation.exists_isColimit_essFiniteType_module
    {R S M : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [AddCommGroup M] [Module S M] [Module.FinitePresentation S M]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirected Λ (· ≤ ·))
      (A B : Λ ⥤ CommRingCat.{u}) (φ : A ⟶ B) (N : Λ ⥤ AddCommGrpCat.{u})
      (_ : ∀ i, Module (B.obj i) (N.obj i))
      (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : B.obj i) (m : N.obj i),
        N.map h (b • m) = B.map h b • N.map h m)
      (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R))
      (σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))
      (ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M))
      (_ : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
      (_ : IsColimit (Cocone.mk (CommRingCat.of S) σ))
      (_ : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν)),
      (∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S)) ∧
      (∀ (i : Λ) (b : B.obj i) (m : N.obj i),
        (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m)) ∧
      (∀ i, IsLocalRing (A.obj i)) ∧ (∀ i, IsLocalRing (B.obj i)) ∧
      (∀ i, IsLocalHom (φ.app i).hom) ∧
      (∀ i, IsLocalHom (ρ.app i).hom) ∧
      (∀ i, Algebra.EssFiniteType ℤ (A.obj i)) ∧
      (∀ i, (φ.app i).hom.EssFiniteType) ∧
      (∀ i, Module.Finite (B.obj i) (N.obj i)) ∧
      (∀ ⦃i j : Λ⦄ (h : i ⟶ j),
        letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
        ∃ (q : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : q.IsPrime),
          IsLocalization q.primeCompl ↑(B.obj j)) ∧
      (∀ ⦃i j : Λ⦄ (h : i ⟶ j),
        letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
        letI : Module ↑(B.obj i) ↑(N.obj j) := Module.compHom _ (B.map h).hom
        letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(N.obj j) :=
          .of_algebraMap_smul fun _ _ ↦ rfl
        IsBaseChange ↑(B.obj j)
          (⟨(N.map h).hom.toAddHom, hsmul h⟩ :
            ↑(N.obj i) →ₗ[↑(B.obj i)] ↑(N.obj j))) := by
  obtain ⟨Λ, _, _, _, A, B, φ, ρ, σ, hρ, hσ, hcomm, hAloc, hBloc, hφloc, hρloc, -, hAess, hφess,
    hcart⟩ := exists_ringSystem_of_essentiallyOfFinitePresentation hS
  obtain ⟨l, P, _, _, _, ⟨e⟩⟩ := exists_stage_tensorProduct_equiv σ hσ M
  exact ⟨{x : Λ // l ≤ x}, inferInstance, ⟨⟨l, le_rfl⟩⟩, isDirected_tail l, tailFunctor l ⋙ A,
    tailFunctor l ⋙ B, Functor.whiskerLeft (tailFunctor l) φ, tensorSystem B l P, inferInstance,
    tensorSystem_map_smul B l P, Functor.whiskerLeft (tailFunctor l) ρ,
    Functor.whiskerLeft (tailFunctor l) σ, tensorCocone l σ e,
    (Functor.Final.isColimitWhiskerEquiv (tailFunctor l) _).symm hρ,
    (Functor.Final.isColimitWhiskerEquiv (tailFunctor l) _).symm hσ,
    isColimitTensorCocone l σ hσ e, fun i ↦ hcomm i.1, tensorCocone_app_smul l σ e,
    fun i ↦ hAloc i.1, fun i ↦ hBloc i.1, fun i ↦ hφloc i.1, fun i ↦ hρloc i.1,
    fun i ↦ hAess i.1, fun i ↦ hφess i.1, inferInstance,
    fun _ _ h ↦ hcart ((tailFunctor l).map h), isBaseChange_tensorSystem B l P⟩

end DCAG.SpreadingOut.LocalModuleSystem

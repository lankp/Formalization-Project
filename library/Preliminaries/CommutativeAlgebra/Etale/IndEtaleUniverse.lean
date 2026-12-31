/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/IndEtaleUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite

/-!
# Ind-étale algebras in independent universes

`(CommAlgCat.etale R).ind (CommAlgCat.of R B)` requires `R` and `B` to live in one universe. This
file removes the restriction.

## Main definitions

* `DCAG.IndEtale`: `B` is a filtered colimit of étale `A`-algebras, for `A` and `B` in independent
  universes.

## Main results

* `DCAG.indEtale_iff`: in one universe this is the usual notion.
* `DCAG.indEtale_of_equiv`: the notion is invariant under ring isomorphisms, which may change the
  universes.
* `DCAG.indEtale_comp`, `DCAG.indEtale_of_comp`, `DCAG.indEtale_tensorProduct`: composition,
  cancellation and base change.
* `DCAG.indEtale_atPrime`: a localization at a prime is ind-étale.

## Tags

ind-étale, étale algebra, filtered colimit, universe

## References

* [StacksProject 0BSI](https://stacks.math.columbia.edu/tag/0BSI)
* [StacksProject 08HS](https://stacks.math.columbia.edu/tag/08HS)
* [StacksProject 0BSH](https://stacks.math.columbia.edu/tag/0BSH)
* [StacksProject 07C3](https://stacks.math.columbia.edu/tag/07C3)

## Tags

ind-étale, étale algebra, filtered colimit, universe, ULift
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace DCAG

/-- Étale ring maps between rings in independent universes compose. -/
theorem etale_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hf : f.Etale) (hg : g.Etale) : (g.comp f).Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.comp R S T

/-- `B` is ind-étale over `A` if and only if every map to `B` from a finitely presented `A`-algebra
factors through an étale `A`-algebra. -/
private theorem ind_etale_iff_factorization {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] :
    (CommAlgCat.etale A).ind.{u} (CommAlgCat.of A B) ↔
      ∀ (C : Type u) [CommRing C] [Algebra A C] [Algebra.FinitePresentation A C]
        (f : C →ₐ[A] B), ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E),
          Algebra.Etale A E ∧ ∃ (g : C →ₐ[A] E) (h : E →ₐ[A] B), h.comp g = f := by
  rw [CommAlgCat.ind_etale_iff_ind_algebraMap, MorphismProperty.ind_iff_ind_underMk,
    CommRingCat.ind_under_iff_exists_factorization _
      (fun (C : Under (CommRingCat.of A)) (h : CommRingCat.etale.underObj C) ↦
        (RingHom.Etale.iff_flat_and_formallyUnramified.mp h).2.2)]
  constructor
  · intro H C _ _ _ f
    obtain ⟨E, g, h, he, het⟩ := H
      (Under.mk (CommRingCat.ofHom (algebraMap A C)))
      (show (algebraMap A C).FinitePresentation from
        RingHom.finitePresentation_algebraMap.mpr inferInstance)
      (Under.homMk (CommRingCat.ofHom f.toRingHom) (by ext x; exact f.commutes x))
    let := E.hom.hom.toAlgebra
    refine ⟨E.right, inferInstance, inferInstance, RingHom.etale_algebraMap.mp het,
      ⟨g.right.hom, fun x ↦ congr($(Under.w g).hom x)⟩,
      ⟨h.right.hom, fun x ↦ congr($(Under.w h).hom x)⟩, ?_⟩
    ext x
    exact congr($(congrArg Under.Hom.right he).hom x)
  · intro H C hC f
    let := C.hom.hom.toAlgebra
    let : Algebra.FinitePresentation A C.right := RingHom.finitePresentation_algebraMap.mp hC
    obtain ⟨E, _, _, het, g, h, he⟩ := H C.right
      ⟨f.right.hom, fun x ↦ congr($(Under.w f).hom x)⟩
    refine ⟨Under.mk (CommRingCat.ofHom (algebraMap A E)),
      Under.homMk (CommRingCat.ofHom g.toRingHom) (by ext x; exact g.commutes x),
      Under.homMk (CommRingCat.ofHom h.toRingHom) (by ext x; exact h.commutes x),
      ?_, show RingHom.Etale (algebraMap A E) from RingHom.etale_algebraMap.mpr het⟩
    ext x
    exact AlgHom.congr_fun he x

/-- If `B` is ind-étale over `A`, then every map of `A`-algebras `C → B` with `C` finitely
presented, in any universe, factors through an étale `A`-algebra. -/
private theorem exists_etale_factorization_of_ind {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (hi : (CommAlgCat.etale A).ind.{u} (CommAlgCat.of A B)) {C : Type w} [CommRing C]
    {i : A →+* C} (hfp : i.FinitePresentation) {f : C →+* B} (hf : f.comp i = algebraMap A B) :
    ∃ (E : Type u) (_ : CommRing E) (j : A →+* E) (g : C →+* E) (h : E →+* B),
      j.Etale ∧ g.comp i = j ∧ h.comp j = algebraMap A B ∧ h.comp g = f := by
  let := i.toAlgebra
  have : Algebra.FinitePresentation A C := RingHom.finitePresentation_algebraMap.mp hfp
  let : Small.{u} C := Algebra.FiniteType.small (R := A) (S := C)
  let eC : Shrink.{u} C ≃ₐ[A] C := Shrink.algEquiv A C
  have := Algebra.FinitePresentation.equiv eC.symm
  let f' : C →ₐ[A] B := ⟨f, fun a ↦ congr($hf a)⟩
  obtain ⟨E, _, _, het, g, h, hgh⟩ :=
    ind_etale_iff_factorization.mp hi _ (f'.comp eC.toAlgHom)
  refine ⟨E, inferInstance, algebraMap A E, (g.comp eC.symm.toAlgHom).toRingHom, h.toRingHom,
    RingHom.etale_algebraMap.mpr het, (g.comp eC.symm.toAlgHom).comp_algebraMap,
    h.comp_algebraMap, ?_⟩
  ext c
  simpa [f'] using congr($hgh (eC.symm c))

/-- Ind-étale algebras are invariant under isomorphisms of the two rings, which may change the
universe. -/
private theorem indEtale_ofEquivAux {A B : Type u} {A' B' : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    [CommRing A'] [CommRing B'] [Algebra A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (he : ∀ a, eB (algebraMap A B a) = algebraMap A' B' (eA a))
    (hi : (CommAlgCat.etale A).ind.{u} (CommAlgCat.of A B)) :
    (CommAlgCat.etale A').ind.{v} (CommAlgCat.of A' B') := by
  rw [ind_etale_iff_factorization]
  intro C _ _ _ f
  obtain ⟨E, _, j, g, h, hj, hg, hh, hgh⟩ := exists_etale_factorization_of_ind hi
    (i := (algebraMap A' C).comp eA.toRingHom) (f := eB.symm.toRingHom.comp f.toRingHom)
    (.comp (RingHom.finitePresentation_algebraMap.mpr inferInstance)
      (.of_bijective eA.bijective)) (by ext a; simp [← he])
  let : Algebra A' E := (j.comp eA.symm.toRingHom).toAlgebra
  have : Algebra.Etale A' E := RingHom.etale_algebraMap.mp <|
    etale_comp eA.symm.toRingHom j (RingHom.Etale.of_bijective eA.symm.bijective) hj
  let : Small.{v} E := Algebra.FiniteType.small (R := A') (S := E)
  let eE : Shrink.{v} E ≃ₐ[A'] E := Shrink.algEquiv A' E
  let g' : C →ₐ[A'] E := ⟨g, fun a ↦ by
    change _ = j (eA.symm a)
    simpa using congr($hg (eA.symm a))⟩
  let h' : E →ₐ[A'] B' := ⟨eB.toRingHom.comp h, fun a ↦ by
    change eB (h (j (eA.symm a))) = _
    simpa [he] using congr(eB ($hh (eA.symm a)))⟩
  refine ⟨Shrink.{v} E, inferInstance, inferInstance, .of_equiv eE.symm,
    eE.symm.toAlgHom.comp g', h'.comp eE.toAlgHom, ?_⟩
  ext c
  have := congr(eB ($hgh c))
  simpa [g', h'] using this

/-- Restriction of scalars along a ring equivalence, on categories of commutative algebras. -/
def commAlgChangeScalars {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (e : A ≃+* B) : CommAlgCat.{w} A ⥤ CommAlgCat.{w} B where
  obj C := let := ((algebraMap A C).comp e.symm.toRingHom).toAlgebra
           CommAlgCat.of B C
  map {C D} f := by
    let := ((algebraMap A C).comp e.symm.toRingHom).toAlgebra
    let := ((algebraMap A D).comp e.symm.toRingHom).toAlgebra
    exact CommAlgCat.ofHom
      { f.hom.toRingHom with commutes' := fun b ↦ f.hom.commutes (e.symm b) }

/-- A ring equivalence of bases induces an equivalence of the algebra categories. -/
def commAlgChangeScalarsEquivalence {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (e : A ≃+* B) : CommAlgCat.{w} A ≌ CommAlgCat.{w} B where
  functor := commAlgChangeScalars e
  inverse := commAlgChangeScalars e.symm
  unitIso := NatIso.ofComponents (fun C ↦
    @CommAlgCat.isoMk A _ C
      ((commAlgChangeScalars e.symm).obj ((commAlgChangeScalars e).obj C))
      C.commRing _ C.algebra
      (((commAlgChangeScalars e.symm).obj ((commAlgChangeScalars e).obj C)).algebra)
      { toRingEquiv := RingEquiv.refl C
        commutes' := by
          intro a
          change algebraMap A C a = algebraMap A C (e.symm (e a))
          rw [e.symm_apply_apply] })
  counitIso := NatIso.ofComponents (fun C ↦
    @CommAlgCat.isoMk B _
      ((commAlgChangeScalars e).obj ((commAlgChangeScalars e.symm).obj C)) C
      _ C.commRing (((commAlgChangeScalars e).obj ((commAlgChangeScalars e.symm).obj C)).algebra)
      C.algebra
      { toRingEquiv := RingEquiv.refl C
        commutes' := by
          intro b
          change algebraMap B C (e (e.symm b)) = algebraMap B C b
          rw [e.apply_symm_apply] })

/-- Ind-étaleness of a fixed algebra is invariant under a ring equivalence of the base, the
universe of the algebra being untouched. -/
private theorem ind_etale_changeScalars {A : Type u} {B : Type v} {T : Type w}
    [CommRing A] [CommRing B] [CommRing T] [Algebra A T] [Algebra B T]
    (e : A ≃+* B) (he : ∀ a, algebraMap A T a = algebraMap B T (e a))
    (hi : (CommAlgCat.etale A).ind.{w} (CommAlgCat.of A T)) :
    (CommAlgCat.etale B).ind.{w} (CommAlgCat.of B T) := by
  obtain ⟨J, _, _, pres, hp⟩ := hi
  let E := commAlgChangeScalarsEquivalence.{u, v, w} e
  have ht : (CommAlgCat.etale B).ind.{w} (E.functor.obj (CommAlgCat.of A T)) := by
    refine ⟨J, inferInstance, inferInstance, pres.map E.functor, fun j ↦ ?_⟩
    apply RingHom.etale_algebraMap.mp
    exact etale_comp e.symm.toRingHom (algebraMap A (pres.diag.obj j))
      (RingHom.Etale.of_bijective e.symm.bijective) (RingHom.etale_algebraMap.mpr (hp j))
  refine (CommAlgCat.etale B).ind.prop_of_iso ?_ ht
  exact @CommAlgCat.isoMk B _ (E.functor.obj (CommAlgCat.of A T)) T
    _ _ (E.functor.obj (CommAlgCat.of A T)).algebra _
    { toRingEquiv := RingEquiv.refl T
      commutes' := by
        intro b
        change algebraMap A T (e.symm b) = algebraMap B T b
        rw [he, e.apply_symm_apply] }

/-- The `A`-algebra `B` is *ind-étale* if `ULift.{u} B` is a filtered colimit of étale `A`-algebras
in `CommAlgCat.{max u v} A`. This is an `abbrev`: it is the field `ind_etale` of
`IsLocalRing.IsHenselization`. -/
@[stacks 097I]
abbrev IndEtale (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  (CommAlgCat.etale.{max u v} A).ind.{max u v} (CommAlgCat.of A (ULift.{u} B))

/-- Ind-étaleness of `A → B` is ind-étaleness of the fully lifted map `ULift A → ULift B`, which
lives in a single universe. -/
private theorem indEtale_iff_lift {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] :
    IndEtale A B ↔
      let : Algebra (ULift.{v} A) (ULift.{u} B) := ULift.algebra' A _
      (CommAlgCat.etale (ULift.{v} A)).ind.{max u v}
        (CommAlgCat.of (ULift.{v} A) (ULift.{u} B)) := by
  let : Algebra (ULift.{v} A) (ULift.{u} B) := ULift.algebra' A _
  exact ⟨ind_etale_changeScalars ULift.ringEquiv.symm (fun _ ↦ rfl),
    ind_etale_changeScalars ULift.ringEquiv (fun _ ↦ rfl)⟩

attribute [local instance] ULift.algebra' in
/-- Ind-étaleness transports along a commuting square of ring equivalences. -/
theorem indEtale_of_equiv {A B A' B' : Type*}
    [CommRing A] [CommRing B] [Algebra A B]
    [CommRing A'] [CommRing B'] [Algebra A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (he : ∀ a, eB (algebraMap A B a) = algebraMap A' B' (eA a))
    (hi : IndEtale A B) : IndEtale A' B' := by
  rw [indEtale_iff_lift] at hi ⊢
  exact indEtale_ofEquivAux
    (ULift.ringEquiv.trans (eA.trans ULift.ringEquiv.symm))
    (ULift.ringEquiv.trans (eB.trans ULift.ringEquiv.symm))
    (fun a ↦ ULift.ext (he a.down)) hi

/-- In a common universe the lifted condition is the unlifted one. -/
theorem indEtale_iff {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] :
    IndEtale A B ↔ (CommAlgCat.etale A).ind.{u} (CommAlgCat.of A B) :=
  ⟨(CommAlgCat.etale A).ind.prop_of_iso (CommAlgCat.isoMk ULift.algEquiv),
    (CommAlgCat.etale A).ind.prop_of_iso (CommAlgCat.isoMk ULift.algEquiv.symm)⟩

/-- Ind-étaleness is invariant under lifting the base and the algebra to larger universes. -/
private theorem indEtale_uLift.{a, b} {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] (hB : IndEtale A B) :
    let : Algebra (ULift.{a} A) (ULift.{b} B) := ULift.algebra' A _
    IndEtale (ULift.{a} A) (ULift.{b} B) := by
  intro _
  exact indEtale_of_equiv ULift.ringEquiv.symm ULift.ringEquiv.symm (fun _ ↦ rfl) hB

attribute [local instance] ULift.algebra' in
/-- If `B` is ind-étale over `A` and `C` is ind-étale over `B`, then `C` is ind-étale over `A`. -/
@[stacks 0BSI]
theorem indEtale_comp {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (hB : IndEtale A B) (hC : IndEtale B C) : IndEtale A C := by
  have hb : IndEtale (ULift.{max v w} A) (ULift.{max u w} B) := indEtale_uLift hB
  have hc : IndEtale (ULift.{max u w} B) (ULift.{max u v} C) := indEtale_uLift hC
  have hac : IndEtale (ULift.{max v w} A) (ULift.{max u v} C) := indEtale_iff.mpr
    (CommAlgCat.ind_etale_comp (indEtale_iff.mp hb) (indEtale_iff.mp hc))
  exact indEtale_of_equiv ULift.ringEquiv ULift.ringEquiv (fun _ ↦ rfl) hac

attribute [local instance] ULift.algebra' in
/-- If `B` and `C` are both ind-étale over `A`, then `C` is ind-étale over `B`. -/
theorem indEtale_of_comp {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (hB : IndEtale A B) (hC : IndEtale A C) : IndEtale B C := by
  have hb : IndEtale (ULift.{max v w} A) (ULift.{max u w} B) := indEtale_uLift hB
  have hc : IndEtale (ULift.{max v w} A) (ULift.{max u v} C) := indEtale_uLift hC
  have hbc : IndEtale (ULift.{max u w} B) (ULift.{max u v} C) := indEtale_iff.mpr
    (CommAlgCat.ind_etale_of_comp (indEtale_iff.mp hb) (indEtale_iff.mp hc))
  exact indEtale_of_equiv ULift.ringEquiv ULift.ringEquiv (fun _ ↦ rfl) hbc

/-- A localization at a prime is ind-étale. -/
theorem indEtale_atPrime {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime B p] : IndEtale A B :=
  indEtale_of_equiv (RingEquiv.refl A)
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) B).toRingEquiv
    (fun a ↦ (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) B).commutes a)
    (indEtale_iff.mpr (CommAlgCat.ind_etale_atPrime A (Localization.AtPrime p) p))

/-- If `B` is ind-étale over `A`, then `S ⊗[A] B` is ind-étale over `S`, for every `A`-algebra
`S`. -/
theorem indEtale_tensorProduct {A : Type u} {B : Type v} (S : Type w)
    [CommRing A] [CommRing B] [CommRing S] [Algebra A B] [Algebra A S]
    (hi : IndEtale A B) : IndEtale S (S ⊗[A] B) := by
  let A' := ULift.{max v w} A
  let B' := ULift.{max u w} B
  let S' := ULift.{max u v} S
  let : Algebra A' B' := ULift.algebra' A _
  let : Algebra A' S' := ULift.algebra' A _
  have hb : IndEtale A' B' := indEtale_uLift hi
  let : Algebra B' (S' ⊗[A'] B') := Algebra.TensorProduct.rightAlgebra
  let := Algebra.TensorProduct.right_isScalarTower (R := A') (A := S') (B := B')
  have ht : IndEtale S' (S' ⊗[A'] B') := indEtale_iff.mpr
    (CommAlgCat.ind_etale_of_isPushout A' S' B' (S' ⊗[A'] B') (indEtale_iff.mp hb))
  let e : S' ⊗[A'] B' ≃+* S ⊗[A] B :=
    (Algebra.TensorProduct.equivOfCompatibleSMul A A' S' S' B').toRingEquiv.trans
      (Algebra.TensorProduct.congr
        (ULift.algEquiv : S' ≃ₐ[A] S) (ULift.algEquiv : B' ≃ₐ[A] B)).toRingEquiv
  exact indEtale_of_equiv ULift.ringEquiv e (fun _ ↦ rfl) ht

end DCAG
